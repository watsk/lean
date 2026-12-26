import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.Basic

namespace PaperLK.Section3

-- 第3節の式言語。第2節の記号に全称量化子を加える。
inductive Formula where -- 以下の各constructorが、式を作る方法をひとつずつ表す。
  | atom : Nat → Formula -- 自由な命題変数。Natを変数名として使う。
  -- boundは束縛された変数を表すde Bruijn index。最も内側が0、その外側が1、…。
  -- 変数名そのものを保存しないため、束縛変数の名前変更（α変換）は自動的に同じ表現になる。
  | bound : Nat → Formula -- 量化子に束縛された変数の位置。
  | top : Formula -- 論文の命題定数 ⊤（常に真）。
  | bot : Formula -- 論文の命題定数 ⊥（常に偽）。
  | conj : Formula → Formula → Formula -- A ∧ B。2つの式から連言を作る。
  | neg : Formula → Formula -- ¬A。1つの式から否定を作る。
  | ex : Formula → Formula -- ∃p A。Aの最も内側の束縛変数を量化する。
  | all : Formula → Formula -- ∀p A。Aの最も内側の束縛変数を全称量化する。
  deriving DecidableEq, Repr -- 式どうしの比較と、式の表示方法をLeanに自動生成させる。

namespace Formula

-- 自由変数の集合を計算する。boundは束縛変数なので、ここには含めない。
def freeVars : Formula → Finset Nat -- FormulaからNatの有限集合への関数。
  | .atom n => {n} -- atom nは自由変数nだけを含む。
  | .bound _ => ∅ -- de Bruijn indexは束縛変数なので、自由変数はない。
  | .top => ∅ -- ⊤には変数が出現しない。
  | .bot => ∅ -- ⊥にも変数が出現しない。
  | .conj A B => A.freeVars ∪ B.freeVars -- 連言の自由変数は左右それぞれの和集合。
  | .neg A => A.freeVars -- 否定の自由変数は中の式と同じ。
  | .ex A => A.freeVars -- 束縛変数はboundで表すため、自由変数集合は変わらない。
  | .all A => A.freeVars -- 全称量化子も束縛変数を新たな自由変数にはしない。

-- 指定した位置以上の束縛変数indexにamountを足し、差し込み時の変数捕獲を防ぐ。
def shiftBound (amount cutoff : Nat) : Formula → Formula -- amountだけindexをずらす関数。
  | .atom n => .atom n -- 自由変数名は束縛indexではないので変更しない。
  | .bound n => if cutoff ≤ n then .bound (n + amount) else .bound n -- cutoff以上の束縛indexだけずらす。
  | .top => .top -- 定数はそのまま。
  | .bot => .bot -- 定数はそのまま。
  | .conj A B => .conj (shiftBound amount cutoff A) (shiftBound amount cutoff B) -- 左右の式を再帰的にずらす。
  | .neg A => .neg (shiftBound amount cutoff A) -- 否定の中の式を再帰的にずらす。
  | .ex A => .ex (shiftBound amount (cutoff + 1) A) -- 量化子の内側では束縛が1段増える。
  | .all A => .all (shiftBound amount (cutoff + 1) A) -- 全称量化子の内側でも束縛が1段増える。

-- depth番目の束縛変数をreplacementに置き換え、取り除いた束縛の分だけ外側のindexを詰める。
def openAux (depth : Nat) (replacement : Formula) : Formula → Formula -- depthは現在の量化子の入れ子の深さ。
  | .atom n => .atom n -- 自由変数は束縛変数の置換対象ではない。
  | .bound n => -- 束縛変数indexが対象の位置とどう関係するかを場合分けする。
      if n = depth then shiftBound depth 0 replacement -- 対象なら、現在の深さだけずらして式を差し込む。
      else if depth < n then .bound (n - 1) -- 対象より外側の束縛は、対象を取り除いた分だけindexを減らす。
      else .bound n -- 対象より内側の束縛変数は変えない。
  | .top => .top -- 定数はそのまま。
  | .bot => .bot -- 定数はそのまま。
  | .conj A B => .conj (openAux depth replacement A) (openAux depth replacement B) -- 両方の部分式で置換する。
  | .neg A => .neg (openAux depth replacement A) -- 否定の内側で置換する。
  | .ex A => .ex (openAux (depth + 1) replacement A) -- 量化子に入るので、対象のindexを1つ深くする。
  | .all A => .all (openAux (depth + 1) replacement A) -- 全称量化子の内側でも対象のindexを深くする。

def openBinder (body replacement : Formula) : Formula := -- 量化子本体の束縛変数を式で具体化する関数。
  openAux 0 replacement body -- 最も外側の束縛変数はde Bruijn index 0。

-- 全称量化子をn重に前置する。
def wrapAll : Nat → Formula → Formula
  | 0, A => A
  | n + 1, A => .all (wrapAll n A)

noncomputable def freshVars : Nat → Finset Nat → List Nat
  | 0, _ => []
  | n + 1, used =>
      let q := used.toList.foldl max 0 + 1
      q :: freshVars n (insert q used)

def openAllPrefix : List Nat → Formula → Formula
  | [], A => A
  | q :: qs, .all A => openAllPrefix qs (openBinder A (.atom q))
  | _ :: _, A => A

def replaceFreeAtomWithBound (target index depth : Nat) : Formula → Formula
  | .atom n => if n = target then .bound (index + depth) else .atom n
  | .bound n => .bound n
  | .top => .top
  | .bot => .bot
  | .conj A B =>
      .conj (replaceFreeAtomWithBound target index depth A)
        (replaceFreeAtomWithBound target index depth B)
  | .neg A => .neg (replaceFreeAtomWithBound target index depth A)
  | .ex A => .ex (replaceFreeAtomWithBound target index (depth + 1) A)
  | .all A => .all (replaceFreeAtomWithBound target index (depth + 1) A)

-- Names are ordered outermost to innermost; de Bruijn index 0 is innermost.
def renameFreshVarsToBound : List Nat → Nat → Formula → Formula
  | [], _, A => A
  | q :: qs, index, A =>
      renameFreshVarsToBound qs (index - 1) (replaceFreeAtomWithBound q index 0 A)

def renameFreshVariablesToBound (names : List Nat) (A : Formula) : Formula :=
  renameFreshVarsToBound names (names.length - 1) A

end Formula

-- Definition 13: 素式と、有限個の全称量化子の後に素式が続く式。
inductive IsPrimeFormula : Formula → Prop where
  | atom (n : Nat) : IsPrimeFormula (.atom n)
  | bound (n : Nat) : IsPrimeFormula (.bound n)
  | top : IsPrimeFormula .top
  | bot : IsPrimeFormula .bot

inductive IsUniversalPrimeFormula : Formula → Prop where
  | prime {A : Formula} : IsPrimeFormula A → IsUniversalPrimeFormula A
  | all {A : Formula} : IsUniversalPrimeFormula A → IsUniversalPrimeFormula (.all A)

def IsSemiprimeSequent (Γ Δ : Multiset Formula) : Prop :=
  (∀ A ∈ Γ, IsPrimeFormula A) ∧
    (∀ A ∈ Δ, IsUniversalPrimeFormula A)

-- LKの導出可能性。左辺Γ・右辺Δはいずれも式の多重集合で、同じ式を複数回含められる。
inductive LK : Multiset Formula → Multiset Formula → Prop where -- LK Γ Δは「Γ ⇒ ΔがLKで証明可能」という命題。
  | identity (A : Formula) : -- 恒等公理A ⇒ A。
      LK (A ::ₘ 0) (A ::ₘ 0) -- 左右にAを1つずつ置いた初期シーケント。
  | topRight : -- ⊤を右辺に置く初期シーケント。
      LK 0 (Formula.top ::ₘ 0) -- 空の左辺から⊤を導ける。
  | botLeft : -- ⊥を左辺に置く初期シーケント。
      LK (Formula.bot ::ₘ 0) 0 -- ⊥を仮定すれば空の右辺を導ける。
  | conjLeft1 {A B : Formula} {Γ Δ : Multiset Formula} : -- 左辺のA∧BからAを取り出す規則。
      LK (A ::ₘ Γ) Δ → -- 前提：左辺にAを置いて証明できる。
      LK (Formula.conj A B ::ₘ Γ) Δ -- 結論：そのAをA∧Bに置き換える。
  | conjLeft2 {A B : Formula} {Γ Δ : Multiset Formula} : -- 左辺のB∧AからAを取り出す規則。
      LK (A ::ₘ Γ) Δ → -- 前提：左辺にAを置いて証明できる。
      LK (Formula.conj B A ::ₘ Γ) Δ -- 結論：AをB∧Aに置き換える。
  | conjRight {A B : Formula} {Γ Δ : Multiset Formula} : -- 右辺に連言を導入する規則。
      LK Γ (A ::ₘ Δ) → -- 前提1：右辺にAを加えて証明する。
      LK Γ (B ::ₘ Δ) → -- 前提2：右辺にBを加えて証明する。
      LK Γ (Formula.conj A B ::ₘ Δ) -- 結論：AとBの両方からA∧Bを導く。
  | negLeft {A : Formula} {Γ Δ : Multiset Formula} : -- 否定を左辺に導入する規則。
      LK Γ (A ::ₘ Δ) → -- 前提：右辺にAを置いて証明する。
      LK (Formula.neg A ::ₘ Γ) Δ -- 結論：¬Aを左辺に置く。
  | negRight {A : Formula} {Γ Δ : Multiset Formula} : -- 否定を右辺に導入する規則。
      LK (A ::ₘ Γ) Δ → -- 前提：左辺にAを置いて証明する。
      LK Γ (Formula.neg A ::ₘ Δ) -- 結論：¬Aを右辺に置く。
  | exLeft {A : Formula} {Γ Δ : Multiset Formula} {q : Nat} : -- ∃を左辺に導入し、新しい変数で本体を調べる規則。
      LK (Formula.openBinder A (.atom q) ::ₘ Γ) Δ → -- 前提：束縛変数を新しい自由変数qで開いて証明する。
      q ∉ A.freeVars → -- qが本体Aに自由変数として現れないことを要求する。
      (∀ C ∈ Γ, q ∉ C.freeVars) → -- qが左辺の残りの文脈にも現れないことを要求する。
      (∀ C ∈ Δ, q ∉ C.freeVars) → -- qが右辺の文脈にも現れないことを要求する。
      LK (Formula.ex A ::ₘ Γ) Δ -- 結論：本体を∃で閉じた式を左辺に置く。
  | exRight {A B : Formula} {Γ Δ : Multiset Formula} : -- ∃を右辺に導入する規則。
      LK Γ (Formula.openBinder A B ::ₘ Δ) → -- 前提：束縛変数に任意の式Bを代入して証明する。
      LK Γ (Formula.ex A ::ₘ Δ) -- 結論：存在量化した式を右辺に置く。
  | allLeft {A B : Formula} {Γ Δ : Multiset Formula} : -- ∀を左辺に導入する規則。
      LK (Formula.openBinder A B ::ₘ Γ) Δ → -- 前提：本体の束縛変数に任意の式Bを代入する。
      LK (Formula.all A ::ₘ Γ) Δ -- 結論：全称量化した式を左辺に置く。
  | allRight {A : Formula} {Γ Δ : Multiset Formula} {q : Nat} : -- ∀を右辺に導入する規則。
      LK Γ (Formula.openBinder A (.atom q) ::ₘ Δ) → -- 前提：任意の新しい命題変数qで本体を証明する。
      q ∉ A.freeVars → -- qが本体に自由変数として現れないことを要求する。
      (∀ C ∈ Γ, q ∉ C.freeVars) → -- qが左辺の文脈にも現れないことを要求する。
      (∀ C ∈ Δ, q ∉ C.freeVars) → -- qが右辺の残りの文脈にも現れないことを要求する。
      LK Γ (Formula.all A ::ₘ Δ) -- 結論：全称量化した式を右辺に置く。
  | weakeningLeft {A : Formula} {Γ Δ : Multiset Formula} : -- 左辺の弱化規則。
      LK Γ Δ → -- 前提の証明に、
      LK (A ::ₘ Γ) Δ -- 新しい仮定Aを追加しても証明できる。
  | weakeningRight {A : Formula} {Γ Δ : Multiset Formula} : -- 右辺の弱化規則。
      LK Γ Δ → -- 前提の証明に、
      LK Γ (A ::ₘ Δ) -- 右辺の式Aを追加しても証明できる。
  | contractionLeft {A : Formula} {Γ Δ : Multiset Formula} : -- 左辺の縮約規則。
      LK (A ::ₘ A ::ₘ Γ) Δ → -- 前提で重複している仮定Aを、
      LK (A ::ₘ Γ) Δ -- 結論では1つにまとめる。
  | contractionRight {A : Formula} {Γ Δ : Multiset Formula} : -- 右辺の縮約規則。
      LK Γ (A ::ₘ A ::ₘ Δ) → -- 前提で重複している右辺のAを、
      LK Γ (A ::ₘ Δ) -- 結論では1つにまとめる。
  | cut {A : Formula} {Γ Δ Γ' Δ' : Multiset Formula} : -- カット規則。中間式Aを使って2つの証明をつなぐ。
      LK Γ (A ::ₘ Δ) → -- 前提1：右辺にAを含むシーケントの証明。
      LK (A ::ₘ Γ') Δ' → -- 前提2：左辺にAを含むシーケントの証明。
      LK (Γ + Γ') (Δ + Δ') -- 結論：両前提の残りの文脈を多重集合として合わせる。

end PaperLK.Section3
