import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.Basic

namespace PaperLJ.Section3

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

end Formula

-- 右辺の自由変数を計算する。noneは空の右辺、some Aは式Aひとつの右辺。
def rightFreeVars : Option Formula → Finset Nat -- LJの右辺はOptionで表す。
  | none => ∅ -- noneは右辺に式がないことを表す。
  | some A => A.freeVars -- some Aは右辺にAだけがあることを表す。

-- LJの導出可能性。右辺をOptionにすることで、右辺が高々1式であることを保証する。
inductive LJ : Multiset Formula → Option Formula → Prop where -- LJ Γ Δは「Γ ⇒ ΔがLJで証明可能」という命題。
  | identity (A : Formula) : -- 恒等公理A ⇒ A。
      LJ (A ::ₘ 0) (some A) -- 左右にAを1つずつ置いた初期シーケント。
  | topRight : -- ⊤を右辺に置く初期シーケント。
      LJ 0 (some Formula.top) -- 空の左辺から⊤を導ける。
  | botLeft : -- ⊥を左辺に置く初期シーケント。
      LJ (Formula.bot ::ₘ 0) none -- ⊥を仮定すれば空の右辺を導ける。
  | conjLeft1 {A B : Formula} {Γ : Multiset Formula} {Δ : Option Formula} : -- 左辺のA∧BからAを取り出す規則。
      LJ (A ::ₘ Γ) Δ → -- 前提：左辺にAを置いて証明できる。
      LJ (Formula.conj A B ::ₘ Γ) Δ -- 結論：そのAをA∧Bに置き換える。
  | conjLeft2 {A B : Formula} {Γ : Multiset Formula} {Δ : Option Formula} : -- 左辺のB∧AからAを取り出す規則。
      LJ (A ::ₘ Γ) Δ → -- 前提：左辺にAを置いて証明できる。
      LJ (Formula.conj B A ::ₘ Γ) Δ -- 結論：AをB∧Aに置き換える。
  | conjRight {A B : Formula} {Γ : Multiset Formula} : -- 右辺に連言を導入する規則。
      LJ Γ (some A) → -- 前提1：右辺がAだけのシーケントを証明する。
      LJ Γ (some B) → -- 前提2：右辺がBだけのシーケントを証明する。
      LJ Γ (some (Formula.conj A B)) -- 結論：AとBの両方からA∧Bを導く。
  | negLeft {A : Formula} {Γ : Multiset Formula} : -- 否定を左辺に導入する規則。
      LJ Γ (some A) → -- 前提：右辺がAだけのシーケントを証明する。
      LJ (Formula.neg A ::ₘ Γ) none -- 結論：¬Aを左辺に置き、右辺を空にする。
  | negRight {A : Formula} {Γ : Multiset Formula} : -- 否定を右辺に導入する規則。
      LJ (A ::ₘ Γ) none → -- 前提：Aを仮定すると空の右辺を導ける。
      LJ Γ (some (Formula.neg A)) -- 結論：右辺に¬Aを置く。
  | exLeft {A : Formula} {Γ : Multiset Formula} {Δ : Option Formula} {q : Nat} : -- ∃を左辺に導入する規則。
      LJ (Formula.openBinder A (.atom q) ::ₘ Γ) Δ → -- 前提：本体を新しい自由変数qで開いて証明する。
      q ∉ A.freeVars → -- qが本体Aに自由変数として現れないことを要求する。
      (∀ C ∈ Γ, q ∉ C.freeVars) → -- qが左辺の残りの文脈にも現れないことを要求する。
      q ∉ rightFreeVars Δ → -- qが右辺の式にも現れないことを要求する。
      LJ (Formula.ex A ::ₘ Γ) Δ -- 結論：本体を∃で閉じた式を左辺に置く。
  | exRight {A B : Formula} {Γ : Multiset Formula} : -- ∃を右辺に導入する規則。
      LJ Γ (some (Formula.openBinder A B)) → -- 前提：束縛変数に式Bを代入して証明する。
      LJ Γ (some (Formula.ex A)) -- 結論：存在量化した式を右辺に置く。
  | allLeft {A B : Formula} {Γ : Multiset Formula} {Δ : Option Formula} : -- ∀を左辺に導入する規則。
      LJ (Formula.openBinder A B ::ₘ Γ) Δ → -- 前提：本体の束縛変数に任意の式Bを代入する。
      LJ (Formula.all A ::ₘ Γ) Δ -- 結論：全称量化した式を左辺に置く。
  | allRight {A : Formula} {Γ : Multiset Formula} {q : Nat} : -- ∀を右辺に導入する規則。
      LJ Γ (some (Formula.openBinder A (.atom q))) → -- 前提：新しい命題変数qで本体を証明する。
      q ∉ A.freeVars → -- qが本体に自由変数として現れないことを要求する。
      (∀ C ∈ Γ, q ∉ C.freeVars) → -- qが左辺の文脈にも現れないことを要求する。
      LJ Γ (some (Formula.all A)) -- 結論：全称量化した式を右辺に置く。
  | weakeningLeft {A : Formula} {Γ : Multiset Formula} {Δ : Option Formula} : -- 左辺の弱化規則。
      LJ Γ Δ → -- 前提の証明に、
      LJ (A ::ₘ Γ) Δ -- 新しい仮定Aを追加しても証明できる。
  | weakeningRight {A : Formula} {Γ : Multiset Formula} : -- 右辺の弱化規則。
      LJ Γ none → -- 前提では右辺が空である。
      LJ Γ (some A) -- 結論では右辺にAを追加する。
  | contractionLeft {A : Formula} {Γ : Multiset Formula} {Δ : Option Formula} : -- 左辺の縮約規則。
      LJ (A ::ₘ A ::ₘ Γ) Δ → -- 前提で重複している仮定Aを、
      LJ (A ::ₘ Γ) Δ -- 結論では1つにまとめる。
  | cut {A : Formula} {Γ Γ' : Multiset Formula} {Δ' : Option Formula} : -- カット規則。中間式Aを使って2つの証明をつなぐ。
      LJ Γ (some A) → -- 前提1：右辺がカットする式Aだけのシーケント。
      LJ (A ::ₘ Γ') Δ' → -- 前提2：左辺にAを含むシーケントの証明。
      LJ (Γ + Γ') Δ' -- 結論：両前提の左辺を多重集合として合わせる。

end PaperLJ.Section3
