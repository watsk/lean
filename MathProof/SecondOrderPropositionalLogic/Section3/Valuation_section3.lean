import SecondOrderPropositionalLogic.Section3.LK_section3
import SecondOrderPropositionalLogic.Section3.LJ_section3

namespace PaperSemantics.Section3

-- 付値vは各自由命題変数に真偽値を割り当てる写像。
abbrev Valuation := Nat → Bool -- trueを真、falseを偽として表す。

namespace LK

-- LK側の式が、すべての束縛変数を正しく束縛していることを表す述語。
inductive WellScoped : Nat → PaperLK.Section3.Formula → Prop where -- 第1引数は現在有効な束縛変数の個数。
  | atom {depth n : Nat} : WellScoped depth (.atom n) -- 自由命題変数はどの深さでも使用できる。
  | bound {depth n : Nat} (h : n < depth) : WellScoped depth (.bound n) -- bound indexが範囲内なら有効。
  | top {depth : Nat} : WellScoped depth .top -- ⊤は常に有効な式。
  | bot {depth : Nat} : WellScoped depth .bot -- ⊥も常に有効な式。
  | conj {depth : Nat} {A B : PaperLK.Section3.Formula} : -- 連言の両方の部分式が有効なら、
      WellScoped depth A → WellScoped depth B → WellScoped depth (.conj A B) -- 連言全体も有効。
  | neg {depth : Nat} {A : PaperLK.Section3.Formula} : -- 否定の部分式が有効なら、
      WellScoped depth A → WellScoped depth (.neg A) -- 否定全体も有効。
  | ex {depth : Nat} {A : PaperLK.Section3.Formula} : -- 存在量化子の内側では束縛変数が1つ増える。
      WellScoped (depth + 1) A → WellScoped depth (.ex A) -- その深さで本体が有効なら式全体も有効。
  | all {depth : Nat} {A : PaperLK.Section3.Formula} : -- 全称量化子の内側でも束縛変数が1つ増える。
      WellScoped (depth + 1) A → WellScoped depth (.all A) -- その深さで本体が有効なら式全体も有効。

-- boundEnvは、現在有効な束縛変数に割り当てられた真偽値をindexで返す。
def evalWith (v : Valuation) (boundEnv : Nat → Bool) :
    PaperLK.Section3.Formula → Bool -- vと束縛変数環境のもとで式を評価する。
  | .atom n => v n -- 自由変数の真偽値は付値vから得る。
  | .bound n => boundEnv n -- 束縛変数の真偽値はde Bruijn indexで環境から得る。
  | .top => true -- ⊤の値は真。
  | .bot => false -- ⊥の値は偽。
  | .conj A B => evalWith v boundEnv A && evalWith v boundEnv B -- 連言は左右がともに真のとき真。
  | .neg A => !(evalWith v boundEnv A) -- 否定は中の式の真偽を反転する。
  | .ex A => -- ∃p Aは、pを真または偽にしたどちらかでAが真なら真。
      evalWith v (fun n => if n = 0 then true else boundEnv (n - 1)) A ||
      evalWith v (fun n => if n = 0 then false else boundEnv (n - 1)) A
  | .all A => -- ∀p Aは、pを真にした場合も偽にした場合もAが真なら真。
      evalWith v (fun n => if n = 0 then true else boundEnv (n - 1)) A &&
      evalWith v (fun n => if n = 0 then false else boundEnv (n - 1)) A

-- 論文のM_v(A)に相当する評価関数。wellScopedの証明によりdangling bound indexを除く。
def meaning (v : Valuation) (A : PaperLK.Section3.Formula)
    (_h : WellScoped 0 A) : Bool := -- 式Aは自由な束縛indexを持たないことを受け取る。
  evalWith v (fun _ => false) A -- 最上位に束縛変数はないため、初期環境は空とする。

-- 左辺・右辺の各式が、束縛変数について正しくスコープに入っていることを表す。
def WellScopedContext (Γ : Multiset PaperLK.Section3.Formula) : Prop := -- 式の多重集合全体のスコープ条件。
  ∀ A, A ∈ Γ → WellScoped 0 A -- Γに含まれるすべての式が深さ0で有効。

-- 論文のシークエント意味。左辺がすべて真なら、右辺に真の式がある。
def sequentMeaning (v : Valuation) (Γ Δ : Multiset PaperLK.Section3.Formula)
    (hΓ : WellScopedContext Γ) (hΔ : WellScopedContext Δ) : Prop := -- 付値vにおけるシークエントの真理条件。
  (∀ A, ∀ hA : A ∈ Γ, meaning v A (hΓ A hA) = true) →
    ∃ B, ∃ hB : B ∈ Δ, meaning v B (hΔ B hB) = true -- Γの全式が真なら、Δに真の式が存在する。

-- Definition 4で扱うシークエントを、左右の式の多重集合として表す。
structure Sequent where
  antecedent : Multiset PaperLK.Section3.Formula
  succedent : Multiset PaperLK.Section3.Formula
  deriving DecidableEq

-- シークエントに自由変数として現れる命題変数の有限集合。
noncomputable def sequentFreeVars (S : Sequent) : Finset Nat :=
  (S.antecedent.toList ++ S.succedent.toList).foldr
    (fun A vars => A.freeVars ∪ vars) ∅

-- シークエント内の自由変数について一致する二つの付値を同値とする。
noncomputable def valuationEquivalent (S : Sequent) (v w : Valuation) : Prop :=
  ∀ p ∈ sequentFreeVars S, v p = w p

-- 固定したシークエントに関する付値同値は同値関係である。
theorem valuationEquivalent_equivalence (S : Sequent) :
    Equivalence (valuationEquivalent S) := by
  constructor
  · intro v p hp
    rfl
  · intro v w hvw p hp
    exact (hvw p hp).symm
  · intro u v w huv hvw p hp
    exact (huv p hp).trans (hvw p hp)

-- 論文の v̄^S、すなわちvと同値な付値全体。
noncomputable def valuationClass (S : Sequent) (v : Valuation) : Set Valuation :=
  {w | valuationEquivalent S v w}

-- 論文の Γ-A を多重集合差 Γ - {A} で表し、Aをちょうど1回だけ取り除く。
def removeOneFormula (Γ : Multiset PaperLK.Section3.Formula)
    (A : PaperLK.Section3.Formula) : Multiset PaperLK.Section3.Formula :=
  Γ - ({A} : Multiset PaperLK.Section3.Formula)

-- 左辺に含まれる式がすべて真であること。
def antecedentTrue (v : Valuation) (Γ : Multiset PaperLK.Section3.Formula) : Prop :=
  ∀ A ∈ Γ, evalWith v (fun _ => false) A = true

-- 右辺に含まれる式がすべて偽であること。
def succedentFalse (v : Valuation) (Δ : Multiset PaperLK.Section3.Formula) : Prop :=
  ∀ A ∈ Δ, evalWith v (fun _ => false) A = false

-- 論文の V(A \\ S)：左辺からAを1つ除き、右辺をすべて偽にする付値同値類。
noncomputable def leftResidualValuations (S : Sequent)
    (A : PaperLK.Section3.Formula) : Set (Set Valuation) :=
  {C | ∃ v, C = valuationClass S v ∧
    antecedentTrue v (removeOneFormula S.antecedent A) ∧
    succedentFalse v S.succedent}

-- 論文の V(S / A)：左辺をすべて真にし、右辺からAを1つ除いた式をすべて偽にする同値類。
noncomputable def rightResidualValuations (S : Sequent)
    (A : PaperLK.Section3.Formula) : Set (Set Valuation) :=
  {C | ∃ v, C = valuationClass S v ∧
    antecedentTrue v S.antecedent ∧
    succedentFalse v (removeOneFormula S.succedent A)}

-- 論文の S₀条件。特定の一つではなく、すべての付値で真となるシークエントを表す。
def IsS₀ (S : Sequent) : Prop :=
  ∀ v, antecedentTrue v S.antecedent →
    ∃ A, A ∈ S.succedent ∧ evalWith v (fun _ => false) A = true

abbrev IsPrimeFormula := PaperLK.Section3.IsPrimeFormula

abbrev IsUniversalPrimeFormula := PaperLK.Section3.IsUniversalPrimeFormula

def IsSemiprimeSequent (S : Sequent) : Prop :=
  PaperLK.Section3.IsSemiprimeSequent S.antecedent S.succedent

end LK

namespace LJ

-- LJ側の独立した式型についても、束縛変数の正しさを定義する。
inductive WellScoped : Nat → PaperLJ.Section3.Formula → Prop where -- 第1引数は現在有効な束縛変数の個数。
  | atom {depth n : Nat} : WellScoped depth (.atom n) -- 自由命題変数はどの深さでも使用できる。
  | bound {depth n : Nat} (h : n < depth) : WellScoped depth (.bound n) -- bound indexが範囲内なら有効。
  | top {depth : Nat} : WellScoped depth .top -- ⊤は常に有効な式。
  | bot {depth : Nat} : WellScoped depth .bot -- ⊥も常に有効な式。
  | conj {depth : Nat} {A B : PaperLJ.Section3.Formula} : -- 連言の両方の部分式が有効なら、
      WellScoped depth A → WellScoped depth B → WellScoped depth (.conj A B) -- 連言全体も有効。
  | neg {depth : Nat} {A : PaperLJ.Section3.Formula} : -- 否定の部分式が有効なら、
      WellScoped depth A → WellScoped depth (.neg A) -- 否定全体も有効。
  | ex {depth : Nat} {A : PaperLJ.Section3.Formula} : -- 存在量化子の内側では束縛変数が1つ増える。
      WellScoped (depth + 1) A → WellScoped depth (.ex A) -- その深さで本体が有効なら式全体も有効。
  | all {depth : Nat} {A : PaperLJ.Section3.Formula} : -- 全称量化子の内側でも束縛変数が1つ増える。
      WellScoped (depth + 1) A → WellScoped depth (.all A) -- その深さで本体が有効なら式全体も有効。

-- LJの式を、自由変数の付値と束縛変数の環境に従って評価する。
def evalWith (v : Valuation) (boundEnv : Nat → Bool) :
    PaperLJ.Section3.Formula → Bool -- vと束縛変数環境のもとで式を評価する。
  | .atom n => v n -- 自由変数の真偽値は付値vから得る。
  | .bound n => boundEnv n -- 束縛変数の真偽値はde Bruijn indexで環境から得る。
  | .top => true -- ⊤の値は真。
  | .bot => false -- ⊥の値は偽。
  | .conj A B => evalWith v boundEnv A && evalWith v boundEnv B -- 連言は左右がともに真のとき真。
  | .neg A => !(evalWith v boundEnv A) -- 否定は中の式の真偽を反転する。
  | .ex A => -- ∃p Aは、pを真または偽にしたどちらかでAが真なら真。
      evalWith v (fun n => if n = 0 then true else boundEnv (n - 1)) A ||
      evalWith v (fun n => if n = 0 then false else boundEnv (n - 1)) A
  | .all A => -- ∀p Aは、pを真にした場合も偽にした場合もAが真なら真。
      evalWith v (fun n => if n = 0 then true else boundEnv (n - 1)) A &&
      evalWith v (fun n => if n = 0 then false else boundEnv (n - 1)) A

-- 論文のM_v(A)に相当するLJ用評価関数。
def meaning (v : Valuation) (A : PaperLJ.Section3.Formula)
    (_h : WellScoped 0 A) : Bool := -- 式Aがwell-scopedであることを引数に取る。
  evalWith v (fun _ => false) A -- 最上位に束縛変数はないため、初期環境は空とする。

-- 左辺のすべての式が、束縛変数について正しくスコープに入っていることを表す。
def WellScopedContext (Γ : Multiset PaperLJ.Section3.Formula) : Prop := -- 式の多重集合全体のスコープ条件。
  ∀ A, A ∈ Γ → WellScoped 0 A -- Γに含まれるすべての式が深さ0で有効。

-- LJの右辺は空か式1つなので、その式があればスコープの正しさを要求する。
def WellScopedRight : Option PaperLJ.Section3.Formula → Prop
  | none => True -- 空の右辺にはスコープ条件がない。
  | some A => WellScoped 0 A -- 右辺に式があれば深さ0で有効であることを要求する。

-- LJの右辺の意味。空の右辺は偽、式があればその式の意味を使う。
def rightMeaning (v : Valuation) :
    (Δ : Option PaperLJ.Section3.Formula) → WellScopedRight Δ → Bool -- 右辺の構造に応じた真理値。
  | none, _ => false -- 空の右辺には真となる式がない。
  | some A, hA => meaning v A hA -- 式がある場合は既存の式の意味を使う。

-- 論文のシークエント意味。左辺がすべて真なら、右辺も真である。
def sequentMeaning (v : Valuation) (Γ : Multiset PaperLJ.Section3.Formula)
    (Δ : Option PaperLJ.Section3.Formula) (hΓ : WellScopedContext Γ)
    (hΔ : WellScopedRight Δ) : Prop := -- 付値vにおけるシークエントの真理条件。
  (∀ A, ∀ hA : A ∈ Γ, meaning v A (hΓ A hA) = true) →
    rightMeaning v Δ hΔ = true -- Γの全式が真なら、唯一の右辺（あれば）も真。

end LJ

example (v : Valuation) :
    LK.evalWith v (fun _ => false) (.all (.bound 0)) = false := by
  rfl

example (v : Valuation) :
    LJ.evalWith v (fun _ => false) (.all (.bound 0)) = false := by
  rfl

end PaperSemantics.Section3
