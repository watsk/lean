import SecondOrderPropositionalLogic.Section3.Valuation_section3
import Mathlib.Data.Finset.Powerset

namespace PaperSemantics.Section3.LK

open PaperLK.Section3

-- Definition 14の各行が対象とする式の形を表す述語。
-- いずれも「左辺または右辺の先頭に、その行の主式がある」ことを記録する。
def matchesLine1 (S : Sequent) : Prop :=
  ∃ A Γ, S.antecedent = Formula.neg A ::ₘ Γ

def matchesLine2 (S : Sequent) : Prop :=
  ∃ n A Δ, S.succedent = Formula.wrapAll n (.neg A) ::ₘ Δ

def matchesLine3 (S : Sequent) : Prop :=
  ∃ A B Γ, S.antecedent = Formula.conj A B ::ₘ Γ

def matchesLine4 (S : Sequent) : Prop :=
  ∃ n A B Δ, S.succedent = Formula.wrapAll n (.conj A B) ::ₘ Δ

def matchesLine5 (S : Sequent) : Prop :=
  ∃ A Γ, S.antecedent = Formula.ex A ::ₘ Γ

def matchesLine6 (S : Sequent) : Prop :=
  ∃ n A Δ, S.succedent = Formula.wrapAll n (.ex A) ::ₘ Δ

def matchesLine7 (S : Sequent) : Prop :=
  ∃ A Γ, S.antecedent = Formula.all A ::ₘ Γ

-- 式のリストを連言にまとめる。空リストは真、単一要素はその式とする。
-- 2要素以上の場合は、先頭と残りを順に連言で結ぶ。
def bigConjunction : List Formula → Formula
  | [] => .top
  | [A] => A
  | A :: B :: rest => .conj A (bigConjunction (B :: rest))

-- Section 3では∨を式の構成子として使わないため、有限選言は否定と連言で表す。
-- 空リストは偽、1要素は二重否定、複数要素はDe Morgan則の形で符号化する。
def bigDisjunction : List Formula → Formula
  | [] => .bot
  | [A] => .neg (.neg A)
  | A :: B :: rest =>
      .neg (.conj (.neg A) (bigConjunction ((B :: rest).map Formula.neg)))

-- 各命題変数について、指定された付値のとき真、そうでなければ偽となる式を作る。
-- その各リテラルをbigConjunctionでまとめることで、付値パターンを1つの式に符号化する。
def valuationPatternFormula (variableList : List Nat) (trueVariables : Finset Nat) : Formula :=
  bigConjunction (variableList.map fun p =>
    if p ∈ trueVariables then Formula.atom p else Formula.neg (.atom p))

-- Finsetで指定された命題変数だけを真にする、パターン評価用の付値。
def patternValuation (trueVariables : Finset Nat) : Valuation :=
  fun p => if p ∈ trueVariables then true else false

-- 存在量化子の導入に使う証人式を作る。
-- Sの自由変数上の付値パターンを列挙し、右辺側の残余条件を満たすものだけを選ぶ。
-- そのパターン上で開いた本体が真ならパターン式、偽なら⊥を割り当て、最後に選言化する。
noncomputable def existentialWitnessFormula (S : Sequent) (A : Formula) : Formula := by
  classical
  let variableList := (sequentFreeVars S).toList
  let patterns := (sequentFreeVars S).powerset.toList.filter fun trueVariables =>
    valuationClass S (patternValuation trueVariables) ∈
      rightResidualValuations S (.ex A)
  let encode := fun trueVariables : Finset Nat =>
    let v := patternValuation trueVariables
    if evalWith v (fun _ => false) (Formula.openBinder A .top) = true then
      valuationPatternFormula variableList trueVariables
    else
      Formula.bot
  exact bigDisjunction (patterns.map encode)

-- 全称量化子を左辺から分解するときに使う反例式を作る。
-- 左辺側の残余条件を満たす付値パターンのうち、本体が偽になるものを選び、
-- それ以外は⊥とすることで、必要な反例の存在を表す。
noncomputable def universalWitnessFormula (S : Sequent) (A : Formula) : Formula := by
  classical
  let variableList := (sequentFreeVars S).toList
  let patterns := (sequentFreeVars S).powerset.toList.filter fun trueVariables =>
    valuationClass S (patternValuation trueVariables) ∈
      leftResidualValuations S (.all A)
  let encode := fun trueVariables : Finset Nat =>
    let v := patternValuation trueVariables
    if evalWith v (fun _ => false) (Formula.openBinder A .top) = true then
      Formula.bot
    else
      valuationPatternFormula variableList trueVariables
  exact bigDisjunction (patterns.map encode)

-- Definition 14の6行目で使う証人を、n個の全称量化子の下へ戻した式。
-- まず全称 prefix を開いて本体 A+ を得て、そのシークエントの存在証人を作る。
-- 最後に新鮮変数を束縛変数へ戻し、元の式の束縛構造を保つ。
noncomputable def line6ExistentialFormula
    (Γ Δ : Multiset Formula) (n : Nat) (A : Formula) : Formula := by
  classical
  let S : Sequent := ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  let qVariables := Formula.freshVars n (sequentFreeVars S)
  let Aplus := match Formula.openAllPrefix qVariables (Formula.wrapAll n (.ex A)) with
    | .ex body => body
    | _ => .bot
  let gSequent : Sequent := ⟨Γ, Formula.ex Aplus ::ₘ Δ⟩
  let gAlpha := existentialWitnessFormula gSequent Aplus
  exact Formula.renameFreshVariablesToBound qVariables
    (Formula.openBinder Aplus gAlpha)

-- 全称 prefix の下にある否定本体を、指定した新鮮変数で開いて取り出す。
-- 入力の形が想定どおりでない場合の.bot分岐は、matchを全域関数にするためのもの。
noncomputable def openUniversalNegPrefix (n : Nat) (used : Finset Nat) (A : Formula) : Formula :=
  match Formula.openAllPrefix (Formula.freshVars n used)
      (Formula.wrapAll n (.neg A)) with
  | .neg B => B
  | _ => .bot

-- 2つの新鮮変数を対応するde Bruijn indexへ置換する具体例。
theorem renameFreshVariablesToBound_twoVariables (p q : Nat) (hpq : p ≠ q) :
    Formula.renameFreshVariablesToBound [p, q] (.conj (.atom p) (.atom q)) =
      .conj (.bound 1) (.bound 0) := by
  simp [Formula.renameFreshVariablesToBound, Formula.renameFreshVarsToBound,
      Formula.replaceFreeAtomWithBound, Ne.symm hpq]

-- 置換が量化子の内側でもindexをずらして、既存の束縛変数を壊さない具体例。
theorem renameFreshVariablesToBound_shiftsUnderBinder (p : Nat) :
    Formula.renameFreshVariablesToBound [p]
      (.all (.conj (.atom p) (.bound 0))) =
      .all (.conj (.bound 1) (.bound 0)) := by
  simp [Formula.renameFreshVariablesToBound, Formula.renameFreshVarsToBound,
    Formula.replaceFreeAtomWithBound]

-- S₀-treeの形を帰納型として表す。各コンストラクタはDefinition 14の1行に対応し、
-- 引数としてその行の前提シークエントの木を受け取る。
inductive S0TreeNode : Sequent → Type where
  -- 展開規則を適用できない素なシークエントを葉とする。
  | leaf {S : Sequent} (semiprime : IsSemiprimeSequent S) : S0TreeNode S
  -- 1行目: 左辺の否定を取り除き、否定されていた式を右辺へ移す。
  | line1 {A : Formula} {Γ Δ : Multiset Formula} :
      S0TreeNode ⟨Γ, A ::ₘ Δ⟩ →
      S0TreeNode ⟨.neg A ::ₘ Γ, Δ⟩
  -- 2行目: 右辺の全称否定prefixを開き、否定の中身を左辺へ移す。
  -- 1行目が使えない場合だけ適用できることをnotLine1で保持する。
  | line2 {n : Nat} {A : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩) :
      S0TreeNode
        ⟨openUniversalNegPrefix n
          (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩) A ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩
  -- 3行目: 左辺の連言を2つの構成要素に分解する。
  -- 先行する1・2行目が適用可能でないことも木のデータに含める。
  | line3 {A B : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Formula.conj A B ::ₘ Γ, Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Formula.conj A B ::ₘ Γ, Δ⟩) :
      S0TreeNode ⟨A ::ₘ B ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Formula.conj A B ::ₘ Γ, Δ⟩
  -- 4行目: 右辺の連言を分解するため、Aを右辺に置いた木とBを置いた木の両方が必要。
  | line4 {n : Nat} {A B : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩) :
      S0TreeNode ⟨Γ, Formula.wrapAll n A ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, Formula.wrapAll n B ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩
  -- 5行目: 左辺の存在式を新鮮な自由変数qで開く。
  -- freshはqが親シークエントに現れないことを保証し、固有変数条件に使う。
  | line5 {A : Formula} {Γ Δ : Multiset Formula} {q : Nat}
      (notLine1 : ¬ matchesLine1 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine4 : ¬ matchesLine4 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (fresh : q ∉ sequentFreeVars ⟨Formula.ex A ::ₘ Γ, Δ⟩) :
      S0TreeNode ⟨Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Formula.ex A ::ₘ Γ, Δ⟩
  -- 6行目: 右辺の存在式を、line6ExistentialFormulaで作った式に置き換える。
  -- 論文のA+とG'に関わる証人構成はline6ExistentialFormulaにまとめてある。
  | line6 {n : Nat} {A : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
      (notLine4 : ¬ matchesLine4 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
      (notLine5 : ¬ matchesLine5 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩) :
      S0TreeNode
        ⟨Γ,
          Formula.wrapAll n (line6ExistentialFormula Γ Δ n A) ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  -- 7行目: 左辺の全称式を、universalWitnessFormulaで作った式で開く。
  | line7 {A : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Formula.all A ::ₘ Γ, Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Formula.all A ::ₘ Γ, Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Formula.all A ::ₘ Γ, Δ⟩)
      (notLine4 : ¬ matchesLine4 ⟨Formula.all A ::ₘ Γ, Δ⟩)
      (notLine5 : ¬ matchesLine5 ⟨Formula.all A ::ₘ Γ, Δ⟩)
      (notLine6 : ¬ matchesLine6 ⟨Formula.all A ::ₘ Γ, Δ⟩) :
      S0TreeNode
        ⟨Formula.openBinder A (universalWitnessFormula ⟨Formula.all A ::ₘ Γ, Δ⟩ A)
          ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Formula.all A ::ₘ Γ, Δ⟩

-- S₀-treeは、根が意味論的に妥当であることと、その根を結論とする木の両方を保持する。
structure S0Tree (S₀ : Sequent) where
  rootIsTrue : IsS₀ S₀
  nodes : S0TreeNode S₀

end PaperSemantics.Section3.LK
