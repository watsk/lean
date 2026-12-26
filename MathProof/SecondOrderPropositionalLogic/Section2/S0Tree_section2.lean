import SecondOrderPropositionalLogic.Section2.Valuation_section2
import SecondOrderPropositionalLogic.Section2.LK_soundness
import Mathlib.Data.Finset.Powerset

-- Section 2の意味論的構成をまとめる名前空間。
-- Lean組み込みの論理記号や他体系の定義と区別するため、論文用の定義をここに置く。
namespace PaperSemantics.Section2.LK

open PaperLK.Section2

-- 論文の有限連言 ∧Γ。
-- 空列は⊤、1式だけの列はその式とし、複数式は左から連言にする。
def bigConjunction : List Formula → Formula
  | [] => .top
  | [A] => A
  | A :: B :: rest => .conj A (bigConjunction (B :: rest))

-- 論文の有限選言 ∨Γ。
-- この体系の基本記号に選言がないため、¬と∧で同値な形に展開している。
-- 空列は⊥、1式の場合も二重否定を使って体系内の形にそろえる。
def bigDisjunction : List Formula → Formula
  | [] => .bot
  | [A] => .neg (.neg A)
  | A :: B :: rest =>
      .neg (.conj (.neg A) (bigConjunction ((B :: rest).map Formula.neg)))

-- 式に束縛変数や存在量化子が含まれないこと。
-- 有限パターン式や、line 6の証人式が量化子を含まないことの確認に使う。
def IsQuantifierFree : Formula → Prop
  | .atom _ | .top | .bot => True
  | .conj A B => IsQuantifierFree A ∧ IsQuantifierFree B
  | .neg A => IsQuantifierFree A
  | .bound _ | .ex _ => False

-- 量化子自由な式だけから作った有限連言も量化子自由である。
theorem bigConjunction_quantifierFree (formulas : List Formula)
    (h : ∀ A ∈ formulas, IsQuantifierFree A) :
    IsQuantifierFree (bigConjunction formulas) := by
  induction formulas with
  | nil => simp [bigConjunction, IsQuantifierFree]
  | cons A formulas ih =>
      cases formulas with
      | nil => exact h A (by simp)
      | cons B rest =>
          change IsQuantifierFree A ∧ IsQuantifierFree (bigConjunction (B :: rest))
          constructor
          · exact h A (by simp)
          · apply ih
            intro C hC
            exact h C (by simp [hC])

-- 同様に、有限選言の¬・∧による展開も量化子自由性を保つ。
theorem bigDisjunction_quantifierFree (formulas : List Formula)
    (h : ∀ A ∈ formulas, IsQuantifierFree A) :
    IsQuantifierFree (bigDisjunction formulas) := by
  induction formulas with
  | nil => simp [bigDisjunction, IsQuantifierFree]
  | cons A formulas ih =>
      cases formulas with
      | nil => exact h A (by simp)
      | cons B rest =>
          simp only [bigDisjunction, IsQuantifierFree]
          constructor
          · exact h A (by simp)
          · apply bigConjunction_quantifierFree
            intro C hC
            obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
            simp [IsQuantifierFree, h D (by simp [hD])]

-- trueVarsに含まれる変数を真、それ以外を偽にする有限パターンを式で表す。
-- variableNamesにある変数について、正または否定の形をすべて連言する。
def valuationPatternFormula (variableNames : List Nat) (trueVars : Finset Nat) : Formula :=
  bigConjunction (variableNames.map fun p =>
    if p ∈ trueVars then Formula.atom p else Formula.neg (.atom p))

theorem valuationPatternFormula_quantifierFree (variableNames : List Nat)
    (trueVars : Finset Nat) :
    IsQuantifierFree (valuationPatternFormula variableNames trueVars) := by
  apply bigConjunction_quantifierFree
  intro A hA
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  by_cases h : p ∈ trueVars <;> simp [valuationPatternFormula, h, IsQuantifierFree]

-- FV(S)上の真にする変数集合を指定し、そのパターンを代表する付値を作る。
-- FV(S)の外での値はfalseに固定する。S上の評価だけを代表させるためである。
def patternValuation (trueVars : Finset Nat) : Valuation :=
  fun p => if p ∈ trueVars then true else false

-- 式が論文の「素式」（命題変数または⊤・⊥）であること。
-- boundや複合式は素式に含めない。
def IsPrimeFormula : Formula → Prop
  | .atom _ => True
  | .top => True
  | .bot => True
  | _ => False

-- 左右の文脈がすべて素式からなるシークエント。
-- S₀-treeの葉では、この条件が満たされる。
def IsPrimeSequent (S : Sequent) : Prop :=
  (∀ A ∈ S.antecedent, IsPrimeFormula A) ∧
    (∀ A ∈ S.succedent, IsPrimeFormula A)

-- Definition 5 line 1から6の「左辺／右辺に主式がある」条件。
-- Multisetのconsで主式を先頭に取り出した形として、各規則の適用可能性を表す。
def matchesLine1 (S : Sequent) : Prop :=
  ∃ A Γ, S.antecedent = Formula.neg A ::ₘ Γ

def matchesLine2 (S : Sequent) : Prop :=
  ∃ A Δ, S.succedent = Formula.neg A ::ₘ Δ

def matchesLine3 (S : Sequent) : Prop :=
  ∃ A B Γ, S.antecedent = Formula.conj A B ::ₘ Γ

def matchesLine4 (S : Sequent) : Prop :=
  ∃ A B Δ, S.succedent = Formula.conj A B ::ₘ Δ

def matchesLine5 (S : Sequent) : Prop :=
  ∃ A Γ, S.antecedent = Formula.ex A ::ₘ Γ

def matchesLine6 (S : Sequent) : Prop :=
  ∃ A Δ, S.succedent = Formula.ex A ::ₘ Δ

-- Definition 5 line 6で使うGαを有限式として構成する。
-- FV(S)上の全真偽パターンを列挙し、右残余に属する同値類の代表だけを残す。
-- 各代表について、量化子本体を真にするパターン式を選言としてまとめる。
noncomputable def existentialWitnessFormula (S : Sequent) (A : Formula) : Formula := by
  classical
  let variableList := sequentFreeVars S |>.toList
  let patterns := (sequentFreeVars S).powerset.toList.filter fun trueVars =>
    valuationClass S (patternValuation trueVars) ∈
      rightResidualValuations S (.ex A)
  let codeFormula := fun trueVars : Finset Nat =>
    let v := patternValuation trueVars
    if evalWith v (fun _ => false) (Formula.openBinder A .top) = true then
      valuationPatternFormula variableList trueVars
    else
      Formula.bot
  exact bigDisjunction (patterns.map codeFormula)

theorem existentialWitness_quantifierFree (S : Sequent) (A : Formula) :
    IsQuantifierFree (existentialWitnessFormula S A) := by
  classical
  unfold existentialWitnessFormula
  apply bigDisjunction_quantifierFree
  intro B hB
  obtain ⟨trueVars, _, rfl⟩ := List.mem_map.mp hB
  dsimp
  split
  · exact valuationPatternFormula_quantifierFree _ _
  · trivial

-- 量化子自由式には束縛変数が現れないため、深さ0でwell-scopedである。
theorem quantifierFree_wellScoped {A : Formula} (h : IsQuantifierFree A) :
    WellScoped 0 A := by
  induction A with
  | atom n => exact .atom
  | bound n => cases h
  | top => exact .top
  | bot => exact .bot
  | conj A B ihA ihB =>
      exact .conj (ihA h.1) (ihB h.2)
  | neg A ih => exact .neg (ih h)
  | ex A => cases h

-- Definition 5の展開規則を有限木として表す。
-- 添字Sはこのノードのシークエント。各構成子の子は規則適用後のシークエントを根とする。
-- 各規則の否定条件は、論文の「先に使える規則を優先する」という適用順を記録する。
inductive S0TreeNode : Sequent → Type where
  -- 展開規則がなくなった素式シークエントを葉にする。
  | leaf {S : Sequent} (prime : IsPrimeSequent S) : S0TreeNode S
  -- 左の否定を右へ移し、否定の内側を調べる。
  | line1 {A : Formula} {Γ Δ : Multiset Formula} :
      S0TreeNode ⟨Γ, A ::ₘ Δ⟩ →
      S0TreeNode ⟨Formula.neg A ::ₘ Γ, Δ⟩
  -- line 1が使えない場合の右辺の否定規則。
  | line2 {A : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.neg A ::ₘ Δ⟩) :
      S0TreeNode ⟨A ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Γ, Formula.neg A ::ₘ Δ⟩
  -- line 1・2が使えない場合、左辺の連言を二つの式に展開する。
  | line3 {A B : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Formula.conj A B ::ₘ Γ, Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Formula.conj A B ::ₘ Γ, Δ⟩) :
      S0TreeNode ⟨A ::ₘ B ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Formula.conj A B ::ₘ Γ, Δ⟩
  -- line 1〜3が使えない場合、右辺の連言を二つの子に分ける。
  | line4 {A B : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.conj A B ::ₘ Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Γ, Formula.conj A B ::ₘ Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Γ, Formula.conj A B ::ₘ Δ⟩) :
      S0TreeNode ⟨Γ, A ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, B ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, Formula.conj A B ::ₘ Δ⟩
  -- line 1〜4が使えない場合、freshな命題変数で左の存在量化子を開く。
  | line5 {A : Formula} {Γ Δ : Multiset Formula} {q : Nat}
      (notLine1 : ¬ matchesLine1 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (notLine4 : ¬ matchesLine4 ⟨Formula.ex A ::ₘ Γ, Δ⟩)
      (fresh : q ∉ sequentFreeVars ⟨Formula.ex A ::ₘ Γ, Δ⟩) :
      S0TreeNode ⟨Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ →
      S0TreeNode ⟨Formula.ex A ::ₘ Γ, Δ⟩
  -- line 1〜5が使えない場合、右の存在量化子をGαで開く。
  | line6 {A : Formula} {Γ Δ : Multiset Formula}
      (notLine1 : ¬ matchesLine1 ⟨Γ, Formula.ex A ::ₘ Δ⟩)
      (notLine2 : ¬ matchesLine2 ⟨Γ, Formula.ex A ::ₘ Δ⟩)
      (notLine3 : ¬ matchesLine3 ⟨Γ, Formula.ex A ::ₘ Δ⟩)
      (notLine4 : ¬ matchesLine4 ⟨Γ, Formula.ex A ::ₘ Δ⟩)
      (notLine5 : ¬ matchesLine5 ⟨Γ, Formula.ex A ::ₘ Δ⟩) :
      S0TreeNode
        ⟨Γ, Formula.openBinder A (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A)
          ::ₘ Δ⟩ →
      S0TreeNode ⟨Γ, Formula.ex A ::ₘ Δ⟩

-- 真なシークエントを根とし、葉がすべて素式シークエントであるS₀-tree。
-- S0TreeNodeが構文木を、rootIsTrueが根の意味論的条件を担う。
structure S0Tree (S₀ : Sequent) where
  rootIsTrue : IsS₀ S₀
  nodes : S0TreeNode S₀

-- 開いた式が真なら、対応する存在量化式も真である。
-- 置換した原子命題の値は、量化された変数に割り当てる真偽値として読める。
theorem eval_openBinder_atom_true_implies_ex (v : Valuation) (A : Formula) (q : Nat)
    (h : evalWith v (fun _ => false) (Formula.openBinder A (.atom q)) = true) :
    evalWith v (fun _ => false) (.ex A) = true := by
  change meaningTotal v (.ex A) = true
  rw [meaningTotal_ex]
  cases hq : v q with
  | false =>
      have hEnv :
          openEvalEnv v (fun _ => false) 0 (.atom q) =
            openEvalEnv v (fun _ => false) 0 .bot := by
        funext n
        by_cases hn : n = 0 <;> simp [openEvalEnv, evalWith, hn, hq]
      have hBot : evalWith v (fun _ => false) (Formula.openBinder A .bot) = true := by
        rw [evalWith_openBinder, ← hEnv]
        simpa [evalWith_openBinder] using h
      simp [meaningTotal, hBot]
  | true =>
      have hEnv :
          openEvalEnv v (fun _ => false) 0 (.atom q) =
            openEvalEnv v (fun _ => false) 0 .top := by
        funext n
        by_cases hn : n = 0 <;> simp [openEvalEnv, evalWith, hn, hq]
      have hTop : evalWith v (fun _ => false) (Formula.openBinder A .top) = true := by
        rw [evalWith_openBinder, ← hEnv]
        simpa [evalWith_openBinder] using h
      simp [meaningTotal, hTop]

-- Definition 5の各展開規則で、真な親シークエントから子シークエントの真理性を得る。
theorem lemma7_line1 {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Formula.neg A ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨Γ, A ::ₘ Δ⟩ := by
  intro v hΓ
  by_cases hA : evalWith v (fun _ => false) A = true
  · exact ⟨A, Multiset.mem_cons.mpr (Or.inl rfl), hA⟩
  · have hNeg : evalWith v (fun _ => false) (Formula.neg A) = true := by
      simp [evalWith, hA]
    have hLeft : antecedentTrue v (Formula.neg A ::ₘ Γ) := by
      intro C hC
      rcases Multiset.mem_cons.mp hC with hEq | hC
      · simpa [hEq] using hNeg
      · exact hΓ C hC
    obtain ⟨B, hB, hBTrue⟩ := hParent v hLeft
    exact ⟨B, Multiset.mem_cons.mpr (Or.inr hB), hBTrue⟩

theorem lemma7_line2 {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.neg A ::ₘ Δ⟩) :
    IsS₀ ⟨A ::ₘ Γ, Δ⟩ := by
  intro v hLeft
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr hC))
  obtain ⟨B, hB, hBTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hB with hEq | hB
  · subst B
    have hA : evalWith v (fun _ => false) A = true :=
      hLeft A (Multiset.mem_cons.mpr (Or.inl rfl))
    simp [evalWith, hA] at hBTrue
  · exact ⟨B, hB, hBTrue⟩

theorem lemma7_line3 {A B : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Formula.conj A B ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨A ::ₘ B ::ₘ Γ, Δ⟩ := by
  intro v hLeft
  have hA : evalWith v (fun _ => false) A = true :=
    hLeft A (Multiset.mem_cons.mpr (Or.inl rfl))
  have hB : evalWith v (fun _ => false) B = true :=
    hLeft B (Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inl rfl))))
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr hC))))
  have hConj : evalWith v (fun _ => false) (Formula.conj A B) = true := by
    simp [evalWith, hA, hB]
  have hParentLeft : antecedentTrue v (Formula.conj A B ::ₘ Γ) := by
    intro C hC
    rcases Multiset.mem_cons.mp hC with hEq | hC
    · simpa [hEq] using hConj
    · exact hΓ C hC
  exact hParent v hParentLeft

theorem lemma7_line4_left {A B : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.conj A B ::ₘ Δ⟩) :
    IsS₀ ⟨Γ, A ::ₘ Δ⟩ := by
  intro v hΓ
  obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hC with hEq | hC
  · subst C
    have hAnd : evalWith v (fun _ => false) A = true ∧
      evalWith v (fun _ => false) B = true := by
      simpa only [evalWith, Bool.and_eq_true] using hCTrue
    have hA := hAnd.1
    exact ⟨A, Multiset.mem_cons.mpr (Or.inl rfl), hA⟩
  · exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩

theorem lemma7_line4_right {A B : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.conj A B ::ₘ Δ⟩) :
    IsS₀ ⟨Γ, B ::ₘ Δ⟩ := by
  intro v hΓ
  obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hC with hEq | hC
  · subst C
    have hAnd : evalWith v (fun _ => false) A = true ∧
      evalWith v (fun _ => false) B = true := by
      simpa only [evalWith, Bool.and_eq_true] using hCTrue
    have hB := hAnd.2
    exact ⟨B, Multiset.mem_cons.mpr (Or.inl rfl), hB⟩
  · exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩

theorem lemma7_line5 {A : Formula} {Γ Δ : Multiset Formula} {q : Nat}
    (hParent : IsS₀ ⟨Formula.ex A ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ := by
  intro v hLeft
  have hOpen :
      evalWith v (fun _ => false) (Formula.openBinder A (.atom q)) = true :=
    hLeft _ (Multiset.mem_cons.mpr (Or.inl rfl))
  have hEx := eval_openBinder_atom_true_implies_ex v A q hOpen
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr hC))
  have hParentLeft : antecedentTrue v (Formula.ex A ::ₘ Γ) := by
    intro C hC
    rcases Multiset.mem_cons.mp hC with hEq | hC
    · simpa [hEq] using hEx
    · exact hΓ C hC
  exact hParent v hParentLeft

theorem bigConjunction_true_iff (v : Valuation) (formulas : List Formula) :
    evalWith v (fun _ => false) (bigConjunction formulas) = true ↔
      ∀ A ∈ formulas, evalWith v (fun _ => false) A = true := by
  induction formulas with
  | nil => simp [bigConjunction, evalWith]
  | cons A formulas ih =>
      cases formulas with
      | nil => simp [bigConjunction]
      | cons B rest =>
          simp only [bigConjunction, evalWith, Bool.and_eq_true]
          constructor
          · rintro ⟨hA, hRest⟩ C hC
            rcases List.mem_cons.mp hC with hEq | hC
            · subst C
              exact hA
            · exact ih.mp hRest C hC
          · intro h
            constructor
            · exact h A (by simp)
            · apply ih.mpr
              intro C hC
              exact h C (List.mem_cons.mpr (Or.inr hC))

theorem bool_and_false_iff (a b : Bool) :
    (a && b) = false ↔ a = false ∨ b = false := by
  cases a <;> cases b <;> decide

theorem bigConjunction_false_iff (v : Valuation) (formulas : List Formula) :
    evalWith v (fun _ => false) (bigConjunction formulas) = false ↔
      ∃ A ∈ formulas, evalWith v (fun _ => false) A = false := by
  induction formulas with
  | nil => simp [bigConjunction, evalWith]
  | cons A formulas ih =>
      cases formulas with
      | nil => simp [bigConjunction, evalWith]
      | cons B rest =>
          simp only [bigConjunction, evalWith, bool_and_false_iff, List.mem_cons]
          rw [ih]
          simp

theorem bigDisjunction_true_iff (v : Valuation) (formulas : List Formula) :
    evalWith v (fun _ => false) (bigDisjunction formulas) = true ↔
      ∃ A ∈ formulas, evalWith v (fun _ => false) A = true := by
  cases formulas with
  | nil => simp [bigDisjunction, evalWith]
  | cons A formulas =>
      cases formulas with
      | nil => simp [bigDisjunction, evalWith]
      | cons B rest =>
          have hTail :
              evalWith v (fun _ => false)
                  (bigConjunction ((B :: rest).map Formula.neg)) = false ↔
                ∃ C ∈ B :: rest, evalWith v (fun _ => false) C = true := by
            rw [bigConjunction_false_iff]
            simp [List.mem_map, evalWith]
          constructor
          · intro h
            have hOr :
                evalWith v (fun _ => false) A = true ∨
                  evalWith v (fun _ => false)
                    (bigConjunction ((B :: rest).map Formula.neg)) = false := by
              cases hA : evalWith v (fun _ => false) A <;>
                cases hTailValue :
                    evalWith v (fun _ => false)
                      (bigConjunction ((B :: rest).map Formula.neg)) <;>
                simp_all [bigDisjunction, evalWith]
            rcases hOr with hA | hRest
            · exact ⟨A, by simp, hA⟩
            · obtain ⟨C, hC, hCTrue⟩ := hTail.mp hRest
              exact ⟨C, by simp [hC], hCTrue⟩
          · rintro ⟨C, hC, hCTrue⟩
            rcases List.mem_cons.mp hC with hEq | hC
            · subst C
              simpa [bigDisjunction, evalWith, hCTrue]
            · have hTailFalse :
                  evalWith v (fun _ => false)
                    (bigConjunction ((B :: rest).map Formula.neg)) = false :=
                hTail.mpr ⟨C, hC, hCTrue⟩
              have hTailFalse' :
                  evalWith v (fun _ => false)
                    (bigConjunction (Formula.neg B :: rest.map Formula.neg)) = false := by
                simpa using hTailFalse
              simp [bigDisjunction, evalWith, hTailFalse']

-- 評価に関係する自由変数上で付値が一致すれば、式の評価も一致する。
theorem evalWith_congr_freeVars (v w : Valuation) (boundEnv : Nat → Bool)
    (A : Formula) (h : ∀ p ∈ A.freeVars, v p = w p) :
    evalWith v boundEnv A = evalWith w boundEnv A := by
  induction A generalizing boundEnv with
  | atom n =>
      exact h n (by simp [Formula.freeVars])
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      have hA : ∀ p ∈ A.freeVars, v p = w p := by
        intro p hp
        exact h p (by simp [Formula.freeVars, hp])
      have hB : ∀ p ∈ B.freeVars, v p = w p := by
        intro p hp
        exact h p (by simp [Formula.freeVars, hp])
      simp [evalWith, ihA boundEnv hA, ihB boundEnv hB]
  | neg A ih =>
      simp only [Formula.freeVars] at h
      simp [evalWith, ih boundEnv h]
  | ex A ih =>
      simp only [Formula.freeVars] at h
      simp only [evalWith, ih (fun n => if n = 0 then true else boundEnv (n - 1)) h,
        ih (fun n => if n = 0 then false else boundEnv (n - 1)) h]

private theorem freeVars_subset_foldr (A : Formula) (formulas : List Formula)
    (hA : A ∈ formulas) :
    A.freeVars ⊆ formulas.foldr (fun C vars => C.freeVars ∪ vars) ∅ := by
  induction formulas with
  | nil => simp at hA
  | cons C formulas ih =>
      simp only [List.mem_cons] at hA
      simp only [List.foldr]
      intro p hp
      simp only [Finset.mem_union]
      rcases hA with hEq | hA
      · subst C
        exact Or.inl hp
      · exact Or.inr (ih hA hp)

theorem freeVars_subset_sequentFreeVars (S : Sequent) {A : Formula}
    (hA : A ∈ S.antecedent ∨ A ∈ S.succedent) :
    A.freeVars ⊆ sequentFreeVars S := by
  unfold sequentFreeVars
  apply freeVars_subset_foldr A _
  apply List.mem_append.mpr
  rcases hA with hA | hA
  · exact Or.inl (Multiset.mem_toList.mpr hA)
  · exact Or.inr (Multiset.mem_toList.mpr hA)

private noncomputable def trueVariablesOn (S : Sequent) (v : Valuation) : Finset Nat :=
  (sequentFreeVars S).filter fun p => v p = true

theorem patternValuation_agrees (S : Sequent) (v : Valuation) :
    ∀ p ∈ sequentFreeVars S,
      patternValuation (trueVariablesOn S v) p = v p := by
  intro p hp
  cases hv : v p <;>
    simp [patternValuation, trueVariablesOn, Finset.mem_filter, hp, hv]

theorem valuationPatternFormula_eval_true (v : Valuation) (variableNames : List Nat)
    (trueVars : Finset Nat)
    (h : ∀ p ∈ variableNames, v p = if p ∈ trueVars then true else false) :
    evalWith v (fun _ => false) (valuationPatternFormula variableNames trueVars) = true := by
  apply (bigConjunction_true_iff v _).2
  intro B hB
  obtain ⟨p, hp, hFormula⟩ := List.mem_map.mp hB
  by_cases hMember : p ∈ trueVars
  · have hValue : v p = true := by simpa [hMember] using h p hp
    rw [← hFormula]
    simp [hMember, evalWith, hValue]
  · have hValue : v p = false := by simpa [hMember] using h p hp
    rw [← hFormula]
    simp [hMember, evalWith, hValue]

theorem valuationPatternFormula_eval_true_implies_agree (v : Valuation)
    (variableNames : List Nat) (trueVars : Finset Nat)
    (hEval :
      evalWith v (fun _ => false)
        (valuationPatternFormula variableNames trueVars) = true) :
    ∀ p ∈ variableNames, v p = if p ∈ trueVars then true else false := by
  have hall :=
    (bigConjunction_true_iff v _).mp hEval
  intro p hp
  have hLiteral := hall
    (if p ∈ trueVars then Formula.atom p else Formula.neg (.atom p))
    (List.mem_map.mpr ⟨p, hp, rfl⟩)
  by_cases hMember : p ∈ trueVars
  · simpa [valuationPatternFormula, hMember, evalWith] using hLiteral
  · have hValue : v p = false := by
      simpa [valuationPatternFormula, hMember, evalWith] using hLiteral
    simp [hMember, hValue]

theorem valuationClass_eq_of_equivalent (S : Sequent) (v w : Valuation)
    (h : valuationEquivalent S v w) :
    valuationClass S v = valuationClass S w := by
  apply Set.ext
  intro u
  simp only [valuationClass, Set.mem_setOf_eq]
  constructor
  · intro huv p hp
    exact (h p hp).symm.trans (huv p hp)
  · intro huw p hp
    exact (h p hp).trans (huw p hp)

theorem existentialWitness_true_implies_top_true (S : Sequent) (A : Formula)
    (hMain : Formula.ex A ∈ S.succedent)
    (v : Valuation)
    (h : evalWith v (fun _ => false) (existentialWitnessFormula S A) = true) :
    evalWith v (fun _ => false) (Formula.openBinder A .top) = true := by
  classical
  unfold existentialWitnessFormula at h
  dsimp only at h
  obtain ⟨term, hPattern, hTermTrue⟩ :=
    (bigDisjunction_true_iff v _).mp h
  obtain ⟨patternVars, _, hCodeEq⟩ := List.mem_map.mp hPattern
  by_cases hTop :
      evalWith (patternValuation patternVars) (fun _ => false)
        (Formula.openBinder A .top) = true
  · have hPatternEval :
        evalWith v (fun _ => false) (valuationPatternFormula
          (sequentFreeVars S).toList patternVars) = true := by
      rw [← hCodeEq] at hTermTrue
      simpa [hTop] using hTermTrue
    have hAllAgree : ∀ p ∈ sequentFreeVars S,
        v p = patternValuation patternVars p := by
      intro p hp
      have hMatch :=
        valuationPatternFormula_eval_true_implies_agree v
          (sequentFreeVars S).toList patternVars hPatternEval p
          (Finset.mem_toList.mpr hp)
      simpa [patternValuation] using hMatch
    have hAgree : ∀ p ∈ (Formula.openBinder A .top).freeVars,
        v p = patternValuation patternVars p := by
      intro p hp
      have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
        Finset.Subset.trans (freeVars_openBinder_top_subset A)
          (freeVars_subset_sequentFreeVars S (A := Formula.ex A) (Or.inr hMain))
      exact hAllAgree p (hSupport hp)
    have hEval := evalWith_congr_freeVars v (patternValuation patternVars)
      (fun _ => false) (Formula.openBinder A .top) hAgree
    rw [hEval]
    exact hTop
  · rw [← hCodeEq] at hTermTrue
    simp [hTop, evalWith] at hTermTrue

-- 残余に属する付値では、有限証人式Gαが真になる。
theorem existentialWitness_true_of_residual (S : Sequent) (A : Formula)
    (hMain : Formula.ex A ∈ S.succedent)
    (v : Valuation)
    (hLeft : antecedentTrue v S.antecedent)
    (hRight : succedentFalse v (removeOneFormula S.succedent (.ex A)))
    (hTop : evalWith v (fun _ => false) (Formula.openBinder A .top) = true) :
    evalWith v (fun _ => false) (existentialWitnessFormula S A) = true := by
  classical
  let trueVars := trueVariablesOn S v
  have hEquiv : valuationEquivalent S v (patternValuation trueVars) := by
    intro p hp
    exact (patternValuation_agrees S v p hp).symm
  have hClassEq := valuationClass_eq_of_equivalent S v (patternValuation trueVars) hEquiv
  have hResidual : valuationClass S v ∈ rightResidualValuations S (.ex A) := by
    exact ⟨v, rfl, hLeft, hRight⟩
  have hPatternResidual :
      valuationClass S (patternValuation trueVars) ∈ rightResidualValuations S (.ex A) := by
    rw [← hClassEq]
    exact hResidual
  have hVarsSubset : trueVars ⊆ sequentFreeVars S := by
    exact Finset.filter_subset _ _
  have hPatternList :
      trueVars ∈ (sequentFreeVars S).powerset.toList := by
    apply Finset.mem_toList.mpr
    exact Finset.mem_powerset.mpr hVarsSubset
  have hFiltered :
      trueVars ∈
        ((sequentFreeVars S).powerset.toList.filter fun patternVars =>
          valuationClass S (patternValuation patternVars) ∈
            rightResidualValuations S (.ex A)) := by
    apply List.mem_filter.mpr
    exact ⟨hPatternList, by simp [hPatternResidual]⟩
  have hPatternMatch :
      ∀ p ∈ (sequentFreeVars S).toList,
        v p = if p ∈ trueVars then true else false := by
    intro p hp
    have hpFree : p ∈ sequentFreeVars S := Finset.mem_toList.mp hp
    simpa [patternValuation] using hEquiv p hpFree
  have hPatternTrue := valuationPatternFormula_eval_true v
    (sequentFreeVars S).toList trueVars hPatternMatch
  have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
    Finset.Subset.trans (freeVars_openBinder_top_subset A)
      (freeVars_subset_sequentFreeVars S (A := Formula.ex A) (Or.inr hMain))
  have hPatternTop :
      evalWith (patternValuation trueVars) (fun _ => false)
        (Formula.openBinder A .top) = true := by
    have hEval := evalWith_congr_freeVars v (patternValuation trueVars)
      (fun _ => false) (Formula.openBinder A .top)
      (fun p hp => hEquiv p (hSupport hp))
    rw [← hEval]
    exact hTop
  unfold existentialWitnessFormula
  dsimp only
  apply (bigDisjunction_true_iff v _).2
  refine ⟨valuationPatternFormula (sequentFreeVars S).toList trueVars, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨trueVars, hFiltered, ?_⟩
    simp [hPatternTop]
  · simpa [hPatternTop] using hPatternTrue

-- 右存在量化子の規則で、真な親からGαで開いた子の真理性を導く。
theorem lemma7_line6 {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.ex A ::ₘ Δ⟩) :
    IsS₀
      ⟨Γ, Formula.openBinder A
        (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) ::ₘ Δ⟩ := by
  intro v hΓ
  by_cases hDelta : ∃ C, C ∈ Δ ∧ evalWith v (fun _ => false) C = true
  · obtain ⟨C, hC, hCTrue⟩ := hDelta
    exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩
  · have hDeltaFalse : succedentFalse v Δ := by
      intro C hC
      have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
        intro hTrue
        exact hDelta ⟨C, hC, hTrue⟩
      cases hValue : evalWith v (fun _ => false) C <;> simp_all
    obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
    rcases Multiset.mem_cons.mp hC with hEq | hC
    · subst C
      have hEx : meaningTotal v (.ex A) = true := by
        simpa [meaningTotal] using hCTrue
      rw [meaningTotal_ex] at hEx
      simp only [Bool.or_eq_true] at hEx
      by_cases hTop : meaningTotal v (Formula.openBinder A .top) = true
      · have hWitness :
            meaningTotal v
              (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) = true := by
          exact existentialWitness_true_of_residual
            ⟨Γ, Formula.ex A ::ₘ Δ⟩ A (by simp)
            v hΓ (by
              simpa [removeOneFormula] using hDeltaFalse)
            (by simpa [meaningTotal] using hTop)
        have hOpen :
            meaningTotal v
              (Formula.openBinder A
                (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A)) = true := by
          have hCong := meaningTotal_openBinder_congr v A
            (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) .top
            (by simpa [meaningTotal, evalWith] using hWitness)
          rw [hCong]
          exact hTop
        exact ⟨_, Multiset.mem_cons.mpr (Or.inl rfl), by simpa [meaningTotal] using hOpen⟩
      · have hBot : meaningTotal v (Formula.openBinder A .bot) = true := by
          rcases hEx with hTopTrue | hBotTrue
          · exact False.elim (hTop hTopTrue)
          · exact hBotTrue
        have hWitnessFalse :
            meaningTotal v
              (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) = false := by
          cases hWitness :
              meaningTotal v
                (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) with
          | false => rfl
          | true =>
              have hTopTrue := existentialWitness_true_implies_top_true
                ⟨Γ, Formula.ex A ::ₘ Δ⟩ A (by simp) v (by simpa [meaningTotal] using hWitness)
              exact False.elim (hTop hTopTrue)
        have hOpen :
            meaningTotal v
              (Formula.openBinder A
                (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A)) = true := by
          have hCong := meaningTotal_openBinder_congr v A
            (existentialWitnessFormula ⟨Γ, Formula.ex A ::ₘ Δ⟩ A) .bot
            (by simpa [meaningTotal, evalWith] using hWitnessFalse)
          rw [hCong]
          exact hBot
        exact ⟨_, Multiset.mem_cons.mpr (Or.inl rfl), by simpa [meaningTotal] using hOpen⟩
    · exact False.elim (hDelta ⟨C, hC, hCTrue⟩)

-- 木の各ノードで、そのノードを根とする部分木のすべてのシークエントがS₀であること。
def S0TreeNode.AllNodesS₀ {S : Sequent} : S0TreeNode S → Prop
  | .leaf _ => IsS₀ S
  | .line1 child => IsS₀ S ∧ child.AllNodesS₀
  | .line2 _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line3 _ _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line4 _ _ _ childA childB =>
      IsS₀ S ∧ childA.AllNodesS₀ ∧ childB.AllNodesS₀
  | .line5 _ _ _ _ _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line6 _ _ _ _ _ child => IsS₀ S ∧ child.AllNodesS₀

-- 論文のLemma 7。根の真理性から、各規則を逆向きにたどって全ノードへ伝える。
theorem lemma7_allNodesS₀ {S : Sequent} (nodes : S0TreeNode S)
    (hRoot : IsS₀ S) : nodes.AllNodesS₀ := by
  induction nodes with
  | leaf _ => exact hRoot
  | line1 child ih =>
      exact ⟨hRoot, ih (lemma7_line1 hRoot)⟩
  | line2 _ child ih =>
      exact ⟨hRoot, ih (lemma7_line2 hRoot)⟩
  | line3 _ _ child ih =>
      exact ⟨hRoot, ih (lemma7_line3 hRoot)⟩
  | line4 _ _ _ childA childB ihA ihB =>
      exact ⟨hRoot, ihA (lemma7_line4_left hRoot),
        ihB (lemma7_line4_right hRoot)⟩
  | line5 _ _ _ _ _ child ih =>
      exact ⟨hRoot, ih (lemma7_line5 hRoot)⟩
  | line6 _ _ _ _ _ child ih =>
      exact ⟨hRoot, ih (lemma7_line6 hRoot)⟩

theorem lemma7 (tree : S0Tree S) : tree.nodes.AllNodesS₀ :=
  lemma7_allNodesS₀ tree.nodes tree.rootIsTrue

end PaperSemantics.Section2.LK

namespace PaperLK.Section2.Formula

-- Lemma 6の停止性に使う、式に含まれる存在量化子の総数。
-- 連言の左右・否定の内側も再帰的に数える。
def existentialCount : Formula → Nat
  | .atom _ | .bound _ | .top | .bot => 0
  | .conj A B => existentialCount A + existentialCount B
  | .neg A => existentialCount A
  | .ex A => existentialCount A + 1

-- 存在量化子を含む論理記号の総数。∧・¬・∃をそれぞれ1個として数える。
-- 第一尺度が同じ場合に、規則適用で主式が単純化したことを測る。
def logicalSymbolCount : Formula → Nat
  | .atom _ | .bound _ | .top | .bot => 0
  | .conj A B => logicalSymbolCount A + logicalSymbolCount B + 1
  | .neg A => logicalSymbolCount A + 1
  | .ex A => logicalSymbolCount A + 1

-- 束縛indexの付け替えは論理記号を変えない。
theorem existentialCount_shiftBound (amount cutoff : Nat) (A : Formula) :
    existentialCount (shiftBound amount cutoff A) = existentialCount A := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n => simp [shiftBound, existentialCount]; split_ifs <;> rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [shiftBound, existentialCount, ihA, ihB]
  | neg A ih => simp [shiftBound, existentialCount, ih]
  | ex A ih => simp [shiftBound, existentialCount, ih]

theorem logicalSymbolCount_shiftBound (amount cutoff : Nat) (A : Formula) :
    logicalSymbolCount (shiftBound amount cutoff A) = logicalSymbolCount A := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n => simp [shiftBound, logicalSymbolCount]; split_ifs <;> rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [shiftBound, logicalSymbolCount, ihA, ihB]
  | neg A ih => simp [shiftBound, logicalSymbolCount, ih]
  | ex A ih => simp [shiftBound, logicalSymbolCount, ih]

-- 量化子を開く置換式に∃がなければ、置換で∃の個数は増えない。
-- line 5の命題変数とline 6の量化子自由な証人式に適用する。
theorem existentialCount_openAux_of_zero (depth : Nat) (replacement A : Formula)
    (hReplacement : existentialCount replacement = 0) :
    existentialCount (openAux depth replacement A) = existentialCount A := by
  induction A generalizing depth with
  | atom n => rfl
  | bound n =>
      simp only [openAux]
      split_ifs <;> simp [existentialCount_shiftBound, hReplacement, existentialCount]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [openAux, existentialCount, ihA, ihB]
  | neg A ih => simp [openAux, existentialCount, ih]
  | ex A ih => simp [openAux, existentialCount, ih]

-- line 5で命題変数を代入しても、量化子本体にある論理記号の個数は保たれる。
theorem logicalSymbolCount_openAux_atom (depth n : Nat) (A : Formula) :
    logicalSymbolCount (openAux depth (.atom n) A) = logicalSymbolCount A := by
  induction A generalizing depth with
  | atom k => rfl
  | bound k =>
      simp only [openAux]
      split_ifs <;> simp [logicalSymbolCount_shiftBound, logicalSymbolCount]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [openAux, logicalSymbolCount, ihA, ihB, Nat.add_assoc]
  | neg A ih => simp [openAux, logicalSymbolCount, ih]
  | ex A ih => simp [openAux, logicalSymbolCount, ih]

end PaperLK.Section2.Formula

namespace PaperSemantics.Section2.LK

open PaperLK.Section2

theorem quantifierFree_existentialCount_zero {A : Formula}
    (h : IsQuantifierFree A) : Formula.existentialCount A = 0 := by
  induction A with
  | atom n => rfl
  | bound n => cases h
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.existentialCount, ihA h.1, ihB h.2]
  | neg A ih => exact ih h
  | ex A => cases h

theorem existentialCount_openBinder_of_quantifierFree (A B : Formula)
    (hB : IsQuantifierFree B) :
    Formula.existentialCount (Formula.openBinder A B) =
      Formula.existentialCount A := by
  simpa [PaperLK.Section2.Formula.openBinder] using
    PaperLK.Section2.Formula.existentialCount_openAux_of_zero 0 B A
      (quantifierFree_existentialCount_zero hB)

theorem logicalSymbolCount_openBinder_atom (A : Formula) (q : Nat) :
    Formula.logicalSymbolCount (Formula.openBinder A (.atom q)) =
      Formula.logicalSymbolCount A := by
  simpa [PaperLK.Section2.Formula.openBinder] using
    PaperLK.Section2.Formula.logicalSymbolCount_openAux_atom 0 q A

-- シークエント内の全式が、束縛変数の参照範囲を越えていないこと。
-- 束縛変数indexを使う式の構成を紙面の整式に対応させるため、木の構成に仮定する。
def WellScopedSequent (S : Sequent) : Prop :=
  WellScopedContext S.antecedent ∧ WellScopedContext S.succedent

theorem wellScopedContext_cons {A : Formula} {Γ : Multiset Formula}
    (hA : WellScoped 0 A) (hΓ : WellScopedContext Γ) :
    WellScopedContext (A ::ₘ Γ) := by
  intro B hB
  rcases Multiset.mem_cons.mp hB with hEq | hB
  · subst B
    exact hA
  · exact hΓ B hB

-- 6規則のどれも適用できず、かつwell-scopedなら、全式が素式である。
theorem prime_of_no_matches (S : Sequent) (hScoped : WellScopedSequent S)
    (h1 : ¬ matchesLine1 S) (h2 : ¬ matchesLine2 S)
    (h3 : ¬ matchesLine3 S) (h4 : ¬ matchesLine4 S)
    (h5 : ¬ matchesLine5 S) (h6 : ¬ matchesLine6 S) :
    IsPrimeSequent S := by
  constructor
  · intro A hA
    cases A with
    | atom n => trivial
    | bound n =>
        have hBound : WellScoped 0 (.bound n) := hScoped.1 _ hA
        cases hBound with
        | bound hn => omega
    | top => trivial
    | bot => trivial
    | neg A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h1 ⟨A, Γ, hΓ⟩)
    | conj A B =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h3 ⟨A, B, Γ, hΓ⟩)
    | ex A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h5 ⟨A, Γ, hΓ⟩)
  · intro A hA
    cases A with
    | atom n => trivial
    | bound n =>
        have hBound : WellScoped 0 (.bound n) := hScoped.2 _ hA
        cases hBound with
        | bound hn => omega
    | top => trivial
    | bot => trivial
    | neg A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Δ, hΔ⟩
        exact False.elim (h2 ⟨A, Δ, hΔ⟩)
    | conj A B =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Δ, hΔ⟩
        exact False.elim (h4 ⟨A, B, Δ, hΔ⟩)
    | ex A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Δ, hΔ⟩
        exact False.elim (h6 ⟨A, Δ, hΔ⟩)

-- 束縛indexをずらす操作がwell-scoped性を保つことを確認する。
theorem shiftBound_wellScoped (amount cutoff depth : Nat) {A : Formula}
    (hA : WellScoped depth A) :
    WellScoped (depth + amount) (PaperLK.Section2.Formula.shiftBound amount cutoff A) := by
  induction hA generalizing amount cutoff with
  | atom => exact .atom
  | @bound depth n h =>
      by_cases hcut : cutoff ≤ n
      · simp [PaperLK.Section2.Formula.shiftBound, hcut]
        exact .bound (by omega)
      · simp [PaperLK.Section2.Formula.shiftBound, hcut]
        exact .bound (by omega)
  | top => exact .top
  | bot => exact .bot
  | conj hA hB ihA ihB =>
      exact .conj (ihA amount cutoff) (ihB amount cutoff)
  | neg hA ih => exact .neg (ih amount cutoff)
  | ex hA ih =>
      exact .ex (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih amount (cutoff + 1))

-- well-scopedな式にwell-scopedな置換式を入れても、結果はwell-scopedである。
theorem openAux_wellScoped (depth : Nat) {A R : Formula}
    (hR : WellScoped 0 R) (hA : WellScoped (depth + 1) A) :
    WellScoped depth (PaperLK.Section2.Formula.openAux depth R A) := by
  induction A generalizing depth R with
  | atom n => exact .atom
  | bound n =>
      cases hA with
      | bound hn =>
          by_cases hEq : n = depth
          · subst n
            simpa [PaperLK.Section2.Formula.openAux] using
              (shiftBound_wellScoped depth 0 0 hR)
          · have hn' : n < depth := by omega
            have hnot : ¬ depth < n := by omega
            simpa [PaperLK.Section2.Formula.openAux, hEq, hnot] using
              (WellScoped.bound hn')
  | top => exact .top
  | bot => exact .bot
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          exact .conj (ihA depth hR hA) (ihB depth hR hB)
  | neg A ih =>
      cases hA with
      | neg hA => exact .neg (ih depth hR hA)
  | ex A ih =>
      cases hA with
      | ex hA =>
          exact .ex (ih (depth + 1) hR (by simpa [Nat.add_assoc] using hA))

-- 量化子本体Aを、深さ0でwell-scopedな式Rで開く場合の特化形。
theorem openBinder_wellScoped {A R : Formula}
    (hA : WellScoped 1 A) (hR : WellScoped 0 R) :
    WellScoped 0 (PaperLK.Section2.Formula.openBinder A R) := by
  simpa [PaperLK.Section2.Formula.openBinder] using
    (openAux_wellScoped 0 hR hA)

namespace Sequent

-- シークエント全体に現れる存在量化子の数。左右両方の文脈を数える。
def existentialCount (S : Sequent) : Nat :=
  (S.antecedent.map Formula.existentialCount).sum +
    (S.succedent.map Formula.existentialCount).sum

-- シークエント全体の論理記号数。存在量化子数が等しい場合の第二尺度。
def logicalSymbolCount (S : Sequent) : Nat :=
  (S.antecedent.map Formula.logicalSymbolCount).sum +
    (S.succedent.map Formula.logicalSymbolCount).sum

@[simp] theorem existentialCount_left_cons (A : Formula) (Γ Δ : Multiset Formula) :
    existentialCount ⟨A ::ₘ Γ, Δ⟩ =
      Formula.existentialCount A + existentialCount ⟨Γ, Δ⟩ := by
  simp [existentialCount, Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]

@[simp] theorem existentialCount_right_cons (A : Formula) (Γ Δ : Multiset Formula) :
    existentialCount ⟨Γ, A ::ₘ Δ⟩ =
      Formula.existentialCount A + existentialCount ⟨Γ, Δ⟩ := by
  simp [existentialCount, Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]

@[simp] theorem logicalSymbolCount_left_cons (A : Formula) (Γ Δ : Multiset Formula) :
    logicalSymbolCount ⟨A ::ₘ Γ, Δ⟩ =
      Formula.logicalSymbolCount A + logicalSymbolCount ⟨Γ, Δ⟩ := by
  simp [logicalSymbolCount, Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]

@[simp] theorem logicalSymbolCount_right_cons (A : Formula) (Γ Δ : Multiset Formula) :
    logicalSymbolCount ⟨Γ, A ::ₘ Δ⟩ =
      Formula.logicalSymbolCount A + logicalSymbolCount ⟨Γ, Δ⟩ := by
  simp [logicalSymbolCount, Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]

end Sequent

noncomputable def freshSequentVariable (S : Sequent) : Nat :=
  (sequentFreeVars S).sup id + 1

theorem freshSequentVariable_not_mem (S : Sequent) :
    freshSequentVariable S ∉ sequentFreeVars S := by
  intro h
  have hle : id (freshSequentVariable S) ≤ (sequentFreeVars S).sup id :=
    Finset.le_sup h
  dsimp [freshSequentVariable] at hle
  omega

-- Definition 5の規則を優先順位どおりに適用して、ノード以下の木を再帰的に作る。
-- hScopedは各子シークエントでもwell-scoped性を保つために使う。
noncomputable def constructS0TreeNode : (S : Sequent) →
    WellScopedSequent S → S0TreeNode S
| ⟨Γ, Δ⟩, hScoped => by
  classical
  by_cases h1 : matchesLine1 ⟨Γ, Δ⟩
  · let A : Formula := Classical.choose h1
    have hRest : ∃ Γ', Γ = Formula.neg A ::ₘ Γ' := Classical.choose_spec h1
    let Γ' := Classical.choose hRest
    have hΓ : Γ = Formula.neg A ::ₘ Γ' := Classical.choose_spec hRest
    have hMain : WellScoped 0 (.neg A) := hScoped.1 _ (by rw [hΓ]; simp)
    have hA : WellScoped 0 A := by
      cases hMain with
      | neg hA => exact hA
    have hΓ' : WellScopedContext Γ' := by
      intro C hC
      apply hScoped.1 C
      rw [hΓ]
      exact Multiset.mem_cons.mpr (Or.inr hC)
    have hChild : WellScopedSequent ⟨Γ', A ::ₘ Δ⟩ :=
      ⟨hΓ', wellScopedContext_cons hA hScoped.2⟩
    -- line 1が最優先。左辺の¬Aを取り除き、Aを右辺に加える。
    rw [hΓ]
    exact .line1 (constructS0TreeNode ⟨Γ', A ::ₘ Δ⟩ hChild)
  · by_cases h2 : matchesLine2 ⟨Γ, Δ⟩
    · let A : Formula := Classical.choose h2
      have hRest : ∃ Δ', Δ = Formula.neg A ::ₘ Δ' := Classical.choose_spec h2
      let Δ' := Classical.choose hRest
      have hΔ : Δ = Formula.neg A ::ₘ Δ' := Classical.choose_spec hRest
      have hMain : WellScoped 0 (.neg A) := hScoped.2 _ (by rw [hΔ]; simp)
      have hA : WellScoped 0 A := by
        cases hMain with
        | neg hA => exact hA
      have hΔ' : WellScopedContext Δ' := by
        intro C hC
        apply hScoped.2 C
        rw [hΔ]
        exact Multiset.mem_cons.mpr (Or.inr hC)
      have hChild : WellScopedSequent ⟨A ::ₘ Γ, Δ'⟩ :=
        ⟨wellScopedContext_cons hA hScoped.1, hΔ'⟩
      -- line 1が使えない場合だけ、右辺の¬Aを左辺のAに置き換える。
      have hn1 : ¬ matchesLine1 ⟨Γ, .neg A ::ₘ Δ'⟩ := by
        simpa [hΔ] using h1
      rw [hΔ]
      exact .line2 hn1 (constructS0TreeNode ⟨A ::ₘ Γ, Δ'⟩ hChild)
    · by_cases h3 : matchesLine3 ⟨Γ, Δ⟩
      · let A : Formula := Classical.choose h3
        have hRestB : ∃ B, ∃ Γ', Γ = Formula.conj A B ::ₘ Γ' :=
          Classical.choose_spec h3
        let B : Formula := Classical.choose hRestB
        have hRest : ∃ Γ', Γ = Formula.conj A B ::ₘ Γ' :=
          Classical.choose_spec hRestB
        let Γ' := Classical.choose hRest
        have hΓ : Γ = Formula.conj A B ::ₘ Γ' := Classical.choose_spec hRest
        have hMain : WellScoped 0 (.conj A B) := hScoped.1 _ (by rw [hΓ]; simp)
        have hA : WellScoped 0 A := by
          cases hMain with
          | conj hA _ => exact hA
        have hB : WellScoped 0 B := by
          cases hMain with
          | conj _ hB => exact hB
        have hΓ' : WellScopedContext Γ' := by
          intro C hC
          apply hScoped.1 C
          rw [hΓ]
          exact Multiset.mem_cons.mpr (Or.inr hC)
        have hChild : WellScopedSequent ⟨A ::ₘ B ::ₘ Γ', Δ⟩ :=
          ⟨wellScopedContext_cons hA (wellScopedContext_cons hB hΓ'), hScoped.2⟩
        -- 先行する規則を排除してから、左辺のA∧Bを二式A,Bに展開する。
        have hn1 : ¬ matchesLine1 ⟨.conj A B ::ₘ Γ', Δ⟩ := by
          simpa [hΓ] using h1
        have hn2 : ¬ matchesLine2 ⟨.conj A B ::ₘ Γ', Δ⟩ := by
          simpa [hΓ] using h2
        rw [hΓ]
        exact .line3 hn1 hn2 (constructS0TreeNode ⟨A ::ₘ B ::ₘ Γ', Δ⟩ hChild)
      · by_cases h4 : matchesLine4 ⟨Γ, Δ⟩
        · let A : Formula := Classical.choose h4
          have hRestB : ∃ B, ∃ Δ', Δ = Formula.conj A B ::ₘ Δ' :=
            Classical.choose_spec h4
          let B : Formula := Classical.choose hRestB
          have hRest : ∃ Δ', Δ = Formula.conj A B ::ₘ Δ' :=
            Classical.choose_spec hRestB
          let Δ' := Classical.choose hRest
          have hΔ : Δ = Formula.conj A B ::ₘ Δ' := Classical.choose_spec hRest
          have hMain : WellScoped 0 (.conj A B) := hScoped.2 _ (by rw [hΔ]; simp)
          have hA : WellScoped 0 A := by
            cases hMain with
            | conj hA _ => exact hA
          have hB : WellScoped 0 B := by
            cases hMain with
            | conj _ hB => exact hB
          have hΔ' : WellScopedContext Δ' := by
            intro C hC
            apply hScoped.2 C
            rw [hΔ]
            exact Multiset.mem_cons.mpr (Or.inr hC)
          have hChildA : WellScopedSequent ⟨Γ, A ::ₘ Δ'⟩ :=
            ⟨hScoped.1, wellScopedContext_cons hA hΔ'⟩
          have hChildB : WellScopedSequent ⟨Γ, B ::ₘ Δ'⟩ :=
            ⟨hScoped.1, wellScopedContext_cons hB hΔ'⟩
          -- 右辺のA∧Bは、Aを加える枝とBを加える枝の両方を構成する。
          have hn1 : ¬ matchesLine1 ⟨Γ, .conj A B ::ₘ Δ'⟩ := by
            simpa [hΔ] using h1
          have hn2 : ¬ matchesLine2 ⟨Γ, .conj A B ::ₘ Δ'⟩ := by
            simpa [hΔ] using h2
          have hn3 : ¬ matchesLine3 ⟨Γ, .conj A B ::ₘ Δ'⟩ := by
            simpa [hΔ] using h3
          rw [hΔ]
          exact .line4 hn1 hn2 hn3
            (constructS0TreeNode ⟨Γ, A ::ₘ Δ'⟩ hChildA)
            (constructS0TreeNode ⟨Γ, B ::ₘ Δ'⟩ hChildB)
        · by_cases h5 : matchesLine5 ⟨Γ, Δ⟩
          · let A : Formula := Classical.choose h5
            have hRest : ∃ Γ', Γ = Formula.ex A ::ₘ Γ' := Classical.choose_spec h5
            let Γ' := Classical.choose hRest
            have hΓ : Γ = Formula.ex A ::ₘ Γ' := Classical.choose_spec hRest
            have hMain : WellScoped 0 (.ex A) := hScoped.1 _ (by rw [hΓ]; simp)
            have hBody : WellScoped 1 A := by
              cases hMain with
              | ex hA => exact hA
            let q := freshSequentVariable ⟨.ex A ::ₘ Γ', Δ⟩
            have hq : q ∉ sequentFreeVars ⟨.ex A ::ₘ Γ', Δ⟩ :=
              freshSequentVariable_not_mem _
            have hOpen : WellScoped 0 (Formula.openBinder A (.atom q)) :=
              openBinder_wellScoped hBody .atom
            have hΓ' : WellScopedContext Γ' := by
              intro C hC
              apply hScoped.1 C
              rw [hΓ]
              exact Multiset.mem_cons.mpr (Or.inr hC)
            have hChild : WellScopedSequent
                ⟨Formula.openBinder A (.atom q) ::ₘ Γ', Δ⟩ :=
              ⟨wellScopedContext_cons hOpen hΓ', hScoped.2⟩
            -- fresh変数qで束縛を開く。qが元のシークエントにないことを保持する。
            have hn1 : ¬ matchesLine1 ⟨.ex A ::ₘ Γ', Δ⟩ := by
              simpa [hΓ] using h1
            have hn2 : ¬ matchesLine2 ⟨.ex A ::ₘ Γ', Δ⟩ := by
              simpa [hΓ] using h2
            have hn3 : ¬ matchesLine3 ⟨.ex A ::ₘ Γ', Δ⟩ := by
              simpa [hΓ] using h3
            have hn4 : ¬ matchesLine4 ⟨.ex A ::ₘ Γ', Δ⟩ := by
              simpa [hΓ] using h4
            rw [hΓ]
            exact .line5 hn1 hn2 hn3 hn4 hq
              (constructS0TreeNode
                ⟨Formula.openBinder A (.atom q) ::ₘ Γ', Δ⟩ hChild)
          · by_cases h6 : matchesLine6 ⟨Γ, Δ⟩
            · let A : Formula := Classical.choose h6
              have hRest : ∃ Δ', Δ = Formula.ex A ::ₘ Δ' := Classical.choose_spec h6
              let Δ' := Classical.choose hRest
              have hΔ : Δ = Formula.ex A ::ₘ Δ' := Classical.choose_spec hRest
              have hMain : WellScoped 0 (.ex A) := hScoped.2 _ (by rw [hΔ]; simp)
              have hBody : WellScoped 1 A := by
                cases hMain with
                | ex hA => exact hA
              let witness := existentialWitnessFormula ⟨Γ, .ex A ::ₘ Δ'⟩ A
              have hWitnessQF : IsQuantifierFree witness :=
                existentialWitness_quantifierFree _ _
              have hOpen : WellScoped 0 (Formula.openBinder A witness) :=
                openBinder_wellScoped hBody (quantifierFree_wellScoped hWitnessQF)
              have hΔ' : WellScopedContext Δ' := by
                intro C hC
                apply hScoped.2 C
                rw [hΔ]
                exact Multiset.mem_cons.mpr (Or.inr hC)
              have hChild : WellScopedSequent
                  ⟨Γ, Formula.openBinder A witness ::ₘ Δ'⟩ :=
                ⟨hScoped.1, wellScopedContext_cons hOpen hΔ'⟩
              -- line 6では有限パターンから作ったGαを束縛位置に代入する。
              have hn1 : ¬ matchesLine1 ⟨Γ, .ex A ::ₘ Δ'⟩ := by
                simpa [hΔ] using h1
              have hn2 : ¬ matchesLine2 ⟨Γ, .ex A ::ₘ Δ'⟩ := by
                simpa [hΔ] using h2
              have hn3 : ¬ matchesLine3 ⟨Γ, .ex A ::ₘ Δ'⟩ := by
                simpa [hΔ] using h3
              have hn4 : ¬ matchesLine4 ⟨Γ, .ex A ::ₘ Δ'⟩ := by
                simpa [hΔ] using h4
              have hn5 : ¬ matchesLine5 ⟨Γ, .ex A ::ₘ Δ'⟩ := by
                simpa [hΔ] using h5
              rw [hΔ]
              exact .line6 hn1 hn2 hn3 hn4 hn5
                (constructS0TreeNode
                  ⟨Γ, Formula.openBinder A witness ::ₘ Δ'⟩ hChild)
            · exact .leaf (prime_of_no_matches ⟨Γ, Δ⟩ hScoped h1 h2 h3 h4 h5 h6)
-- 論文の二重帰納法を辞書式順序で表す。
-- 規則1〜4は∃数を保つか減らし、同数なら論理記号数を減らす。
-- 規則5・6は量化子自由な式で束縛を開くため、∃数が必ず減る。
termination_by S _hScoped =>
  (Sequent.existentialCount S, Sequent.logicalSymbolCount S)
decreasing_by
  all_goals
    simp_wf
    try rw [existentialCount_openBinder_of_quantifierFree A (.atom q)
      (by simp [IsQuantifierFree])]
    try rw [existentialCount_openBinder_of_quantifierFree A witness hWitnessQF]
    try rw [logicalSymbolCount_openBinder_atom A q]
    dsimp [A] at *
    try dsimp [B] at *
    try dsimp [Γ'] at *
    try dsimp [Δ'] at *
    try dsimp [witness] at *
    -- 分解で得た等式を親シークエントの尺度だけに適用する。
    -- Classical.chooseで得た主式の型自体を書き換えないよう、convで対象を限定する。
    first
    | conv in (Sequent.existentialCount ⟨Γ, Δ⟩) => rw [hΓ]
    | conv in (Sequent.existentialCount ⟨Γ, Δ⟩) => rw [hΔ]
    first
    | conv in (Sequent.logicalSymbolCount ⟨Γ, Δ⟩) => rw [hΓ]
    | conv in (Sequent.logicalSymbolCount ⟨Γ, Δ⟩) => rw [hΔ]
    simp [Prod.lex_def, Sequent.existentialCount, Sequent.logicalSymbolCount,
      Formula.existentialCount, Formula.logicalSymbolCount,
      Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc]
    -- simpで残った自然数の大小関係を閉じる。
    all_goals omega

-- IsS₀が真理性を、well-scoped性が整式性を保証する。
-- 停止性が示された再帰構成により、有限なS₀-treeが存在する。
theorem lemma6_construct_s0Tree (S : Sequent) (hS0 : IsS₀ S)
    (hScoped : WellScopedSequent S) : Nonempty (S0Tree S) :=
  ⟨⟨hS0, constructS0TreeNode S hScoped⟩⟩

end PaperSemantics.Section2.LK
