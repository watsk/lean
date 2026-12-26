import SecondOrderPropositionalLogic.Section3.S0Tree_section3

namespace PaperLK.Section3.Formula

-- Lemma 15の停止性証明で使う尺度。量化子を別扱いにし、
-- 量化子の数を減らした後で論理記号数が減るかを確認する。
def quantifierCount : Formula → Nat
  | .atom _ | .bound _ | .top | .bot => 0
  | .conj A B => quantifierCount A + quantifierCount B
  | .neg A => quantifierCount A
  | .ex A | .all A => quantifierCount A + 1

-- 量化子も含め、式の論理構成子を1つずつ数える。
def logicalSymbolCount : Formula → Nat
  | .atom _ | .bound _ | .top | .bot => 0
  | .conj A B => logicalSymbolCount A + logicalSymbolCount B + 1
  | .neg A => logicalSymbolCount A + 1
  | .ex A | .all A => logicalSymbolCount A + 1

end PaperLK.Section3.Formula

namespace PaperSemantics.Section3.LK

open PaperLK.Section3

-- witnessとして列挙する式に量化子がないことを表す。
def HasNoQuantifiers : Formula → Prop
  | .atom _ | .bound _ | .top | .bot => True
  | .conj A B => HasNoQuantifiers A ∧ HasNoQuantifiers B
  | .neg A => HasNoQuantifiers A
  | .ex _ | .all _ => False

-- 式を自由変数だけで構成し、束縛変数・量化子を含まないことを表す。
-- witnessをde Bruijn形式へ戻すとき、束縛変数が混入しないことの確認に使う。
def HasNoBoundOrQuantifiers : Formula → Prop
  | .atom _ | .top | .bot => True
  | .conj A B => HasNoBoundOrQuantifiers A ∧ HasNoBoundOrQuantifiers B
  | .neg A => HasNoBoundOrQuantifiers A
  | .bound _ | .ex _ | .all _ => False

theorem wellScoped_of_noBoundOrQuantifiers {A : Formula}
    (h : HasNoBoundOrQuantifiers A) (depth : Nat) : WellScoped depth A := by
  induction A generalizing depth with
  | atom n => exact .atom
  | bound n => cases h
  | top => exact .top
  | bot => exact .bot
  | conj A B ihA ihB => exact .conj (ihA h.1 depth) (ihB h.2 depth)
  | neg A ih => exact .neg (ih h depth)
  | ex A => cases h
  | all A => cases h

-- bigConjunction・bigDisjunctionでリストの各式を結合しても、
-- bound indexや量化子が新たに現れないことを示す。
-- 付値パターンの式や有限選言を作っても、量化子・束縛変数なしという性質が保たれる。
theorem bigConjunction_noBoundOrQuantifiers (formulas : List Formula)
    (h : ∀ A ∈ formulas, HasNoBoundOrQuantifiers A) :
    HasNoBoundOrQuantifiers (bigConjunction formulas) := by
  induction formulas with
  | nil => trivial
  | cons A formulas ih =>
      cases formulas with
      | nil => exact h A (by simp)
      | cons B rest =>
          change HasNoBoundOrQuantifiers A ∧
            HasNoBoundOrQuantifiers (bigConjunction (B :: rest))
          constructor
          · exact h A (by simp)
          · apply ih
            intro C hC
            exact h C (by simp [hC])

-- 連言と有限選言の両方で、各入力式の性質が結果へ引き継がれる。
theorem bigDisjunction_noBoundOrQuantifiers (formulas : List Formula)
    (h : ∀ A ∈ formulas, HasNoBoundOrQuantifiers A) :
    HasNoBoundOrQuantifiers (bigDisjunction formulas) := by
  induction formulas with
  | nil => trivial
  | cons A formulas ih =>
      cases formulas with
      | nil => simpa [bigDisjunction, HasNoBoundOrQuantifiers] using h A (by simp)
      | cons B rest =>
          simp only [bigDisjunction, HasNoBoundOrQuantifiers]
          constructor
          · exact h A (by simp)
          · apply bigConjunction_noBoundOrQuantifiers
            intro C hC
            obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
            simpa [HasNoBoundOrQuantifiers] using h D (by simp [hD])

-- 付値パターン式は原子式とその否定だけからできている。
theorem valuationPatternFormula_noBoundOrQuantifiers (variableNames : List Nat)
    (trueVars : Finset Nat) :
    HasNoBoundOrQuantifiers (valuationPatternFormula variableNames trueVars) := by
  apply bigConjunction_noBoundOrQuantifiers
  intro A hA
  obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hA
  subst A
  split <;> simp [HasNoBoundOrQuantifiers]

-- 存在Witnessはパターン式、または⊥の有限選言なので、束縛indexを含まない。
theorem existentialWitnessFormula_noBoundOrQuantifiers (S : Sequent) (A : Formula) :
    HasNoBoundOrQuantifiers (existentialWitnessFormula S A) := by
  classical
  unfold existentialWitnessFormula
  apply bigDisjunction_noBoundOrQuantifiers
  intro B hB
  obtain ⟨vars, _, hEq⟩ := List.mem_map.mp hB
  rw [← hEq]
  dsimp
  split
  · exact valuationPatternFormula_noBoundOrQuantifiers _ _
  · trivial

-- 全称Witnessについても、同じ有限選言構成からbound indexがないと分かる。
theorem universalWitnessFormula_noBoundOrQuantifiers (S : Sequent) (A : Formula) :
    HasNoBoundOrQuantifiers (universalWitnessFormula S A) := by
  classical
  unfold universalWitnessFormula
  apply bigDisjunction_noBoundOrQuantifiers
  intro B hB
  obtain ⟨vars, _, hEq⟩ := List.mem_map.mp hB
  rw [← hEq]
  dsimp
  split
  · trivial
  · exact valuationPatternFormula_noBoundOrQuantifiers _ _

-- シークエントの左右それぞれに現れる式が、深さ0でwell-scopedであること。
def WellScopedSequent (S : Sequent) : Prop :=
  WellScopedContext S.antecedent ∧ WellScopedContext S.succedent

-- 上と同じ構成について、量化子がないことだけを保つ補題群。
theorem bigConjunction_noQuantifiers (formulas : List Formula)
    (h : ∀ A ∈ formulas, HasNoQuantifiers A) :
    HasNoQuantifiers (bigConjunction formulas) := by
  induction formulas with
  | nil => trivial
  | cons A formulas ih =>
      cases formulas with
      | nil => exact h A (by simp)
      | cons B rest =>
          change HasNoQuantifiers A ∧ HasNoQuantifiers (bigConjunction (B :: rest))
          constructor
          · exact h A (by simp)
          · apply ih
            intro C hC
            exact h C (by simp [hC])

theorem bigDisjunction_noQuantifiers (formulas : List Formula)
    (h : ∀ A ∈ formulas, HasNoQuantifiers A) :
    HasNoQuantifiers (bigDisjunction formulas) := by
  induction formulas with
  | nil => trivial
  | cons A formulas ih =>
      cases formulas with
      | nil => simpa [bigDisjunction, HasNoQuantifiers] using h A (by simp)
      | cons B rest =>
          simp only [bigDisjunction, HasNoQuantifiers]
          constructor
          · exact h A (by simp)
          · apply bigConjunction_noQuantifiers
            intro C hC
            obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
            simpa [HasNoQuantifiers] using h D (by simp [hD])

theorem valuationPatternFormula_noQuantifiers (variableNames : List Nat)
    (trueVars : Finset Nat) :
    HasNoQuantifiers (valuationPatternFormula variableNames trueVars) := by
  apply bigConjunction_noQuantifiers
  intro A hA
  obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hA
  subst A
  split <;> simp [HasNoQuantifiers]

theorem existentialWitnessFormula_noQuantifiers (S : Sequent) (A : Formula) :
    HasNoQuantifiers (existentialWitnessFormula S A) := by
  classical
  unfold existentialWitnessFormula
  apply bigDisjunction_noQuantifiers
  intro B hB
  obtain ⟨vars, _, hEq⟩ := List.mem_map.mp hB
  rw [← hEq]
  dsimp
  split
  · exact valuationPatternFormula_noQuantifiers _ _
  · trivial

theorem universalWitnessFormula_noQuantifiers (S : Sequent) (A : Formula) :
    HasNoQuantifiers (universalWitnessFormula S A) := by
  classical
  unfold universalWitnessFormula
  apply bigDisjunction_noQuantifiers
  intro B hB
  obtain ⟨vars, _, hEq⟩ := List.mem_map.mp hB
  rw [← hEq]
  dsimp
  split
  · trivial
  · exact valuationPatternFormula_noQuantifiers _ _

-- 量化子を含まない式の原子をde Bruijn indexに置き換えても、量化子は新たに生じない。
-- 名前付きの原子変数を束縛変数へ置き換えても、量化子の有無は変わらない。
private theorem replaceFreeAtomWithBound_noQuantifiers (q index depth : Nat)
    (A : Formula) (hA : HasNoQuantifiers A) :
    HasNoQuantifiers (Formula.replaceFreeAtomWithBound q index depth A) := by
  induction A generalizing depth with
  | atom n =>
      by_cases hEq : n = q <;>
        simp [Formula.replaceFreeAtomWithBound, HasNoQuantifiers, hEq]
  | bound n => trivial
  | top => trivial
  | bot => trivial
  | conj A B ihA ihB =>
      cases hA with
      | intro hA hB =>
          exact ⟨ihA depth hA, ihB depth hB⟩
  | neg A ih =>
      exact ih depth hA
  | ex A => cases hA
  | all A => cases hA

private theorem renameFreshVarsToBound_noQuantifiers (names : List Nat) (index : Nat)
    (A : Formula) (hA : HasNoQuantifiers A) :
    HasNoQuantifiers (Formula.renameFreshVarsToBound names index A) := by
  induction names generalizing index A with
  | nil => exact hA
  | cons q names ih =>
      exact ih (index - 1) (Formula.replaceFreeAtomWithBound q index 0 A)
        (replaceFreeAtomWithBound_noQuantifiers q index 0 A hA)

-- 上の置換で作られるbound indexが、指定した束縛環境の範囲内にあることを示す。
private theorem replaceFreeAtomWithBound_wellScoped (q index depth ambient : Nat)
    (A : Formula) (hA : WellScoped (depth + ambient) A)
    (hIndex : index < ambient) :
    WellScoped (depth + ambient) (Formula.replaceFreeAtomWithBound q index depth A) := by
  induction A generalizing ambient depth with
  | atom n =>
      by_cases hEq : n = q
      · simp [Formula.replaceFreeAtomWithBound, hEq]
        exact .bound (by omega)
      · simpa [Formula.replaceFreeAtomWithBound, hEq] using
          (WellScoped.atom (depth := depth + ambient))
  | bound n =>
      cases hA with
      | bound hn =>
          simpa [Formula.replaceFreeAtomWithBound] using (WellScoped.bound hn)
  | top => exact .top
  | bot => exact .bot
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          exact .conj
            (by
              simpa [Nat.add_comm] using
                ihA (ambient := ambient) (depth := depth)
                  (by simpa [Nat.add_comm] using hA) hIndex)
            (by
              simpa [Nat.add_comm] using
                ihB (ambient := ambient) (depth := depth)
                  (by simpa [Nat.add_comm] using hB) hIndex)
  | neg A ih =>
      cases hA with
      | neg hA =>
          exact .neg (by
            simpa [Nat.add_comm] using
              ih (ambient := ambient) (depth := depth)
                (by simpa [Nat.add_comm] using hA) hIndex)
  | ex A ih =>
      cases hA with
      | ex hA =>
          exact .ex (by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              ih (ambient := ambient) (depth := depth + 1)
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
                hIndex)
  | all A ih =>
      cases hA with
      | all hA =>
          exact .all (by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              ih (ambient := ambient) (depth := depth + 1)
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
                hIndex)

private theorem renameFreshVarsToBound_wellScoped (names : List Nat)
    (index ambient : Nat) (A : Formula) (hA : WellScoped ambient A)
    (hIndex : index < ambient) :
    WellScoped ambient (Formula.renameFreshVarsToBound names index A) := by
  induction names generalizing index A with
  | nil => exact hA
  | cons q names ih =>
      apply ih (index - 1) (Formula.replaceFreeAtomWithBound q index 0 A)
      · simpa using replaceFreeAtomWithBound_wellScoped q index 0 ambient A
          (by simpa using hA) hIndex
      · omega

private theorem wellScoped_weaken (A : Formula) {small large : Nat}
    (hLE : small ≤ large) (hA : WellScoped small A) :
    WellScoped large A := by
  induction hA generalizing large with
  | atom => exact .atom
  | bound h => exact .bound (Nat.lt_of_lt_of_le h hLE)
  | top => exact .top
  | bot => exact .bot
  | conj hA hB ihA ihB =>
      exact .conj (ihA hLE) (ihB hLE)
  | neg hA ih => exact .neg (ih hLE)
  | ex hA ih =>
      exact .ex (ih (by omega))
  | all hA ih =>
      exact .all (ih (by omega))

private theorem renameFreshVariablesToBound_wellScoped (names : List Nat)
    (ambient : Nat) (A : Formula) (hA : WellScoped ambient A)
    (hLen : names.length = ambient) :
    WellScoped ambient (Formula.renameFreshVariablesToBound names A) := by
  cases names with
  | nil =>
      have hLen' : 0 = ambient := by simpa using hLen
      have hAmbient : ambient = 0 := hLen'.symm
      subst ambient
      exact hA
  | cons q names =>
      have hIndex : names.length < ambient := by
        simp only [List.length_cons] at hLen
        omega
      simpa [Formula.renameFreshVariablesToBound, List.length_cons] using
        renameFreshVarsToBound_wellScoped (q :: names) names.length ambient A hA hIndex

theorem freshVars_length (n : Nat) (used : Finset Nat) :
    (Formula.freshVars n used).length = n := by
  induction n generalizing used with
  | zero => rfl
  | succ n ih =>
      simp [Formula.freshVars, ih]

-- 全称prefixを開いても、全体が「全称prefixの下の否定」という形に保たれる。
private theorem openAux_wrapAll_neg_shape (depth q n : Nat) (A : Formula) :
    ∃ B, Formula.openAux depth (.atom q) (Formula.wrapAll n (.neg A)) =
      Formula.wrapAll n (.neg B) := by
  induction n generalizing depth A with
  | zero =>
      exact ⟨Formula.openAux depth (.atom q) A, by
        simp [Formula.wrapAll, Formula.openAux]⟩
  | succ n ih =>
      obtain ⟨B, hB⟩ := ih (depth + 1) A
      refine ⟨B, ?_⟩
      simpa [Formula.wrapAll, Formula.openAux] using congrArg Formula.all hB

private theorem openBinder_wrapAll_neg_shape (n q : Nat) (A : Formula) :
    ∃ B, Formula.openBinder (Formula.wrapAll n (.neg A)) (.atom q) =
      Formula.wrapAll n (.neg B) := by
  simpa [Formula.openBinder] using openAux_wrapAll_neg_shape 0 q n A

-- 否定・連言・存在式の全称prefix形を避けた式は、全称primeである。
-- 全称量化子だけは再帰的に許し、量化子の内側でも同じ条件を確認する。
private theorem universalPrime_of_no_bad_prefix (A : Formula)
    (hNeg : ∀ n B, A ≠ Formula.wrapAll n (.neg B))
    (hConj : ∀ n B C, A ≠ Formula.wrapAll n (.conj B C))
    (hEx : ∀ n B, A ≠ Formula.wrapAll n (.ex B)) :
    IsUniversalPrimeFormula A := by
  induction A with
  | atom n => exact .prime (.atom n)
  | bound n => exact .prime (.bound n)
  | top => exact .prime .top
  | bot => exact .prime .bot
  | neg B => exact False.elim (hNeg 0 B rfl)
  | conj B C => exact False.elim (hConj 0 B C rfl)
  | ex B => exact False.elim (hEx 0 B rfl)
  | all B ih =>
      apply IsUniversalPrimeFormula.all
      apply ih
      · intro n C hEq
        apply hNeg (n + 1) C
        simp [Formula.wrapAll, hEq]
      · intro n C D hEq
        apply hConj (n + 1) C D
        simp [Formula.wrapAll, hEq]
      · intro n C hEq
        apply hEx (n + 1) C
        simp [Formula.wrapAll, hEq]

-- 優先順位つきの展開規則がどれも適用できない場合、葉の式はuniversal-primeになる。
private theorem noBadNegPrefix_of_notLine2 (S : Sequent) (A : Formula)
    (hNoLine : ¬ matchesLine2 S) (hA : A ∈ S.succedent) :
    ∀ n B, A ≠ Formula.wrapAll n (.neg B) := by
  intro n B hEq
  have hMember : Formula.wrapAll n (.neg B) ∈ S.succedent := by
    simpa [hEq] using hA
  rcases Multiset.exists_cons_of_mem hMember with ⟨Δ, hΔ⟩
  exact hNoLine ⟨n, B, Δ, hΔ⟩

private theorem noBadConjPrefix_of_notLine4 (S : Sequent) (A : Formula)
    (hNoLine : ¬ matchesLine4 S) (hA : A ∈ S.succedent) :
    ∀ n B C, A ≠ Formula.wrapAll n (.conj B C) := by
  intro n B C hEq
  have hMember : Formula.wrapAll n (.conj B C) ∈ S.succedent := by
    simpa [hEq] using hA
  rcases Multiset.exists_cons_of_mem hMember with ⟨Δ, hΔ⟩
  exact hNoLine ⟨n, B, C, Δ, hΔ⟩

private theorem noBadExPrefix_of_notLine6 (S : Sequent) (A : Formula)
    (hNoLine : ¬ matchesLine6 S) (hA : A ∈ S.succedent) :
    ∀ n B, A ≠ Formula.wrapAll n (.ex B) := by
  intro n B hEq
  have hMember : Formula.wrapAll n (.ex B) ∈ S.succedent := by
    simpa [hEq] using hA
  rcases Multiset.exists_cons_of_mem hMember with ⟨Δ, hΔ⟩
  exact hNoLine ⟨n, B, Δ, hΔ⟩

-- Definition 14の展開規則がどれも適用できないSは、終端条件のsemiprimeである。
theorem semiprime_of_no_matches (S : Sequent)
    (hScoped : WellScopedSequent S)
    (h1 : ¬ matchesLine1 S) (h2 : ¬ matchesLine2 S)
    (h3 : ¬ matchesLine3 S) (h4 : ¬ matchesLine4 S)
    (h5 : ¬ matchesLine5 S) (h6 : ¬ matchesLine6 S)
    (h7 : ¬ matchesLine7 S) :
    IsSemiprimeSequent S := by
  constructor
  · intro A hA
    cases A with
    | atom n => exact .atom n
    | bound n =>
        have hBound : WellScoped 0 (.bound n) := hScoped.1 _ hA
        cases hBound with
        | bound hn => omega
    | top => exact .top
    | bot => exact .bot
    | neg A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h1 ⟨A, Γ, hΓ⟩)
    | conj A B =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h3 ⟨A, B, Γ, hΓ⟩)
    | ex A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h5 ⟨A, Γ, hΓ⟩)
    | all A =>
        rcases Multiset.exists_cons_of_mem hA with ⟨Γ, hΓ⟩
        exact False.elim (h7 ⟨A, Γ, hΓ⟩)
  · intro A hA
    exact universalPrime_of_no_bad_prefix A
      (noBadNegPrefix_of_notLine2 S A h2 hA)
      (noBadConjPrefix_of_notLine4 S A h4 hA)
      (noBadExPrefix_of_notLine6 S A h6 hA)

private theorem line6_openAux_wrapAll_ex_shape (depth n q : Nat) (A : Formula) :
    Formula.openAux depth (.atom q) (Formula.wrapAll n (.ex A)) =
      Formula.wrapAll n (.ex (Formula.openAux (depth + n + 1) (.atom q) A)) := by
  induction n generalizing depth with
  | zero => simp [Formula.wrapAll, Formula.openAux]
  | succ n ih =>
      simp only [Formula.wrapAll, Formula.openAux]
      rw [ih (depth + 1)]
      simp [Formula.wrapAll, Formula.openAux, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem line6_openBinder_wrapAll_ex_shape (n q : Nat) (A : Formula) :
    Formula.openBinder (Formula.wrapAll n (.ex A)) (.atom q) =
      Formula.wrapAll n (.ex (Formula.openAux (n + 1) (.atom q) A)) := by
  simpa [Formula.openBinder] using line6_openAux_wrapAll_ex_shape 0 n q A

private theorem line6_openAllPrefix_shape (n : Nat) (qs : List Nat)
    (A : Formula) (hLen : qs.length = n) :
    ∃ Aplus, Formula.openAllPrefix qs (Formula.wrapAll n (.ex A)) = .ex Aplus := by
  induction n generalizing qs A with
  | zero =>
      have hqs : qs = [] :=
        List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      exact ⟨A, by simp [Formula.openAllPrefix, Formula.wrapAll]⟩
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          obtain ⟨Aplus, hTailShape⟩ :=
            ih qs (Formula.openAux (n + 1) (.atom q) A) hTail
          refine ⟨Aplus, ?_⟩
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [line6_openBinder_wrapAll_ex_shape]
          rw [hTailShape]

theorem wellScopedContext_cons {A : Formula} {Γ : Multiset Formula}
    (hA : WellScoped 0 A) (hΓ : WellScopedContext Γ) :
    WellScopedContext (A ::ₘ Γ) := by
  intro B hB
  rcases Multiset.mem_cons.mp hB with hEq | hB
  · subst B
    exact hA
  · exact hΓ B hB

end PaperSemantics.Section3.LK

namespace PaperSemantics.Section3.LK

open PaperLK.Section3

namespace Sequent

-- シークエントの尺度は左右に現れる全式の尺度を合計したもの。
-- constructS0TreeNodeの再帰が各展開規則で真に減ることを示すのに用いる。
def quantifierCount (S : Sequent) : Nat :=
  (S.antecedent.map Formula.quantifierCount).sum +
    (S.succedent.map Formula.quantifierCount).sum

def logicalSymbolCount (S : Sequent) : Nat :=
  (S.antecedent.map Formula.logicalSymbolCount).sum +
    (S.succedent.map Formula.logicalSymbolCount).sum

@[simp] theorem quantifierCount_left_cons (A : Formula) (Γ Δ : Multiset Formula) :
    quantifierCount ⟨A ::ₘ Γ, Δ⟩ =
      Formula.quantifierCount A + quantifierCount ⟨Γ, Δ⟩ := by
  simp [quantifierCount, Multiset.map_cons, Multiset.sum_cons,
    Nat.add_assoc, Nat.add_comm] <;> omega

@[simp] theorem quantifierCount_right_cons (A : Formula) (Γ Δ : Multiset Formula) :
    quantifierCount ⟨Γ, A ::ₘ Δ⟩ =
      Formula.quantifierCount A + quantifierCount ⟨Γ, Δ⟩ := by
  simp [quantifierCount, Multiset.map_cons, Multiset.sum_cons,
    Nat.add_assoc, Nat.add_comm] <;> omega

@[simp] theorem logicalSymbolCount_left_cons (A : Formula) (Γ Δ : Multiset Formula) :
    logicalSymbolCount ⟨A ::ₘ Γ, Δ⟩ =
      Formula.logicalSymbolCount A + logicalSymbolCount ⟨Γ, Δ⟩ := by
  simp [logicalSymbolCount, Multiset.map_cons, Multiset.sum_cons,
    Nat.add_assoc, Nat.add_comm] <;> omega

@[simp] theorem logicalSymbolCount_right_cons (A : Formula) (Γ Δ : Multiset Formula) :
    logicalSymbolCount ⟨Γ, A ::ₘ Δ⟩ =
      Formula.logicalSymbolCount A + logicalSymbolCount ⟨Γ, Δ⟩ := by
  simp [logicalSymbolCount, Multiset.map_cons, Multiset.sum_cons,
    Nat.add_assoc, Nat.add_comm] <;> omega

end Sequent

-- de Bruijn indexをshiftしても、必要な束縛深さを満たす性質は保たれる。
theorem shiftBound_wellScoped (amount cutoff depth : Nat) {A : Formula}
    (hA : WellScoped depth A) :
    WellScoped (depth + amount) (Formula.shiftBound amount cutoff A) := by
  induction hA generalizing amount cutoff with
  | atom => exact .atom
  | @bound depth n h =>
      by_cases hcut : cutoff ≤ n
      · simp [Formula.shiftBound, hcut]
        exact .bound (by omega)
      · simp [Formula.shiftBound, hcut]
        exact .bound (by omega)
  | top => exact .top
  | bot => exact .bot
  | conj hA hB ihA ihB => exact .conj (ihA amount cutoff) (ihB amount cutoff)
  | neg hA ih => exact .neg (ih amount cutoff)
  | ex hA ih =>
      exact .ex (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih amount (cutoff + 1))
  | all hA ih =>
      exact .all (by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih amount (cutoff + 1))

-- openAuxで束縛変数を置換した後のwellScoped性を示す。
-- ambientは置換式Rが使える外側の束縛数、depthは式A内の現在位置である。
theorem openAux_wellScoped (ambient depth : Nat) {A R : Formula}
    (hR : WellScoped ambient R) (hA : WellScoped (ambient + depth + 1) A) :
    WellScoped (ambient + depth) (Formula.openAux depth R A) := by
  induction A generalizing ambient depth R with
  | atom n => exact .atom
  | bound n =>
      cases hA with
      | bound hn =>
          by_cases hEq : n = depth
          · subst n
            simpa [Formula.openAux] using
              shiftBound_wellScoped depth 0 ambient hR
          · by_cases hDepthLt : depth < n
            · have hn' : n - 1 < ambient + depth := by omega
              simpa [Formula.openAux, hEq, hDepthLt] using
                (WellScoped.bound hn')
            · have hn' : n < ambient + depth := by omega
              have hnot : ¬ depth < n := hDepthLt
              simpa [Formula.openAux, hEq, hnot] using
                (WellScoped.bound hn')
  | top => exact .top
  | bot => exact .bot
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          exact .conj (ihA ambient depth hR hA) (ihB ambient depth hR hB)
  | neg A ih =>
      cases hA with
      | neg hA => exact .neg (ih ambient depth hR hA)
  | ex A ih =>
      cases hA with
      | ex hA =>
          exact .ex (ih ambient (depth + 1) hR
            (by simpa [Nat.add_assoc] using hA))
  | all A ih =>
      cases hA with
      | all hA =>
          exact .all (ih ambient (depth + 1) hR
            (by simpa [Nat.add_assoc] using hA))

theorem openBinder_wellScoped_at {A R : Formula} {ambient : Nat}
    (hA : WellScoped (ambient + 1) A) (hR : WellScoped ambient R) :
    WellScoped ambient (Formula.openBinder A R) := by
  simpa [Formula.openBinder] using openAux_wellScoped ambient 0 hR hA

theorem openBinder_wellScoped {A R : Formula}
    (hA : WellScoped 1 A) (hR : WellScoped 0 R) :
    WellScoped 0 (Formula.openBinder A R) :=
  openBinder_wellScoped_at hA hR

-- 全称prefixを新鮮変数リストqsで開いても、開いた式は深さ0でwell-scopedになる。
theorem openAllPrefix_wellScoped (qs : List Nat) (A : Formula)
    (hA : WellScoped 0 A) :
    WellScoped 0 (Formula.openAllPrefix qs A) := by
  induction qs generalizing A with
  | nil => exact hA
  | cons q qs ih =>
      cases A with
      | all B =>
          have hB : WellScoped 1 B := by
            cases hA with
            | all hB => exact hB
          apply ih
          exact openBinder_wellScoped hB .atom
      | atom n => exact hA
      | bound n => exact hA
      | top => exact hA
      | bot => exact hA
      | conj B C => exact hA
      | neg B => exact hA
      | ex B => exact hA

-- Definition 14の6行目で作る証人式が、n個の外側束縛変数の下でwell-scopedである。
theorem line6ExistentialFormula_wellScoped (Γ Δ : Multiset Formula)
    (n : Nat) (A : Formula)
    (hMain : WellScoped 0 (Formula.wrapAll n (.ex A))) :
    WellScoped n (line6ExistentialFormula Γ Δ n A) := by
  classical
  let S : Sequent := ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  let qs := Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := freshVars_length n _
  obtain ⟨Aplus, hShape⟩ := line6_openAllPrefix_shape n qs A hLen
  have hAplus : WellScoped 1 Aplus := by
    have hOpened := openAllPrefix_wellScoped qs
      (Formula.wrapAll n (.ex A)) hMain
    rw [hShape] at hOpened
    cases hOpened with
    | ex hAplus => simpa using hAplus
  let G := existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus
  have hG : WellScoped 0 G :=
    wellScoped_of_noBoundOrQuantifiers
      (existentialWitnessFormula_noBoundOrQuantifiers _ _) 0
  have hOpened : WellScoped 0 (Formula.openBinder Aplus G) :=
    openBinder_wellScoped hAplus hG
  have hOpenedN : WellScoped n (Formula.openBinder Aplus G) :=
    wellScoped_weaken _ (Nat.zero_le n) hOpened
  unfold line6ExistentialFormula
  dsimp [S, qs]
  rw [hShape]
  dsimp [G]
  exact renameFreshVariablesToBound_wellScoped
    (Formula.freshVars n (sequentFreeVars
      ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩))
    n (Formula.openBinder Aplus
      (existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus))
    (by simpa [G] using hOpenedN) hLen

-- wrapAllが追加した全称量化子を外すと、本体のwellScoped深さがnだけ増える。
theorem wellScoped_unwrapAll {A : Formula} (n depth : Nat)
    (hA : WellScoped depth (Formula.wrapAll n A)) :
    WellScoped (depth + n) A := by
  induction n generalizing depth with
  | zero => simpa [Formula.wrapAll] using hA
  | succ n ih =>
      have hBody : WellScoped (depth + 1) (Formula.wrapAll n A) := by
        cases hA with
        | all hBody => exact hBody
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (depth + 1) hBody

-- 深さnでwell-scopedな式には、外側へn個の全称量化子を戻せる。
theorem wellScoped_wrapAll {A : Formula} (n depth : Nat)
    (hA : WellScoped (depth + n) A) :
    WellScoped depth (Formula.wrapAll n A) := by
  induction n generalizing depth with
  | zero => simpa [Formula.wrapAll] using hA
  | succ n ih =>
      apply WellScoped.all
      apply ih (depth + 1)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hA

private theorem hasNoQuantifiers_count_eq_zero {A : Formula}
    (h : HasNoQuantifiers A) : Formula.quantifierCount A = 0 := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [Formula.quantifierCount, ihA h.1, ihB h.2]
  | neg A ih => exact ih h
  | ex A => cases h
  | all A => cases h

-- shiftBoundは式の論理構造を変えず、量化子数を保つ。
private theorem quantifierCount_shiftBound (amount cutoff : Nat) (A : Formula) :
    Formula.quantifierCount (Formula.shiftBound amount cutoff A) =
      Formula.quantifierCount A := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;> simp [Formula.shiftBound, Formula.quantifierCount, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.shiftBound, Formula.quantifierCount, ihA, ihB]
  | neg A ih => simp [Formula.shiftBound, Formula.quantifierCount, ih]
  | ex A ih => simp [Formula.shiftBound, Formula.quantifierCount, ih]
  | all A ih => simp [Formula.shiftBound, Formula.quantifierCount, ih]

-- 量化子を含まない式を開いても、量化子数は0のまま。
private theorem quantifierCount_openAux_of_noQuantifiers (depth : Nat)
    (R A : Formula) (hR : HasNoQuantifiers R) :
    Formula.quantifierCount (Formula.openAux depth R A) =
      Formula.quantifierCount A := by
  induction A generalizing depth R with
  | atom n => rfl
  | bound n =>
      by_cases hEq : n = depth
      · subst n
        simp [Formula.openAux, Formula.quantifierCount,
          quantifierCount_shiftBound, hasNoQuantifiers_count_eq_zero hR]
      · by_cases hLt : depth < n
        · simp [Formula.openAux, Formula.quantifierCount, hEq, hLt]
        · have hGt : n < depth := by omega
          simp [Formula.openAux, Formula.quantifierCount, hEq, hLt]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.openAux, Formula.quantifierCount, ihA depth R hR, ihB depth R hR]
  | neg A ih => simp [Formula.openAux, Formula.quantifierCount, ih depth R hR]
  | ex A ih => simp [Formula.openAux, Formula.quantifierCount, ih (depth + 1) R hR]
  | all A ih => simp [Formula.openAux, Formula.quantifierCount, ih (depth + 1) R hR]

@[simp] theorem quantifierCount_openBinder_of_noQuantifiers (A B : Formula)
    (hB : HasNoQuantifiers B) :
    Formula.quantifierCount (Formula.openBinder A B) =
      Formula.quantifierCount A := by
  simpa [Formula.openBinder] using quantifierCount_openAux_of_noQuantifiers 0 B A hB

-- 自由変数からboundへの置換は、式の量化子数を変えない。
private theorem quantifierCount_replaceFreeAtomWithBound
    (q index depth : Nat) (A : Formula) :
    Formula.quantifierCount (Formula.replaceFreeAtomWithBound q index depth A) =
      Formula.quantifierCount A := by
  induction A generalizing depth with
  | atom n =>
      by_cases hEq : n = q <;>
        simp [Formula.replaceFreeAtomWithBound, Formula.quantifierCount, hEq]
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.replaceFreeAtomWithBound, Formula.quantifierCount, ihA, ihB]
  | neg A ih =>
      simp [Formula.replaceFreeAtomWithBound, Formula.quantifierCount, ih]
  | ex A ih =>
      simp [Formula.replaceFreeAtomWithBound, Formula.quantifierCount, ih]
  | all A ih =>
      simp [Formula.replaceFreeAtomWithBound, Formula.quantifierCount, ih]

private theorem quantifierCount_renameFreshVarsToBound
    (names : List Nat) (index : Nat) (A : Formula) :
    Formula.quantifierCount (Formula.renameFreshVarsToBound names index A) =
      Formula.quantifierCount A := by
  induction names generalizing index A with
  | nil => rfl
  | cons q names ih =>
      simp only [Formula.renameFreshVarsToBound]
      rw [ih, quantifierCount_replaceFreeAtomWithBound]

private theorem quantifierCount_renameFreshVariablesToBound
    (names : List Nat) (A : Formula) :
    Formula.quantifierCount (Formula.renameFreshVariablesToBound names A) =
      Formula.quantifierCount A := by
  exact quantifierCount_renameFreshVarsToBound names (names.length - 1) A

-- 全称prefixを開く操作と存在式本体の変形で、6行目の証人式の量化子数を評価する。
private theorem quantifierCount_openAllPrefix_wrapAll_ex (n : Nat)
    (qs : List Nat) (A : Formula) (hLen : qs.length = n) :
    Formula.quantifierCount (Formula.openAllPrefix qs (Formula.wrapAll n (.ex A))) =
      Formula.quantifierCount A + 1 := by
  induction n generalizing qs A with
  | zero =>
      have hqs : qs = [] :=
        List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      simp [Formula.openAllPrefix, Formula.wrapAll, Formula.quantifierCount]
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [line6_openBinder_wrapAll_ex_shape]
          rw [ih qs (Formula.openAux (n + 1) (.atom q) A) hTail]
          have hOpenCount :=
            quantifierCount_openAux_of_noQuantifiers (n + 1) (.atom q) A trivial
          simp [Formula.quantifierCount, hOpenCount]

-- 6行目の式は元の全称prefix付き存在式より量化子数が1つ少ない。
-- 再帰構成の停止性において、量化子数が減る主要なケースとなる。
theorem line6ExistentialFormula_quantifierCount (Γ Δ : Multiset Formula)
    (n : Nat) (A : Formula) :
    Formula.quantifierCount (line6ExistentialFormula Γ Δ n A) =
      Formula.quantifierCount A := by
  classical
  let S : Sequent := ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  let qs := Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := freshVars_length n _
  obtain ⟨Aplus, hShape⟩ := line6_openAllPrefix_shape n qs A hLen
  let G := existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus
  have hGNoQuant : HasNoQuantifiers
      (existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus) :=
    existentialWitnessFormula_noQuantifiers _ _
  have hShape' : Formula.openAllPrefix qs (Formula.wrapAll n (.ex A)) = .ex Aplus :=
    hShape
  have hOpenCount := congrArg Formula.quantifierCount hShape'
  rw [quantifierCount_openAllPrefix_wrapAll_ex n qs A hLen] at hOpenCount
  simp only [Formula.quantifierCount] at hOpenCount
  have hAplusCount : Formula.quantifierCount Aplus = Formula.quantifierCount A := by
    omega
  unfold line6ExistentialFormula
  dsimp [S, qs]
  rw [hShape]
  dsimp [G]
  change Formula.quantifierCount
    (Formula.renameFreshVariablesToBound qs (Formula.openBinder Aplus G)) =
      Formula.quantifierCount A
  rw [quantifierCount_renameFreshVariablesToBound]
  rw [quantifierCount_openBinder_of_noQuantifiers Aplus G (by simpa [G] using hGNoQuant)]
  exact hAplusCount

@[simp] private theorem quantifierCount_wrapAll (n : Nat) (A : Formula) :
    Formula.quantifierCount (Formula.wrapAll n A) =
      n + Formula.quantifierCount A := by
  induction n with
  | zero => simp [Formula.wrapAll]
  | succ n ih =>
      simp [Formula.wrapAll, Formula.quantifierCount, ih,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

-- 論理記号数についても、de Bruijn indexのshiftは値を変えない。
private theorem logicalSymbolCount_shiftBound (amount cutoff : Nat) (A : Formula) :
    Formula.logicalSymbolCount (Formula.shiftBound amount cutoff A) =
      Formula.logicalSymbolCount A := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;> simp [Formula.shiftBound, Formula.logicalSymbolCount, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.shiftBound, Formula.logicalSymbolCount, ihA, ihB]
  | neg A ih => simp [Formula.shiftBound, Formula.logicalSymbolCount, ih]
  | ex A ih => simp [Formula.shiftBound, Formula.logicalSymbolCount, ih]
  | all A ih => simp [Formula.shiftBound, Formula.logicalSymbolCount, ih]

-- 新鮮な原子式で量化子なしの式を開いても、論理記号数を保つ。
private theorem logicalSymbolCount_openAux_atom (depth q : Nat) (A : Formula) :
    Formula.logicalSymbolCount (Formula.openAux depth (.atom q) A) =
      Formula.logicalSymbolCount A := by
  induction A generalizing depth with
  | atom n => rfl
  | bound n =>
      by_cases hEq : n = depth
      · subst n
        simp [Formula.openAux, Formula.logicalSymbolCount,
          logicalSymbolCount_shiftBound]
      · by_cases hLt : depth < n
        · simp [Formula.openAux, Formula.logicalSymbolCount, hEq, hLt]
        · have hGt : n < depth := by omega
          simp [Formula.openAux, Formula.logicalSymbolCount, hEq, hLt]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.openAux, Formula.logicalSymbolCount, ihA depth, ihB depth]
  | neg A ih => simp [Formula.openAux, Formula.logicalSymbolCount, ih depth]
  | ex A ih => simp [Formula.openAux, Formula.logicalSymbolCount, ih (depth + 1)]
  | all A ih => simp [Formula.openAux, Formula.logicalSymbolCount, ih (depth + 1)]

@[simp] theorem logicalSymbolCount_openBinder_atom (A : Formula) (q : Nat) :
    Formula.logicalSymbolCount (Formula.openBinder A (.atom q)) =
      Formula.logicalSymbolCount A := by
  simpa [Formula.openBinder] using logicalSymbolCount_openAux_atom 0 q A

@[simp] private theorem logicalSymbolCount_wrapAll (n : Nat) (A : Formula) :
    Formula.logicalSymbolCount (Formula.wrapAll n A) =
      n + Formula.logicalSymbolCount A := by
  induction n with
  | zero => simp [Formula.wrapAll]
  | succ n ih =>
      simp [Formula.wrapAll, Formula.logicalSymbolCount, ih,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem openAllPrefix_wrapAll_neg_shape_count (n : Nat) (qs : List Nat)
    (A : Formula) (hLen : qs.length = n) :
    ∃ B, Formula.openAllPrefix qs (Formula.wrapAll n (.neg A)) = .neg B ∧
      Formula.quantifierCount B = Formula.quantifierCount A := by
  induction n generalizing qs A with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      exact ⟨A, by simp [Formula.openAllPrefix, Formula.wrapAll]⟩
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          obtain ⟨C, hOpenShape⟩ := openBinder_wrapAll_neg_shape n q A
          have hOpenCount :
              Formula.quantifierCount
                (Formula.openBinder (Formula.wrapAll n (.neg A)) (.atom q)) =
              Formula.quantifierCount (Formula.wrapAll n (.neg A)) :=
            quantifierCount_openBinder_of_noQuantifiers
              (Formula.wrapAll n (.neg A)) (.atom q) trivial
          have hCCount : Formula.quantifierCount C = Formula.quantifierCount A := by
            have hEq :
                n + (Formula.quantifierCount C + 1) =
                  n + (Formula.quantifierCount A + 1) := by
              simpa [hOpenShape, quantifierCount_wrapAll,
                Formula.quantifierCount] using hOpenCount
            omega
          obtain ⟨B, hTailShape, hBCount⟩ := ih qs C hTail
          refine ⟨B, ?_, hBCount.trans hCCount⟩
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [hOpenShape, hTailShape]

private theorem openAllPrefix_wrapAll_neg_logicalCount (n : Nat) (qs : List Nat)
    (A : Formula) (hLen : qs.length = n) :
    ∃ B, Formula.openAllPrefix qs (Formula.wrapAll n (.neg A)) = .neg B ∧
      Formula.logicalSymbolCount B = Formula.logicalSymbolCount A := by
  induction n generalizing qs A with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      exact ⟨A, by simp [Formula.openAllPrefix, Formula.wrapAll]⟩
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          obtain ⟨C, hOpenShape⟩ := openBinder_wrapAll_neg_shape n q A
          have hOpenCount :
              Formula.logicalSymbolCount
                (Formula.openBinder (Formula.wrapAll n (.neg A)) (.atom q)) =
              Formula.logicalSymbolCount (Formula.wrapAll n (.neg A)) :=
            logicalSymbolCount_openBinder_atom (Formula.wrapAll n (.neg A)) q
          have hCCount :
              Formula.logicalSymbolCount C = Formula.logicalSymbolCount A := by
            have hEq :
                n + (Formula.logicalSymbolCount C + 1) =
                  n + (Formula.logicalSymbolCount A + 1) := by
              simpa [hOpenShape, logicalSymbolCount_wrapAll,
                Formula.logicalSymbolCount] using hOpenCount
            omega
          obtain ⟨B, hTailShape, hBCount⟩ := ih qs C hTail
          refine ⟨B, ?_, hBCount.trans hCCount⟩
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [hOpenShape, hTailShape]

-- シークエント内の自由変数より大きい番号を選び、固有変数規則用の新鮮変数にする。
noncomputable def freshSequentVariable (S : Sequent) : Nat :=
  (sequentFreeVars S).sup id + 1

theorem freshSequentVariable_not_mem (S : Sequent) :
    freshSequentVariable S ∉ sequentFreeVars S := by
  intro h
  have hle : id (freshSequentVariable S) ≤ (sequentFreeVars S).sup id :=
    Finset.le_sup h
  dsimp [freshSequentVariable] at hle
  omega

-- well-scopedなS₀-sequentから、そのS₀-treeを再帰的に構成する中心関数。
-- 定義14の規則を上から順に試すため、先行規則が使えないという証拠も各nodeに保存する。
noncomputable def constructS0TreeNode : (S : Sequent) →
    WellScopedSequent S → S0TreeNode S
| ⟨Γ, Δ⟩, hScoped => by
  classical
  by_cases h1 : matchesLine1 ⟨Γ, Δ⟩
  · let A : Formula := Classical.choose h1
    -- 1行目: 左の否定を右へ移す。式本体と残りの文脈のwellScoped性を子へ渡す。
    have hRest : ∃ Γ', Γ = Formula.neg A ::ₘ Γ' := Classical.choose_spec h1
    let Γ' := Classical.choose hRest
    have hΓ : Γ = Formula.neg A ::ₘ Γ' := Classical.choose_spec hRest
    have hMain : WellScoped 0 (.neg A) := hScoped.1 _ (by rw [hΓ]; simp)
    have hA : WellScoped 0 A := by
      cases hMain with
      | neg hA => exact hA
    have hRest : WellScopedContext Γ' := by
      intro C hC
      apply hScoped.1 C
      rw [hΓ]
      exact Multiset.mem_cons.mpr (Or.inr hC)
    have hChild : WellScopedSequent ⟨Γ', A ::ₘ Δ⟩ :=
      ⟨hRest, wellScopedContext_cons hA hScoped.2⟩
    rw [hΓ]
    exact .line1 (constructS0TreeNode ⟨Γ', A ::ₘ Δ⟩ hChild)
  · by_cases h2 : matchesLine2 ⟨Γ, Δ⟩
    · let n := Classical.choose h2
      -- 2行目: 右辺の全称否定を新鮮変数で開いて左へ移す。
      -- 形状・量化子数・wellScoped性を補題で運び、子の式が定義どおりになることを確認する。
      have hRestA : ∃ A Δ', Δ = Formula.wrapAll n (.neg A) ::ₘ Δ' :=
        Classical.choose_spec h2
      let A : Formula := Classical.choose hRestA
      have hRest : ∃ Δ', Δ = Formula.wrapAll n (.neg A) ::ₘ Δ' :=
        Classical.choose_spec hRestA
      let Δ' := Classical.choose hRest
      have hΔ : Δ = Formula.wrapAll n (.neg A) ::ₘ Δ' :=
        Classical.choose_spec hRest
      have hMain : WellScoped 0 (Formula.wrapAll n (.neg A)) := by
        apply hScoped.2
        rw [hΔ]
        simp
      let qvars := Formula.freshVars n
        (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ'⟩)
      have hQlen : qvars.length = n := by
        dsimp [qvars]
        exact freshVars_length n _
      have hOpenedResult : ∃ B,
          Formula.openAllPrefix qvars (Formula.wrapAll n (.neg A)) = .neg B ∧
            Formula.quantifierCount B = Formula.quantifierCount A :=
        openAllPrefix_wrapAll_neg_shape_count n qvars A hQlen
      let B : Formula := Classical.choose hOpenedResult
      have hShapeCount := Classical.choose_spec hOpenedResult
      have hShape := hShapeCount.1
      have hCount := hShapeCount.2
      have hLogicResult : ∃ C,
          Formula.openAllPrefix qvars (Formula.wrapAll n (.neg A)) = .neg C ∧
            Formula.logicalSymbolCount C = Formula.logicalSymbolCount A :=
        openAllPrefix_wrapAll_neg_logicalCount n qvars A hQlen
      let C : Formula := Classical.choose hLogicResult
      have hLogicSpec := Classical.choose_spec hLogicResult
      have hSame : C = B := by
        have hEq := hLogicSpec.1.symm.trans hShape
        exact Formula.neg.inj hEq
      have hLogicCount : Formula.logicalSymbolCount B =
          Formula.logicalSymbolCount A := by
        rw [← hSame]
        exact hLogicSpec.2
      have hBody : WellScoped 0 B := by
        have hOpened := openAllPrefix_wellScoped qvars
          (Formula.wrapAll n (.neg A)) hMain
        rw [hShape] at hOpened
        cases hOpened with
        | neg hBody => exact hBody
      have hOpenEq :
          openUniversalNegPrefix n
            (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ'⟩) A = B := by
        change (match Formula.openAllPrefix qvars
          (Formula.wrapAll n (.neg A)) with
          | .neg X => X
          | _ => .bot) = B
        rw [hShape]
      have hRest : WellScopedContext Δ' := by
        intro C hC
        apply hScoped.2 C
        rw [hΔ]
        exact Multiset.mem_cons.mpr (Or.inr hC)
      have hChild : WellScopedSequent
          ⟨openUniversalNegPrefix n
            (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ'⟩) A
            ::ₘ Γ, Δ'⟩ := by
        rw [hOpenEq]
        exact ⟨wellScopedContext_cons hBody hScoped.1, hRest⟩
      have hn1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ'⟩ := by
        simpa [hΔ] using h1
      rw [hΔ]
      exact .line2 hn1
        (constructS0TreeNode
          ⟨openUniversalNegPrefix n
            (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ'⟩) A
            ::ₘ Γ, Δ'⟩ hChild)
    · by_cases h3 : matchesLine3 ⟨Γ, Δ⟩
      · let A : Formula := Classical.choose h3
        -- 3行目: 左の連言を2つの式に分ける。1・2行目が使えない証拠を記録する。
        have hRestB : ∃ B Γ', Γ = Formula.conj A B ::ₘ Γ' :=
          Classical.choose_spec h3
        let B : Formula := Classical.choose hRestB
        have hRest : ∃ Γ', Γ = Formula.conj A B ::ₘ Γ' :=
          Classical.choose_spec hRestB
        let Γ' := Classical.choose hRest
        have hΓ : Γ = Formula.conj A B ::ₘ Γ' :=
          Classical.choose_spec hRest
        have hMain : WellScoped 0 (.conj A B) := hScoped.1 _ (by rw [hΓ]; simp)
        have hA : WellScoped 0 A := by
          cases hMain with
          | conj hA _ => exact hA
        have hB : WellScoped 0 B := by
          cases hMain with
          | conj _ hB => exact hB
        have hRest : WellScopedContext Γ' := by
          intro C hC
          apply hScoped.1 C
          rw [hΓ]
          exact Multiset.mem_cons.mpr (Or.inr hC)
        have hChild : WellScopedSequent ⟨A ::ₘ B ::ₘ Γ', Δ⟩ :=
          ⟨wellScopedContext_cons hA (wellScopedContext_cons hB hRest), hScoped.2⟩
        have hn1 : ¬ matchesLine1 ⟨.conj A B ::ₘ Γ', Δ⟩ := by
          simpa [hΓ] using h1
        have hn2 : ¬ matchesLine2 ⟨.conj A B ::ₘ Γ', Δ⟩ := by
          simpa [hΓ] using h2
        rw [hΓ]
        exact .line3 hn1 hn2
          (constructS0TreeNode ⟨A ::ₘ B ::ₘ Γ', Δ⟩ hChild)
      · by_cases h4 : matchesLine4 ⟨Γ, Δ⟩
        · let n := Classical.choose h4
          -- 4行目: 右の連言を左右それぞれに置いた2つの子へ分岐する。
          have hRestAB : ∃ A B Δ', Δ = Formula.wrapAll n (.conj A B) ::ₘ Δ' :=
            Classical.choose_spec h4
          let A : Formula := Classical.choose hRestAB
          have hRestB : ∃ B Δ', Δ = Formula.wrapAll n (.conj A B) ::ₘ Δ' :=
            Classical.choose_spec hRestAB
          let B : Formula := Classical.choose hRestB
          have hRest : ∃ Δ', Δ = Formula.wrapAll n (.conj A B) ::ₘ Δ' :=
            Classical.choose_spec hRestB
          let Δ' := Classical.choose hRest
          have hΔ : Δ = Formula.wrapAll n (.conj A B) ::ₘ Δ' :=
            Classical.choose_spec hRest
          have hMain : WellScoped 0 (Formula.wrapAll n (.conj A B)) := by
            apply hScoped.2
            rw [hΔ]
            simp
          have hBody : WellScoped n (.conj A B) := by
            simpa using wellScoped_unwrapAll n 0 hMain
          have hA : WellScoped n A := by
            cases hBody with
            | conj hA _ => exact hA
          have hB : WellScoped n B := by
            cases hBody with
            | conj _ hB => exact hB
          have hA' : WellScoped 0 (Formula.wrapAll n A) :=
            wellScoped_wrapAll n 0 (by simpa using hA)
          have hB' : WellScoped 0 (Formula.wrapAll n B) :=
            wellScoped_wrapAll n 0 (by simpa using hB)
          have hRest : WellScopedContext Δ' := by
            intro C hC
            apply hScoped.2 C
            rw [hΔ]
            exact Multiset.mem_cons.mpr (Or.inr hC)
          have hChildA : WellScopedSequent ⟨Γ, Formula.wrapAll n A ::ₘ Δ'⟩ :=
            ⟨hScoped.1, wellScopedContext_cons hA' hRest⟩
          have hChildB : WellScopedSequent ⟨Γ, Formula.wrapAll n B ::ₘ Δ'⟩ :=
            ⟨hScoped.1, wellScopedContext_cons hB' hRest⟩
          have hn1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ'⟩ := by
            simpa [hΔ] using h1
          have hn2 : ¬ matchesLine2 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ'⟩ := by
            simpa [hΔ] using h2
          have hn3 : ¬ matchesLine3 ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ'⟩ := by
            simpa [hΔ] using h3
          rw [hΔ]
          exact .line4 hn1 hn2 hn3
            (constructS0TreeNode ⟨Γ, Formula.wrapAll n A ::ₘ Δ'⟩ hChildA)
            (constructS0TreeNode ⟨Γ, Formula.wrapAll n B ::ₘ Δ'⟩ hChildB)
        · by_cases h5 : matchesLine5 ⟨Γ, Δ⟩
          · let A : Formula := Classical.choose h5
            -- 5行目: 左の存在式を新鮮変数で開く。新鮮性と本体のwellScoped性を子に渡す。
            have hRest : ∃ Γ', Γ = Formula.ex A ::ₘ Γ' :=
              Classical.choose_spec h5
            let Γ' := Classical.choose hRest
            have hΓ : Γ = Formula.ex A ::ₘ Γ' := Classical.choose_spec hRest
            have hMain : WellScoped 0 (.ex A) :=
              hScoped.1 _ (by rw [hΓ]; simp)
            have hBody : WellScoped 1 A := by
              cases hMain with
              | ex hA => exact hA
            let q := freshSequentVariable ⟨.ex A ::ₘ Γ', Δ⟩
            have hq : q ∉ sequentFreeVars ⟨.ex A ::ₘ Γ', Δ⟩ :=
              freshSequentVariable_not_mem _
            have hOpen : WellScoped 0 (Formula.openBinder A (.atom q)) :=
              openBinder_wellScoped hBody .atom
            have hRest : WellScopedContext Γ' := by
              intro C hC
              apply hScoped.1 C
              rw [hΓ]
              exact Multiset.mem_cons.mpr (Or.inr hC)
            have hChild : WellScopedSequent
                ⟨Formula.openBinder A (.atom q) ::ₘ Γ', Δ⟩ :=
              ⟨wellScopedContext_cons hOpen hRest, hScoped.2⟩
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
            · let n := Classical.choose h6
              -- 6行目: 右の存在式をLemma 16用の証人式へ置き換える。
              -- 5行目まで適用できないという優先順位条件も、nodeの引数として保持する。
              have hRestA : ∃ A Δ', Δ = Formula.wrapAll n (.ex A) ::ₘ Δ' :=
                Classical.choose_spec h6
              let A : Formula := Classical.choose hRestA
              have hRest : ∃ Δ', Δ = Formula.wrapAll n (.ex A) ::ₘ Δ' :=
                Classical.choose_spec hRestA
              let Δ' := Classical.choose hRest
              have hΔ : Δ = Formula.wrapAll n (.ex A) ::ₘ Δ' :=
                Classical.choose_spec hRest
              have hMain : WellScoped 0 (Formula.wrapAll n (.ex A)) := by
                apply hScoped.2
                rw [hΔ]
                simp
              have hBody : WellScoped (n + 1) A := by
                have hWrapped := wellScoped_unwrapAll n 0 hMain
                cases hWrapped with
                | ex hA => simpa [Nat.add_assoc] using hA
              have hOpen : WellScoped n (line6ExistentialFormula Γ Δ' n A) :=
                line6ExistentialFormula_wellScoped Γ Δ' n A hMain
              have hOpenAll : WellScoped 0
                  (Formula.wrapAll n (line6ExistentialFormula Γ Δ' n A)) :=
                wellScoped_wrapAll n 0 (by simpa using hOpen)
              have hRest : WellScopedContext Δ' := by
                intro C hC
                apply hScoped.2 C
                rw [hΔ]
                exact Multiset.mem_cons.mpr (Or.inr hC)
              have hChild : WellScopedSequent
                  ⟨Γ, Formula.wrapAll n (line6ExistentialFormula Γ Δ' n A) ::ₘ Δ'⟩ :=
                ⟨hScoped.1, wellScopedContext_cons hOpenAll hRest⟩
              have hn1 : ¬ matchesLine1 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ'⟩ := by
                simpa [hΔ] using h1
              have hn2 : ¬ matchesLine2 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ'⟩ := by
                simpa [hΔ] using h2
              have hn3 : ¬ matchesLine3 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ'⟩ := by
                simpa [hΔ] using h3
              have hn4 : ¬ matchesLine4 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ'⟩ := by
                simpa [hΔ] using h4
              have hn5 : ¬ matchesLine5 ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ'⟩ := by
                simpa [hΔ] using h5
              rw [hΔ]
              exact .line6 hn1 hn2 hn3 hn4 hn5
                (constructS0TreeNode
                  ⟨Γ, Formula.wrapAll n (line6ExistentialFormula Γ Δ' n A) ::ₘ Δ'⟩
                  hChild)
            · by_cases h7 : matchesLine7 ⟨Γ, Δ⟩
              · let A : Formula := Classical.choose h7
                -- 7行目: 左の全称式をuniversalWitnessFormulaで開き、1つの子を作る。
                have hRest : ∃ Γ', Γ = Formula.all A ::ₘ Γ' :=
                  Classical.choose_spec h7
                let Γ' := Classical.choose hRest
                have hΓ : Γ = Formula.all A ::ₘ Γ' := Classical.choose_spec hRest
                have hMain : WellScoped 0 (.all A) :=
                  hScoped.1 _ (by rw [hΓ]; simp)
                have hBody : WellScoped 1 A := by
                  cases hMain with
                  | all hA => exact hA
                let witness := universalWitnessFormula ⟨.all A ::ₘ Γ', Δ⟩ A
                have hWitnessNoQuant : HasNoQuantifiers witness := by
                  exact universalWitnessFormula_noQuantifiers _ _
                have hOpenCount :
                    Formula.quantifierCount (Formula.openBinder A witness) =
                      Formula.quantifierCount A :=
                  quantifierCount_openBinder_of_noQuantifiers A witness hWitnessNoQuant
                have hOpen : WellScoped 0 (Formula.openBinder A witness) :=
                  openBinder_wellScoped hBody
                    (wellScoped_of_noBoundOrQuantifiers
                      (universalWitnessFormula_noBoundOrQuantifiers _ _) 0)
                have hRest : WellScopedContext Γ' := by
                  intro C hC
                  apply hScoped.1 C
                  rw [hΓ]
                  exact Multiset.mem_cons.mpr (Or.inr hC)
                have hChild : WellScopedSequent
                    ⟨Formula.openBinder A witness ::ₘ Γ', Δ⟩ :=
                  ⟨wellScopedContext_cons hOpen hRest, hScoped.2⟩
                have hn1 : ¬ matchesLine1 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h1
                have hn2 : ¬ matchesLine2 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h2
                have hn3 : ¬ matchesLine3 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h3
                have hn4 : ¬ matchesLine4 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h4
                have hn5 : ¬ matchesLine5 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h5
                have hn6 : ¬ matchesLine6 ⟨.all A ::ₘ Γ', Δ⟩ := by
                  simpa [hΓ] using h6
                rw [hΓ]
                exact .line7 hn1 hn2 hn3 hn4 hn5 hn6
                  (constructS0TreeNode
                    ⟨Formula.openBinder A witness ::ₘ Γ', Δ⟩ hChild)
              -- どの展開規則も使えないため、semiprime_of_no_matchesで葉にする。
              · exact .leaf (semiprime_of_no_matches ⟨Γ, Δ⟩ hScoped
                  h1 h2 h3 h4 h5 h6 h7)
termination_by S _hScoped =>
  -- 子の複雑さが必ず減ることを、量化子数を優先する辞書式尺度で示す。
  (Sequent.quantifierCount S, Sequent.logicalSymbolCount S)
decreasing_by
  all_goals
    simp_wf
    try rw [quantifierCount_openBinder_of_noQuantifiers A (.atom q) trivial]
    try rw [line6ExistentialFormula_quantifierCount]
    try rw [hOpenCount]
    try rw [hOpenEq]
    try rw [hCount]
    try rw [hLogicCount]
    dsimp [A] at *
    try dsimp [B] at *
    try dsimp [Γ'] at *
    try dsimp [Δ'] at *
    try dsimp [witness] at *
    first
    | conv in (Sequent.quantifierCount ⟨Γ, Δ⟩) => rw [hΓ]
    | conv in (Sequent.quantifierCount ⟨Γ, Δ⟩) => rw [hΔ]
    first
    | conv in (Sequent.logicalSymbolCount ⟨Γ, Δ⟩) => rw [hΓ]
    | conv in (Sequent.logicalSymbolCount ⟨Γ, Δ⟩) => rw [hΔ]
    simp [Prod.lex_def, Sequent.quantifierCount, Sequent.logicalSymbolCount,
      Formula.quantifierCount, Formula.logicalSymbolCount,
      Multiset.map_cons, Multiset.sum_cons, Nat.add_assoc]
    all_goals omega

theorem lemma15_construct_s0Tree (S : Sequent) (hS0 : IsS₀ S)
    (hScoped : WellScopedSequent S) : Nonempty (S0Tree S) :=
  -- 根のS₀性と再帰関数が作ったnodeをまとめ、存在型で返す。
  ⟨⟨hS0, constructS0TreeNode S hScoped⟩⟩

end PaperSemantics.Section3.LK
