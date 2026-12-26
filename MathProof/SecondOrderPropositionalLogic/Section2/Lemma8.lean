import SecondOrderPropositionalLogic.Section2.S0Tree_section2
import SecondOrderPropositionalLogic.Section2.LJ_section2

namespace PaperLK.Section2.Formula

def toLJ : PaperLK.Section2.Formula → PaperLJ.Section2.Formula
  | .atom n => .atom n
  | .bound n => .bound n
  | .top => .top
  | .bot => .bot
  | .conj A B => .conj (toLJ A) (toLJ B)
  | .neg A => .neg (toLJ A)
  | .ex A => .ex (toLJ A)

@[simp] theorem toLJ_freeVars (A : PaperLK.Section2.Formula) :
    (toLJ A).freeVars = A.freeVars := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLJ, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ihA, ihB]
  | neg A ih =>
      simp [toLJ, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ih]
  | ex A ih =>
      simp [toLJ, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ih]

theorem toLJ_shiftBound (amount cutoff : Nat) (A : PaperLK.Section2.Formula) :
    toLJ (PaperLK.Section2.Formula.shiftBound amount cutoff A) =
      PaperLJ.Section2.Formula.shiftBound amount cutoff (toLJ A) := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;>
        simp [toLJ, PaperLK.Section2.Formula.shiftBound,
          PaperLJ.Section2.Formula.shiftBound, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLJ, PaperLK.Section2.Formula.shiftBound,
        PaperLJ.Section2.Formula.shiftBound, ihA, ihB]
  | neg A ih =>
      simp [toLJ, PaperLK.Section2.Formula.shiftBound,
        PaperLJ.Section2.Formula.shiftBound, ih]
  | ex A ih =>
      simp [toLJ, PaperLK.Section2.Formula.shiftBound,
        PaperLJ.Section2.Formula.shiftBound, ih]

theorem toLJ_openAux (depth : Nat) (replacement A : PaperLK.Section2.Formula) :
    toLJ (PaperLK.Section2.Formula.openAux depth replacement A) =
      PaperLJ.Section2.Formula.openAux depth (toLJ replacement) (toLJ A) := by
  induction A generalizing depth with
  | atom n =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux]
  | bound n =>
      by_cases hEq : n = depth
      · simp [toLJ, PaperLK.Section2.Formula.openAux,
          PaperLJ.Section2.Formula.openAux, toLJ_shiftBound, hEq]
      · by_cases hLt : depth < n
        · simp [toLJ, PaperLK.Section2.Formula.openAux,
            PaperLJ.Section2.Formula.openAux, hEq, hLt]
        · simp [toLJ, PaperLK.Section2.Formula.openAux,
            PaperLJ.Section2.Formula.openAux, hEq, hLt]
  | top =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux]
  | bot =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux]
  | conj A B ihA ihB =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux, ihA, ihB]
  | neg A ih =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux, ih]
  | ex A ih =>
      simp [toLJ, PaperLK.Section2.Formula.openAux,
        PaperLJ.Section2.Formula.openAux, ih]

@[simp] theorem toLJ_openBinder (body replacement : PaperLK.Section2.Formula) :
    toLJ (PaperLK.Section2.Formula.openBinder body replacement) =
      PaperLJ.Section2.Formula.openBinder (toLJ body) (toLJ replacement) := by
  simp [PaperLK.Section2.Formula.openBinder,
    PaperLJ.Section2.Formula.openBinder, toLJ_openAux]

end PaperLK.Section2.Formula

namespace PaperSemantics.Section2.Lemma8

open PaperSemantics.Section2.LK

-- LK式をLJ式へ写す方向の証明で使う型の略記。
abbrev LKFormula := PaperLK.Section2.Formula
abbrev LJFormula := PaperLJ.Section2.Formula
abbrev LKSequent := PaperSemantics.Section2.LK.Sequent
abbrev LJProof := PaperLJ.Section2.LJ

-- LK右辺の各式Aを否定したものを、LJの左辺へ並べる。
def negatedSuccedent (Δ : Multiset LKFormula) : Multiset LJFormula :=
  Δ.map fun A => PaperLJ.Section2.Formula.neg (PaperLK.Section2.Formula.toLJ A)

-- LKシークエント Γ ⇒ Δ に対応するLJ左辺 Γ* を作る。
-- 元の左辺はそのまま、右辺は否定して左辺へ移す。
def starAntecedent (Γ Δ : Multiset LKFormula) : Multiset LJFormula :=
  Γ.map PaperLK.Section2.Formula.toLJ + negatedSuccedent Δ

-- 任意個の仮定をLJ左辺へ追加する。Multiset.induction_onでΞの個数に関する帰納を行う。
private theorem lj_weakenLeftMultiset {Γ : Multiset LJFormula}
    {Δ : Option LJFormula} (h : LJProof Γ Δ) (Ξ : Multiset LJFormula) :
    LJProof (Ξ + Γ) Δ := by
  induction Ξ using Multiset.induction_on with
  | empty => simpa using h
  | @cons A Ξ ih =>
      simpa [Multiset.cons_add, add_assoc] using
        (PaperLJ.Section2.LJ.weakeningLeft (A := A) ih)

-- 証明済みの仮定Aを含む文脈Γへ、A以外の式を弱化で追加する。
private theorem lj_weakenToContext {A : LJFormula} {Γ : Multiset LJFormula}
    (hA : A ∈ Γ) (h : LJProof (A ::ₘ 0) none) : LJProof Γ none := by
  rcases Multiset.exists_cons_of_mem hA with ⟨Ξ, hΞ⟩
  rw [hΞ]
  have h' := lj_weakenLeftMultiset h Ξ
  have hEq : Ξ + (A ::ₘ 0) = A ::ₘ Ξ := by
    rw [add_comm, Multiset.cons_add, zero_add]
  exact hEq ▸ h'

-- AとBの両方を含む文脈へ、2つの式以外を弱化で追加する。
-- hABは、多重集合からAを先に取り出したあとBも残ることを保証する。
private theorem lj_weakenToContextTwo {A B : LJFormula} {Γ : Multiset LJFormula}
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hAB : A ≠ B)
    (h : LJProof (A ::ₘ B ::ₘ 0) none) : LJProof Γ none := by
  rcases Multiset.exists_cons_of_mem hA with ⟨Ξ, hΞ⟩
  have hB' : B ∈ Ξ := by
    rw [hΞ] at hB
    rcases Multiset.mem_cons.mp hB with hEq | hB'
    · exact False.elim (hAB hEq.symm)
    · exact hB'
  rcases Multiset.exists_cons_of_mem hB' with ⟨Υ, hΥ⟩
  rw [hΞ, hΥ]
  have h' := lj_weakenLeftMultiset h Υ
  have hEq : Υ + (A ::ₘ B ::ₘ 0) = A ::ₘ B ::ₘ Υ := by
    rw [add_comm, Multiset.cons_add, Multiset.cons_add, zero_add]
  exact hEq ▸ h'

-- 素なS₀-sequentの左辺・右辺には、⊥、⊤、共通の命題変数のいずれかが現れる。
-- どれも存在しないと仮定して反例付値を作ると、S₀性と矛盾する。
private theorem primeLeafAlternatives (S : LKSequent)
    (hPrime : IsPrimeSequent S) (hS0 : IsS₀ S) :
    PaperLK.Section2.Formula.bot ∈ S.antecedent ∨
      PaperLK.Section2.Formula.top ∈ S.succedent ∨
      ∃ p, PaperLK.Section2.Formula.atom p ∈ S.antecedent ∧
        PaperLK.Section2.Formula.atom p ∈ S.succedent := by
  classical
  by_contra hNo
  have hNoBot : PaperLK.Section2.Formula.bot ∉ S.antecedent := by
    intro hBot
    exact hNo (Or.inl hBot)
  have hNoTop : PaperLK.Section2.Formula.top ∉ S.succedent := by
    intro hTop
    exact hNo (Or.inr (Or.inl hTop))
  have hNoCommon : ∀ p, PaperLK.Section2.Formula.atom p ∈ S.antecedent →
      PaperLK.Section2.Formula.atom p ∉ S.succedent := by
    intro p hLeft hRight
    exact hNo (Or.inr (Or.inr ⟨p, hLeft, hRight⟩))
  let v : Valuation := fun p =>
    if PaperLK.Section2.Formula.atom p ∈ S.antecedent then true else false
  have hLeft : antecedentTrue v S.antecedent := by
    intro C hC
    have hCPrime := hPrime.1 C hC
    cases C with
    | atom p => simp [evalWith, v, hC]
    | top => simp [evalWith]
    | bot => exact False.elim (hNoBot hC)
    | bound n => simp [IsPrimeFormula] at hCPrime
    | conj A B => simp [IsPrimeFormula] at hCPrime
    | neg A => simp [IsPrimeFormula] at hCPrime
    | ex A => simp [IsPrimeFormula] at hCPrime
  have hRight : succedentFalse v S.succedent := by
    intro C hC
    have hCPrime := hPrime.2 C hC
    cases C with
    | atom p =>
        have hNotLeft : PaperLK.Section2.Formula.atom p ∉ S.antecedent := by
          intro hLeftAtom
          exact hNoCommon p hLeftAtom hC
        simp [evalWith, v, hNotLeft]
    | top => exact False.elim (hNoTop hC)
    | bot => simp [evalWith]
    | bound n => simp [IsPrimeFormula] at hCPrime
    | conj A B => simp [IsPrimeFormula] at hCPrime
    | neg A => simp [IsPrimeFormula] at hCPrime
    | ex A => simp [IsPrimeFormula] at hCPrime
  obtain ⟨C, hC, hCTrue⟩ := hS0 v hLeft
  have hFalse := hRight C hC
  simp [hCTrue] at hFalse

-- ¬¬A ∧ ¬¬B と ¬(A ∧ B) は同時に仮定できないことをLJの規則で証明する。
-- これはLKの連言右規則をLJへ移す場合に現れる式の組み合わせを処理する。
private theorem negConjDoubleNegConflict (A B : LJFormula) :
    LJProof
      (PaperLJ.Section2.Formula.conj
          (PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.neg A))
          (PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.neg B)) ::ₘ
        PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.conj A B) ::ₘ 0) none := by
  let negConj := PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.conj A B)
  let doubleNegA := PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.neg A)
  let doubleNegB := PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.neg B)
  have hA : LJProof (A ::ₘ B ::ₘ 0) (some A) := by
    have h := lj_weakenLeftMultiset (PaperLJ.Section2.LJ.identity A) (B ::ₘ 0)
    have hEq : B ::ₘ A ::ₘ 0 = A ::ₘ B ::ₘ 0 :=
      Multiset.cons_swap B A 0
    exact hEq ▸ h
  have hB : LJProof (A ::ₘ B ::ₘ 0) (some B) := by
    have h := lj_weakenLeftMultiset (PaperLJ.Section2.LJ.identity B) (A ::ₘ 0)
    exact h
  have hConj := PaperLJ.Section2.LJ.conjRight hA hB
  have hBase : LJProof (A ::ₘ B ::ₘ negConj ::ₘ 0) none := by
    have hNeg := PaperLJ.Section2.LJ.negLeft hConj
    have hEq1 : negConj ::ₘ A ::ₘ B ::ₘ 0 =
        A ::ₘ negConj ::ₘ B ::ₘ 0 := Multiset.cons_swap negConj A (B ::ₘ 0)
    have hEq2 : A ::ₘ negConj ::ₘ B ::ₘ 0 =
        A ::ₘ B ::ₘ negConj ::ₘ 0 :=
      congrArg (fun rest => A ::ₘ rest) (Multiset.cons_swap negConj B 0)
    exact (hEq1.trans hEq2) ▸ hNeg
  have hNegA : LJProof (doubleNegA ::ₘ B ::ₘ negConj ::ₘ 0) none :=
    PaperLJ.Section2.LJ.negLeft (PaperLJ.Section2.LJ.negRight hBase)
  have hNegAReordered : LJProof (B ::ₘ doubleNegA ::ₘ negConj ::ₘ 0) none := by
    simpa [Multiset.cons_swap] using hNegA
  have hBoth : LJProof (doubleNegA ::ₘ doubleNegB ::ₘ negConj ::ₘ 0) none := by
    simpa [doubleNegA, doubleNegB, negConj, Multiset.cons_swap] using
      (PaperLJ.Section2.LJ.negLeft
        (PaperLJ.Section2.LJ.negRight hNegAReordered))
  have hFirstConj := PaperLJ.Section2.LJ.conjLeft1
    (A := doubleNegA) (B := doubleNegB) hBoth
  have hFirstConjReordered :
      LJProof
        (doubleNegB ::ₘ
          PaperLJ.Section2.Formula.conj doubleNegA doubleNegB ::ₘ negConj ::ₘ 0) none := by
    simpa [doubleNegA, doubleNegB, negConj, Multiset.cons_swap] using hFirstConj
  have hSecondConj :=
    PaperLJ.Section2.LJ.conjLeft2
      (A := doubleNegB) (B := doubleNegA)
      hFirstConjReordered
  have hRepeated :
      LJProof
        (PaperLJ.Section2.Formula.conj doubleNegA doubleNegB ::ₘ
          PaperLJ.Section2.Formula.conj doubleNegA doubleNegB ::ₘ negConj ::ₘ 0) none := by
    simpa [doubleNegA, doubleNegB, negConj] using hSecondConj
  simpa [doubleNegA, doubleNegB, negConj] using
    (PaperLJ.Section2.LJ.contractionLeft hRepeated)

-- Sの自由変数でないqは、Γ・Δから作ったLJ左辺starAntecedentにも現れない。
-- line5の固有変数条件を、変換後の文脈について示すために使う。
private theorem q_not_free_in_star {Γ Δ : Multiset LKFormula} {q : Nat}
    (S : LKSequent) (hq : q ∉ sequentFreeVars S)
    (hΓ : ∀ A ∈ Γ, A ∈ S.antecedent)
    (hΔ : ∀ A ∈ Δ, A ∈ S.succedent) {C : LJFormula}
    (hC : C ∈ starAntecedent Γ Δ) : q ∉ C.freeVars := by
  rcases Multiset.mem_add.mp hC with hLeft | hRight
  · rcases Multiset.mem_map.mp hLeft with ⟨A, hA, rfl⟩
    intro hqC
    apply hq
    exact (freeVars_subset_sequentFreeVars S (Or.inl (hΓ A hA)))
      (by simpa using hqC)
  · rcases Multiset.mem_map.mp hRight with ⟨A, hA, rfl⟩
    intro hqC
    apply hq
    exact (freeVars_subset_sequentFreeVars S (Or.inr (hΔ A hA)))
      (by simpa [PaperLJ.Section2.Formula.freeVars] using hqC)

-- Lemma 8の局所版。S₀-treeの各ノードSから、対応するLJ導出Γ* ⇒ を作る。
-- 各木コンストラクタについて、子の導出をLJの規則で親の導出へ組み立てる。
theorem lemma8_node {S : LKSequent} (nodes : S0TreeNode S) (hS0 : IsS₀ S) :
    LJProof (starAntecedent S.antecedent S.succedent) none := by
  induction nodes with
  | @leaf S prime =>
      -- 葉では主式が素である。S₀性を満たす残りの可能性からLJ導出を得る。
      rcases primeLeafAlternatives S prime hS0 with hBot | hTop | ⟨p, hLeft, hRight⟩
      · apply lj_weakenToContext
          (A := PaperLJ.Section2.Formula.bot)
          (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_map.mpr
              ⟨PaperLK.Section2.Formula.bot, hBot, rfl⟩)))
        exact PaperLJ.Section2.LJ.botLeft
      · apply lj_weakenToContext
          (A := PaperLJ.Section2.Formula.neg PaperLJ.Section2.Formula.top)
          (Multiset.mem_add.mpr
            (Or.inr (Multiset.mem_map.mpr
              ⟨PaperLK.Section2.Formula.top, hTop, rfl⟩)))
        exact PaperLJ.Section2.LJ.negLeft PaperLJ.Section2.LJ.topRight
      · apply lj_weakenToContextTwo
          (A := PaperLJ.Section2.Formula.atom p)
          (B := PaperLJ.Section2.Formula.neg (PaperLJ.Section2.Formula.atom p))
          (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_map.mpr
              ⟨PaperLK.Section2.Formula.atom p, hLeft, rfl⟩)))
          (Multiset.mem_add.mpr
            (Or.inr (Multiset.mem_map.mpr
              ⟨PaperLK.Section2.Formula.atom p, hRight, rfl⟩)))
          (by intro h; cases h)
        have hNeg := PaperLJ.Section2.LJ.negLeft
          (PaperLJ.Section2.LJ.identity (PaperLJ.Section2.Formula.atom p))
        have hEq : PaperLJ.Section2.Formula.neg (.atom p) ::ₘ
            PaperLJ.Section2.Formula.atom p ::ₘ 0 =
            PaperLJ.Section2.Formula.atom p ::ₘ
            PaperLJ.Section2.Formula.neg (.atom p) ::ₘ 0 :=
          Multiset.cons_swap _ _ 0
        exact hEq ▸ hNeg
  | @line1 A Γ Δ child ih =>
      -- 否定を左辺から除いた子の証明を、そのまま親の対応する文脈へ移す。
      have hChild := ih (lemma7_line1 hS0)
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hChild
  | @line2 A Γ Δ _ child ih =>
      -- 右辺の否定をLJ左辺の二重否定に対応づけ、否定左・否定右を適用する。
      have hChild := ih (lemma7_line2 hS0)
      have hChild' : LJProof
          (PaperLK.Section2.Formula.toLJ A ::ₘ starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChild
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using
        (PaperLJ.Section2.LJ.negLeft (PaperLJ.Section2.LJ.negRight hChild'))
  | @line3 A B Γ Δ _ _ child ih =>
      -- 子ではAとBが別々に左辺にある。連言左規則を順に適用し、重複を縮約する。
      have hChild := ih (lemma7_line3 hS0)
      have hChild' : LJProof
          (PaperLK.Section2.Formula.toLJ A ::ₘ
            PaperLK.Section2.Formula.toLJ B ::ₘ starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChild
      have hFirst := PaperLJ.Section2.LJ.conjLeft1
        (A := PaperLK.Section2.Formula.toLJ A)
        (B := PaperLK.Section2.Formula.toLJ B) hChild'
      have hFirst' : LJProof
          (PaperLK.Section2.Formula.toLJ B ::ₘ
            PaperLJ.Section2.Formula.conj
              (PaperLK.Section2.Formula.toLJ A)
              (PaperLK.Section2.Formula.toLJ B) ::ₘ starAntecedent Γ Δ) none := by
        simpa [Multiset.cons_swap] using hFirst
      have hSecond :=
        PaperLJ.Section2.LJ.conjLeft2
          (A := PaperLK.Section2.Formula.toLJ B)
          (B := PaperLK.Section2.Formula.toLJ A) hFirst'
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using
        (PaperLJ.Section2.LJ.contractionLeft hSecond)
  | @line4 A B Γ Δ _ _ _ childA childB ihA ihB =>
      -- 2つの子から¬Aと¬Bの証明を作る。補助補題で連言と否定の衝突を解消する。
      have hChildA := ihA (lemma7_line4_left hS0)
      have hChildB := ihB (lemma7_line4_right hS0)
      have hChildA' : LJProof
          (PaperLJ.Section2.Formula.neg (PaperLK.Section2.Formula.toLJ A) ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChildA
      have hChildB' : LJProof
          (PaperLJ.Section2.Formula.neg (PaperLK.Section2.Formula.toLJ B) ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChildB
      have hA := PaperLJ.Section2.LJ.negRight hChildA'
      have hB := PaperLJ.Section2.LJ.negRight hChildB'
      have hConj := PaperLJ.Section2.LJ.conjRight hA hB
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using
        (PaperLJ.Section2.LJ.cut hConj
          (negConjDoubleNegConflict
            (PaperLK.Section2.Formula.toLJ A)
            (PaperLK.Section2.Formula.toLJ B)))
  | @line5 A Γ Δ q _ _ _ _ fresh child ih =>
      -- 新鮮変数qで開いた子の証明を、LJの存在左規則で親へ戻す。
      have hChild := ih (lemma7_line5 hS0)
      have hExMember : PaperLK.Section2.Formula.ex A ∈
          (⟨PaperLK.Section2.Formula.ex A ::ₘ Γ, Δ⟩ : LKSequent).antecedent := by
        simp
      have hQEx : q ∉ (PaperLK.Section2.Formula.ex A).freeVars := by
        intro hQA
        exact fresh
          ((freeVars_subset_sequentFreeVars
            ⟨PaperLK.Section2.Formula.ex A ::ₘ Γ, Δ⟩ (Or.inl hExMember)) hQA)
      have hQBody : q ∉ A.freeVars := by
        simpa [PaperLK.Section2.Formula.freeVars] using hQEx
      have hChild' : LJProof
          (PaperLJ.Section2.Formula.openBinder
              (PaperLK.Section2.Formula.toLJ A) (.atom q) ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [PaperLK.Section2.Formula.toLJ, starAntecedent,
          negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChild
      have hFreshContext :
          ∀ C ∈ starAntecedent Γ Δ, q ∉ C.freeVars := by
        intro C hC
        exact q_not_free_in_star
          ⟨PaperLK.Section2.Formula.ex A ::ₘ Γ, Δ⟩ fresh
          (by
            intro B hB
            exact Multiset.mem_cons.mpr (Or.inr hB))
          (by intro B hB; exact hB) hC
      have hQTranslated : q ∉ (PaperLK.Section2.Formula.toLJ A).freeVars := by
        simpa using hQBody
      have hEx := PaperLJ.Section2.LJ.exLeft
        (A := PaperLK.Section2.Formula.toLJ A) (q := q) hChild'
        hQTranslated hFreshContext (by
          simp [PaperLJ.Section2.rightFreeVars])
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hEx
  | @line6 A Γ Δ _ _ _ _ _ child ih =>
      -- 右辺の存在式を、定義済みの有限 witness で開いた式へ置き換える。
      -- 子の証明から、cutを使って元の否定存在式との矛盾を導く。
      have hChild := ih (lemma7_line6 hS0)
      let witness := existentialWitnessFormula
        ⟨Γ, PaperLK.Section2.Formula.ex A ::ₘ Δ⟩ A
      let openWitness := PaperLJ.Section2.Formula.openBinder
        (PaperLK.Section2.Formula.toLJ A)
        (PaperLK.Section2.Formula.toLJ witness)
      let exFormula := PaperLJ.Section2.Formula.ex
        (PaperLK.Section2.Formula.toLJ A)
      have hNegExOpen : LJProof
          (PaperLJ.Section2.Formula.neg exFormula ::ₘ openWitness ::ₘ 0) none := by
        exact PaperLJ.Section2.LJ.negLeft
          (PaperLJ.Section2.LJ.exRight (PaperLJ.Section2.LJ.identity openWitness))
      have hNegExOpen' : LJProof
          (openWitness ::ₘ PaperLJ.Section2.Formula.neg exFormula ::ₘ 0) none := by
        have hEq : PaperLJ.Section2.Formula.neg exFormula ::ₘ
            openWitness ::ₘ 0 =
            openWitness ::ₘ PaperLJ.Section2.Formula.neg exFormula ::ₘ 0 :=
          Multiset.cons_swap _ _ 0
        exact hEq ▸ hNegExOpen
      have hNegEx : LJProof
          (PaperLJ.Section2.Formula.neg exFormula ::ₘ 0)
          (some (PaperLJ.Section2.Formula.neg openWitness)) := by
        exact PaperLJ.Section2.LJ.negRight hNegExOpen'
      have hChild' : LJProof
          (PaperLJ.Section2.Formula.neg openWitness ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent,
          PaperLK.Section2.Formula.toLJ_openBinder,
          Multiset.map_cons, add_comm, add_left_comm, add_assoc, openWitness] using hChild
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section2.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc, exFormula] using
        (PaperLJ.Section2.LJ.cut hNegEx hChild')

theorem lemma8 (tree : S0Tree S) :
    LJProof (starAntecedent S.antecedent S.succedent) none :=
  -- 木全体の根がS₀であるという情報を、各ノードの帰納証明へ渡す。
  lemma8_node tree.nodes tree.rootIsTrue

end PaperSemantics.Section2.Lemma8
