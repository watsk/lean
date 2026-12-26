import SecondOrderPropositionalLogic.Section2.Lemma8

namespace PaperLJ.Section2.Formula

-- LJとLKは式を別々の型で定義しているため、証明を移すときに式も再帰的に変換する。
-- Section 2では結合子と存在量化子が両体系で同じ形なので、構成子を保つ写像でよい。
def toLK : PaperLJ.Section2.Formula → PaperLK.Section2.Formula
  | .atom n => .atom n
  | .bound n => .bound n
  | .top => .top
  | .bot => .bot
  | .conj A B => .conj (toLK A) (toLK B)
  | .neg A => .neg (toLK A)
  | .ex A => .ex (toLK A)

@[simp] theorem toLK_freeVars (A : PaperLJ.Section2.Formula) :
    (toLK A).freeVars = A.freeVars := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLK, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ih]
  | ex A ih =>
      simp [toLK, PaperLK.Section2.Formula.freeVars,
        PaperLJ.Section2.Formula.freeVars, ih]

theorem toLK_shiftBound (amount cutoff : Nat) (A : PaperLJ.Section2.Formula) :
    toLK (PaperLJ.Section2.Formula.shiftBound amount cutoff A) =
      PaperLK.Section2.Formula.shiftBound amount cutoff (toLK A) := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;>
        simp [toLK, PaperLJ.Section2.Formula.shiftBound,
          PaperLK.Section2.Formula.shiftBound, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLK, PaperLJ.Section2.Formula.shiftBound,
        PaperLK.Section2.Formula.shiftBound, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLJ.Section2.Formula.shiftBound,
        PaperLK.Section2.Formula.shiftBound, ih]
  | ex A ih =>
      simp [toLK, PaperLJ.Section2.Formula.shiftBound,
        PaperLK.Section2.Formula.shiftBound, ih]

-- 束縛変数を開く操作も変換と可換であることを示す。
-- 量化子規則をLJからLKへ写すとき、前提の式を同じ形に揃えるために使う。
theorem toLK_openAux (depth : Nat) (replacement A : PaperLJ.Section2.Formula) :
    toLK (PaperLJ.Section2.Formula.openAux depth replacement A) =
      PaperLK.Section2.Formula.openAux depth (toLK replacement) (toLK A) := by
  induction A generalizing depth with
  | atom n =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux]
  | bound n =>
      by_cases hEq : n = depth
      · simp [toLK, PaperLJ.Section2.Formula.openAux,
          PaperLK.Section2.Formula.openAux, toLK_shiftBound, hEq]
      · by_cases hLt : depth < n
        · simp [toLK, PaperLJ.Section2.Formula.openAux,
            PaperLK.Section2.Formula.openAux, hEq, hLt]
        · simp [toLK, PaperLJ.Section2.Formula.openAux,
            PaperLK.Section2.Formula.openAux, hEq, hLt]
  | top =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux]
  | bot =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux]
  | conj A B ihA ihB =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux, ih]
  | ex A ih =>
      simp [toLK, PaperLJ.Section2.Formula.openAux,
        PaperLK.Section2.Formula.openAux, ih]

@[simp] theorem toLK_openBinder (body replacement : PaperLJ.Section2.Formula) :
    toLK (PaperLJ.Section2.Formula.openBinder body replacement) =
      PaperLK.Section2.Formula.openBinder (toLK body) (toLK replacement) := by
  simp [PaperLJ.Section2.Formula.openBinder,
    PaperLK.Section2.Formula.openBinder, toLK_openAux]

@[simp] theorem toLK_toLJ (A : PaperLK.Section2.Formula) :
    PaperLJ.Section2.Formula.toLK (PaperLK.Section2.Formula.toLJ A) = A := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [PaperLK.Section2.Formula.toLJ, toLK, ihA, ihB]
  | neg A ih => simp [PaperLK.Section2.Formula.toLJ, toLK, ih]
  | ex A ih => simp [PaperLK.Section2.Formula.toLJ, toLK, ih]

@[simp] theorem toLJ_toLK (A : PaperLJ.Section2.Formula) :
    PaperLK.Section2.Formula.toLJ (toLK A) = A := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB => simp [PaperLK.Section2.Formula.toLJ, toLK, ihA, ihB]
  | neg A ih => simp [PaperLK.Section2.Formula.toLJ, toLK, ih]
  | ex A ih => simp [PaperLK.Section2.Formula.toLJ, toLK, ih]

end PaperLJ.Section2.Formula

namespace PaperSemantics.Section2.Theorem9

open PaperSemantics.Section2.LK
open PaperSemantics.Section2.Lemma8

-- 以下の略記により、証明の型を読みやすくする。
abbrev LKFormula := PaperLK.Section2.Formula
abbrev LJFormula := PaperLJ.Section2.Formula
abbrev LJProof := PaperLJ.Section2.LJ

-- LJの右辺は「空」か「式1つ」なので、LK側の多重集合へ対応づける。
def rightContext : Option LJFormula → Multiset LKFormula
  | none => 0
  | some A => PaperLJ.Section2.Formula.toLK A ::ₘ 0

-- LJ導出を規則の形で帰納し、同じ規則をLKで組み立て直す。
-- Optionの右辺をrightContextに写すことで、結論のシークエントを対応させる。
theorem lj_to_lk {Γ : Multiset LJFormula} {Δ : Option LJFormula}
    (derivation : LJProof Γ Δ) :
    PaperLK.Section2.LK
      (Γ.map PaperLJ.Section2.Formula.toLK) (rightContext Δ) := by
  induction derivation with
  | @identity A =>
      simpa [rightContext] using
        (PaperLK.Section2.LK.identity (PaperLJ.Section2.Formula.toLK A))
  | topRight =>
      exact PaperLK.Section2.LK.topRight
  | botLeft =>
      exact PaperLK.Section2.LK.botLeft
  | @conjLeft1 A B Γ Δ h ih =>
      have hPrem : PaperLK.Section2.LK
          (PaperLJ.Section2.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section2.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.conjLeft1 hPrem)
  | @conjLeft2 A B Γ Δ h ih =>
      have hPrem : PaperLK.Section2.LK
          (PaperLJ.Section2.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section2.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.conjLeft2 hPrem)
  | @conjRight A B Γ hA hB ihA ihB =>
      have hA' : PaperLK.Section2.LK
          (Γ.map PaperLJ.Section2.Formula.toLK)
          (PaperLJ.Section2.Formula.toLK A ::ₘ 0) := by
        simpa [rightContext] using ihA
      have hB' : PaperLK.Section2.LK
          (Γ.map PaperLJ.Section2.Formula.toLK)
          (PaperLJ.Section2.Formula.toLK B ::ₘ 0) := by
        simpa [rightContext] using ihB
      simpa [rightContext, PaperLJ.Section2.Formula.toLK] using
        PaperLK.Section2.LK.conjRight hA' hB'
  | @negLeft A Γ h ih =>
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.negLeft ih)
  | @negRight A Γ h ih =>
      have hPrem : PaperLK.Section2.LK
          (PaperLJ.Section2.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section2.Formula.toLK) 0 := by
        simpa [Multiset.map_cons, rightContext] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.negRight hPrem)
  | @exLeft A Γ Δ q h hA hΓ hRight ih =>
      -- 固有変数条件は式変換で自由変数集合が変わらないことから引き継げる。
      have hA' : q ∉ (PaperLJ.Section2.Formula.toLK A).freeVars := by
        simpa using hA
      have hΓ' :
          ∀ C ∈ Γ.map PaperLJ.Section2.Formula.toLK, q ∉ C.freeVars := by
        intro C hC
        rcases Multiset.mem_map.mp hC with ⟨D, hD, rfl⟩
        simpa using hΓ D hD
      have hRight' : ∀ C ∈ rightContext Δ, q ∉ C.freeVars := by
        cases Δ with
        | none => simp [rightContext]
        | some D =>
            intro C hC
            have hEq : C = PaperLJ.Section2.Formula.toLK D := by
              simpa [rightContext] using hC
            subst C
            simpa [PaperLJ.Section2.rightFreeVars] using hRight
      -- 帰納法の前提をLKの式型へ変換し、LKの∃左規則を適用する。
      have hPrem : PaperLK.Section2.LK
          (PaperLK.Section2.Formula.openBinder
              (PaperLJ.Section2.Formula.toLK A)
              (PaperLK.Section2.Formula.atom q) ::ₘ
            Γ.map PaperLJ.Section2.Formula.toLK)
          (rightContext Δ) := by
        simpa [rightContext, Multiset.map_cons,
          PaperLJ.Section2.Formula.toLK_openBinder,
          PaperLJ.Section2.Formula.toLK] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.exLeft hPrem hA' hΓ' hRight')
  | @exRight A B Γ h ih =>
      -- 右辺の存在量化子規則も、開いた本体を写してからLK側で適用する。
      have hPrem : PaperLK.Section2.LK
          (Γ.map PaperLJ.Section2.Formula.toLK)
          (PaperLK.Section2.Formula.openBinder
            (PaperLJ.Section2.Formula.toLK A)
            (PaperLJ.Section2.Formula.toLK B) ::ₘ 0) := by
        simpa [rightContext, PaperLJ.Section2.Formula.toLK_openBinder] using ih
      simpa [rightContext, PaperLJ.Section2.Formula.toLK] using
        (PaperLK.Section2.LK.exRight hPrem)
  | @weakeningLeft A Γ Δ h ih =>
      simpa [rightContext, Multiset.map_cons] using
        (PaperLK.Section2.LK.weakeningLeft ih)
  | @weakeningRight A Γ h ih =>
      simpa [rightContext] using
        (PaperLK.Section2.LK.weakeningRight ih)
  | @contractionLeft A Γ Δ h ih =>
      have hPrem : PaperLK.Section2.LK
          (PaperLJ.Section2.Formula.toLK A ::ₘ
            PaperLJ.Section2.Formula.toLK A ::ₘ
              Γ.map PaperLJ.Section2.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons] using
        (PaperLK.Section2.LK.contractionLeft hPrem)
  | @cut A Γ Γ' Δ' hA hB ihA ihB =>
      -- カットの両前提を写し、左右の多重集合を結合してLKのcutを得る。
      have hFirst : PaperLK.Section2.LK
          (Γ.map PaperLJ.Section2.Formula.toLK)
          (PaperLJ.Section2.Formula.toLK A ::ₘ 0) := by
        simpa [rightContext] using ihA
      have hSecond : PaperLK.Section2.LK
          (PaperLJ.Section2.Formula.toLK A ::ₘ
            Γ'.map PaperLJ.Section2.Formula.toLK) (rightContext Δ') := by
        simpa [Multiset.map_cons, rightContext] using ihB
      simpa [rightContext, Multiset.map_add, Multiset.map_cons,
        add_assoc, add_comm, add_left_comm] using
        (PaperLK.Section2.LK.cut hFirst hSecond)

private theorem s0Tree_emptyAntecedent_singleSuccedent {S : Sequent}
    (nodes : S0TreeNode S) (hS0 : IsS₀ S) (hEmpty : S.antecedent = 0)
    (A : LKFormula) (hSingle : S.succedent = A ::ₘ 0) :
    LJProof 0 (some (PaperLK.Section2.Formula.toLJ A)) := by
  -- 木の構造について帰納する。空の左辺・単一の右辺という条件を各子へ渡す。
  induction nodes generalizing A with
  | @leaf S prime =>
      -- 葉は素式だけからなる。妥当性により右辺は⊤でなければならない。
      have hPrimeA : IsPrimeFormula A := prime.2 A (by simpa [hSingle])
      cases A with
      | atom p =>
          have hFalse := hS0 (fun _ => false) (by simp [antecedentTrue, hEmpty])
          rcases hFalse with ⟨C, hC, hCTrue⟩
          have hEq : C = PaperLK.Section2.Formula.atom p := by
            simpa [hSingle] using hC
          subst C
          have : False := by
            simpa [evalWith] using hCTrue
          exact False.elim this
      | top =>
          simpa [PaperLK.Section2.Formula.toLJ] using
            PaperLJ.Section2.LJ.topRight
      | bot =>
          have hFalse := hS0 (fun _ => false) (by simp [antecedentTrue, hEmpty])
          rcases hFalse with ⟨C, hC, hCTrue⟩
          have hEq : C = PaperLK.Section2.Formula.bot := by
            simpa [hSingle] using hC
          subst C
          have : False := by
            simpa [evalWith] using hCTrue
          exact False.elim this
      | bound n =>
          simp [IsPrimeFormula] at hPrimeA
      | conj B C =>
          simp [IsPrimeFormula] at hPrimeA
      | neg B =>
          simp [IsPrimeFormula] at hPrimeA
      | ex B =>
          simp [IsPrimeFormula] at hPrimeA
  | @line1 B Γ Δ child ih =>
      have hFalse : PaperLK.Section2.Formula.neg B ::ₘ Γ = 0 := hEmpty
      exact False.elim (Multiset.cons_ne_zero hFalse)
  | @line2 B Γ Δ _ child ih =>
      -- 右辺の否定を左辺に移した子から、LJの否定右規則で元の式を得る。
      have hRight : PaperLK.Section2.Formula.neg B ::ₘ Δ = A ::ₘ 0 := hSingle
      have hParts : A = PaperLK.Section2.Formula.neg B ∧ Δ = 0 := by
        simpa [Multiset.cons_zero, eq_comm] using hRight.symm
      have hΓ : Γ = 0 := hEmpty
      have hByLemma8 := lemma8_node child (lemma7_line2 hS0)
      have hChild : LJProof
          (PaperLK.Section2.Formula.toLJ B ::ₘ 0) none := by
        simpa [starAntecedent, negatedSuccedent, Multiset.map_cons,
          hΓ, hParts.2] using hByLemma8
      simpa [hParts.1, PaperLK.Section2.Formula.toLJ] using
        (PaperLJ.Section2.LJ.negRight hChild)
  | @line3 B C Γ Δ _ _ child ih =>
      have hFalse : PaperLK.Section2.Formula.conj B C ::ₘ Γ = 0 := hEmpty
      exact False.elim (Multiset.cons_ne_zero hFalse)
  | @line4 B C Γ Δ _ _ _ childB childC ihB ihC =>
      -- 連言右規則は2つの子の証明を必要とするため、左右の子を別々に使う。
      have hRight : PaperLK.Section2.Formula.conj B C ::ₘ Δ = A ::ₘ 0 := hSingle
      have hParts : A = PaperLK.Section2.Formula.conj B C ∧ Δ = 0 := by
        simpa [Multiset.cons_zero, eq_comm] using hRight.symm
      have hΓ : Γ = 0 := hEmpty
      have hB := ihB (lemma7_line4_left hS0) hΓ B (by simp [hParts.2])
      have hC := ihC (lemma7_line4_right hS0) hΓ C (by simp [hParts.2])
      simpa [hParts.1, PaperLK.Section2.Formula.toLJ] using
        (PaperLJ.Section2.LJ.conjRight hB hC)
  | @line5 B Γ Δ q _ _ _ _ _ child ih =>
      have hFalse : PaperLK.Section2.Formula.ex B ::ₘ Γ = 0 := hEmpty
      exact False.elim (Multiset.cons_ne_zero hFalse)
  | @line6 B Γ Δ _ _ _ _ _ child ih =>
      -- 子で用いた有限 witness を存在右規則の証人として使う。
      have hRight : PaperLK.Section2.Formula.ex B ::ₘ Δ = A ::ₘ 0 := hSingle
      have hParts : A = PaperLK.Section2.Formula.ex B ∧ Δ = 0 := by
        simpa [Multiset.cons_zero, eq_comm] using hRight.symm
      have hΓ : Γ = 0 := hEmpty
      let witness := existentialWitnessFormula
        ⟨Γ, PaperLK.Section2.Formula.ex B ::ₘ Δ⟩ B
      have hChildSingle :
          PaperLK.Section2.Formula.openBinder B witness ::ₘ Δ =
            PaperLK.Section2.Formula.openBinder B witness ::ₘ 0 := by
        rw [hParts.2]
      have hChild := ih (lemma7_line6 hS0) hΓ
        (PaperLK.Section2.Formula.openBinder B witness) hChildSingle
      have hChildAligned : LJProof 0
          (some (PaperLJ.Section2.Formula.openBinder
            (PaperLK.Section2.Formula.toLJ B)
            (PaperLK.Section2.Formula.toLJ witness))) := by
        simpa using hChild
      have hEx := PaperLJ.Section2.LJ.exRight hChildAligned
      simpa [hParts.1, PaperLK.Section2.Formula.toLJ_openBinder,
        PaperLK.Section2.Formula.toLJ] using hEx

theorem theorem9 (A : LKFormula) (hA : WellScoped 0 A) :
    (PaperLK.Section2.LK 0 (A ::ₘ 0)) ↔
      LJProof 0 (some (PaperLK.Section2.Formula.toLJ A)) := by
  constructor
  · intro derivation
    -- LKの健全性から「空の仮定でAが常に真」というシークエントを作る。
    -- そのシークエントのS₀木を構成し、上の木からLJ導出を得る補題を使う。
    let S : Sequent := ⟨0, A ::ₘ 0⟩
    have hS0 : IsS₀ S := by
      intro v hLeft
      have hValid := PaperSemantics.Section2.LK.LK_soundness derivation v
      rcases hValid hLeft with ⟨B, hB, hBTrue⟩
      have hEq : B = A := by simpa [S] using hB
      subst B
      exact ⟨A, by simp [S], hBTrue⟩
    have hScoped : WellScopedSequent S := by
      constructor
      · intro B hB
        change B ∈ (0 : Multiset LKFormula) at hB
        simp at hB
      · intro B hB
        change B ∈ A ::ₘ 0 at hB
        rcases Multiset.mem_cons.mp hB with hEq | hNil
        · subst B
          exact hA
        · simp at hNil
    obtain ⟨tree⟩ := lemma6_construct_s0Tree S hS0 hScoped
    exact s0Tree_emptyAntecedent_singleSuccedent
      tree.nodes tree.rootIsTrue rfl A rfl
  · intro derivation
    -- LJ導出をLKへ写せば、もとの同値の逆向きが得られる。
    have hLK := lj_to_lk derivation
    simpa [rightContext] using hLK

end PaperSemantics.Section2.Theorem9
