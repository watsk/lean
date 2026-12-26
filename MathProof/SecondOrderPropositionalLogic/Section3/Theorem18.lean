import SecondOrderPropositionalLogic.Section3.Lemma17

namespace PaperLJ.Section3.Formula

-- Section 3のLJ式を、同じ構成子を持つLK式へ移す写像。
-- 導出を別体系へ移す際には、導出だけでなく各式にもこの変換を行う。
def toLK : PaperLJ.Section3.Formula → PaperLK.Section3.Formula
  | .atom n => .atom n
  | .bound n => .bound n
  | .top => .top
  | .bot => .bot
  | .conj A B => .conj (toLK A) (toLK B)
  | .neg A => .neg (toLK A)
  | .ex A => .ex (toLK A)
  | .all A => .all (toLK A)

@[simp] theorem toLK_freeVars (A : PaperLJ.Section3.Formula) :
    (toLK A).freeVars = A.freeVars := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLK, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]
  | ex A ih =>
      simp [toLK, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]
  | all A ih =>
      simp [toLK, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]

theorem toLK_shiftBound (amount cutoff : Nat) (A : PaperLJ.Section3.Formula) :
    toLK (PaperLJ.Section3.Formula.shiftBound amount cutoff A) =
      PaperLK.Section3.Formula.shiftBound amount cutoff (toLK A) := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;>
        simp [toLK, PaperLJ.Section3.Formula.shiftBound,
          PaperLK.Section3.Formula.shiftBound, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLK, PaperLJ.Section3.Formula.shiftBound,
        PaperLK.Section3.Formula.shiftBound, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLJ.Section3.Formula.shiftBound,
        PaperLK.Section3.Formula.shiftBound, ih]
  | ex A ih =>
      simp [toLK, PaperLJ.Section3.Formula.shiftBound,
        PaperLK.Section3.Formula.shiftBound, ih]
  | all A ih =>
      simp [toLK, PaperLJ.Section3.Formula.shiftBound,
        PaperLK.Section3.Formula.shiftBound, ih]

-- de Bruijn indexを使うopenAux操作もtoLKと可換である。
-- 量化子規則を移すときに、変換した前提式の形を揃えるために使う。
theorem toLK_openAux (depth : Nat) (replacement A : PaperLJ.Section3.Formula) :
    toLK (PaperLJ.Section3.Formula.openAux depth replacement A) =
      PaperLK.Section3.Formula.openAux depth (toLK replacement) (toLK A) := by
  induction A generalizing depth with
  | atom n =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux]
  | bound n =>
      by_cases hEq : n = depth
      · simp [toLK, PaperLJ.Section3.Formula.openAux,
          PaperLK.Section3.Formula.openAux, toLK_shiftBound, hEq]
      · by_cases hLt : depth < n
        · simp [toLK, PaperLJ.Section3.Formula.openAux,
            PaperLK.Section3.Formula.openAux, hEq, hLt]
        · simp [toLK, PaperLJ.Section3.Formula.openAux,
            PaperLK.Section3.Formula.openAux, hEq, hLt]
  | top =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux]
  | bot =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux]
  | conj A B ihA ihB =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux, ihA, ihB]
  | neg A ih =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux, ih]
  | ex A ih =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux, ih]
  | all A ih =>
      simp [toLK, PaperLJ.Section3.Formula.openAux,
        PaperLK.Section3.Formula.openAux, ih]

@[simp] theorem toLK_openBinder (body replacement : PaperLJ.Section3.Formula) :
    toLK (PaperLJ.Section3.Formula.openBinder body replacement) =
      PaperLK.Section3.Formula.openBinder (toLK body) (toLK replacement) := by
  simp [PaperLJ.Section3.Formula.openBinder,
    PaperLK.Section3.Formula.openBinder, toLK_openAux]

@[simp] theorem toLK_toLJ (A : PaperLK.Section3.Formula) :
    toLK (PaperLK.Section3.Formula.toLJ A) = A := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [PaperLK.Section3.Formula.toLJ, toLK, ihA, ihB]
  | neg A ih => simp [PaperLK.Section3.Formula.toLJ, toLK, ih]
  | ex A ih => simp [PaperLK.Section3.Formula.toLJ, toLK, ih]
  | all A ih => simp [PaperLK.Section3.Formula.toLJ, toLK, ih]

end PaperLJ.Section3.Formula

namespace PaperSemantics.Section3.Theorem18

open PaperSemantics.Section3.LK
open PaperSemantics.Section3.Lemma17

-- 以下の証明で繰り返し使う型を略記する。
abbrev LKFormula := PaperLK.Section3.Formula
abbrev LJFormula := PaperLJ.Section3.Formula
abbrev LJProof := PaperLJ.Section3.LJ

-- LJの右辺は空か式1つなので、LKの多重集合右辺へ埋め込む。
def rightContext : Option LJFormula → Multiset LKFormula
  | none => 0
  | some A => PaperLJ.Section3.Formula.toLK A ::ₘ 0

-- LJ導出の構造について帰納し、各推論規則をLK側の対応する規則に置き換える。
-- 帰納法の仮定ihが前提導出の変換結果になる。
theorem lj_to_lk {Γ : Multiset LJFormula} {Δ : Option LJFormula}
    (derivation : LJProof Γ Δ) :
    PaperLK.Section3.LK
      (Γ.map PaperLJ.Section3.Formula.toLK) (rightContext Δ) := by
  induction derivation with
  | @identity A =>
      simpa [rightContext] using
        (PaperLK.Section3.LK.identity (PaperLJ.Section3.Formula.toLK A))
  | topRight =>
      exact PaperLK.Section3.LK.topRight
  | botLeft =>
      exact PaperLK.Section3.LK.botLeft
  | @conjLeft1 A B Γ Δ h ih =>
      have hPrem : PaperLK.Section3.LK
          (PaperLJ.Section3.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section3.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.conjLeft1 hPrem)
  | @conjLeft2 A B Γ Δ h ih =>
      have hPrem : PaperLK.Section3.LK
          (PaperLJ.Section3.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section3.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.conjLeft2 hPrem)
  | @conjRight A B Γ hA hB ihA ihB =>
      have hA' : PaperLK.Section3.LK
          (Γ.map PaperLJ.Section3.Formula.toLK)
          (PaperLJ.Section3.Formula.toLK A ::ₘ 0) := by
        simpa [rightContext] using ihA
      have hB' : PaperLK.Section3.LK
          (Γ.map PaperLJ.Section3.Formula.toLK)
          (PaperLJ.Section3.Formula.toLK B ::ₘ 0) := by
        simpa [rightContext] using ihB
      simpa [rightContext, PaperLJ.Section3.Formula.toLK] using
        PaperLK.Section3.LK.conjRight hA' hB'
  | @negLeft A Γ h ih =>
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.negLeft ih)
  | @negRight A Γ h ih =>
      have hPrem : PaperLK.Section3.LK
          (PaperLJ.Section3.Formula.toLK A ::ₘ
            Γ.map PaperLJ.Section3.Formula.toLK) 0 := by
        simpa [Multiset.map_cons, rightContext] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.negRight hPrem)
  | @exLeft A Γ Δ q h hA hΓ hRight ih =>
      -- 固有変数qが式・左文脈・右文脈に現れない条件を、式変換後にも引き継ぐ。
      have hA' : q ∉ (PaperLJ.Section3.Formula.toLK A).freeVars := by
        simpa using hA
      have hΓ' :
          ∀ C ∈ Γ.map PaperLJ.Section3.Formula.toLK, q ∉ C.freeVars := by
        intro C hC
        rcases Multiset.mem_map.mp hC with ⟨D, hD, rfl⟩
        simpa using hΓ D hD
      have hRight' : ∀ C ∈ rightContext Δ, q ∉ C.freeVars := by
        cases Δ with
        | none => simp [rightContext]
        | some D =>
            intro C hC
            have hEq : C = PaperLJ.Section3.Formula.toLK D := by
              simpa [rightContext] using hC
            subst C
            simpa [PaperLJ.Section3.rightFreeVars, rightContext] using hRight
      have hPrem : PaperLK.Section3.LK
          (PaperLK.Section3.Formula.openBinder
              (PaperLJ.Section3.Formula.toLK A)
              (PaperLJ.Section3.Formula.toLK (.atom q)) ::ₘ
            Γ.map PaperLJ.Section3.Formula.toLK)
          (rightContext Δ) := by
        simpa [rightContext, Multiset.map_cons,
          PaperLJ.Section3.Formula.toLK_openBinder,
          PaperLJ.Section3.Formula.toLK] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.exLeft hPrem hA' hΓ' hRight')
  | @exRight A B Γ h ih =>
      -- 存在右規則では証人Bで本体を開いた前提を変換してから、LKの規則を適用する。
      have hPrem : PaperLK.Section3.LK
          (Γ.map PaperLJ.Section3.Formula.toLK)
          (PaperLK.Section3.Formula.openBinder
            (PaperLJ.Section3.Formula.toLK A)
            (PaperLJ.Section3.Formula.toLK B) ::ₘ 0) := by
        simpa [rightContext, PaperLJ.Section3.Formula.toLK_openBinder] using ih
      simpa [rightContext, PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.exRight hPrem)
  | @allLeft A B Γ Δ h ih =>
      have hPrem : PaperLK.Section3.LK
          (PaperLK.Section3.Formula.openBinder
              (PaperLJ.Section3.Formula.toLK A)
              (PaperLJ.Section3.Formula.toLK B) ::ₘ
            Γ.map PaperLJ.Section3.Formula.toLK) (rightContext Δ) := by
        simpa [rightContext, Multiset.map_cons,
          PaperLJ.Section3.Formula.toLK_openBinder,
          PaperLJ.Section3.Formula.toLK] using ih
      simpa [rightContext, Multiset.map_cons,
        PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.allLeft hPrem)
  | @allRight A Γ q h hA hΓ ih =>
      -- 全称右規則の新鮮変数条件も、toLKが自由変数を保つことから移せる。
      have hΓ' :
          ∀ C ∈ Γ.map PaperLJ.Section3.Formula.toLK, q ∉ C.freeVars := by
        intro C hC
        rcases Multiset.mem_map.mp hC with ⟨D, hD, rfl⟩
        simpa using hΓ D hD
      have hPrem : PaperLK.Section3.LK
          (Γ.map PaperLJ.Section3.Formula.toLK)
          (PaperLK.Section3.Formula.openBinder
            (PaperLJ.Section3.Formula.toLK A)
            (.atom q) ::ₘ 0) := by
        simpa [rightContext, PaperLJ.Section3.Formula.toLK_openBinder,
          PaperLJ.Section3.Formula.toLK] using ih
      simpa [rightContext, PaperLJ.Section3.Formula.toLK] using
        (PaperLK.Section3.LK.allRight hPrem (by simpa using hA) hΓ')
  | @weakeningLeft A Γ Δ h ih =>
      simpa [rightContext, Multiset.map_cons] using
        (PaperLK.Section3.LK.weakeningLeft ih)
  | @weakeningRight A Γ h ih =>
      simpa [rightContext] using
        (PaperLK.Section3.LK.weakeningRight ih)
  | @contractionLeft A Γ Δ h ih =>
      have hPrem : PaperLK.Section3.LK
          (PaperLJ.Section3.Formula.toLK A ::ₘ
            PaperLJ.Section3.Formula.toLK A ::ₘ
              Γ.map PaperLJ.Section3.Formula.toLK) (rightContext Δ) := by
        simpa [Multiset.map_cons] using ih
      simpa [rightContext, Multiset.map_cons] using
        (PaperLK.Section3.LK.contractionLeft hPrem)
  | @cut A Γ Γ' Δ' hA hB ihA ihB =>
      -- cutの左右の前提を別々に変換し、中間式AでLKのcutを適用する。
      have hFirst : PaperLK.Section3.LK
          (Γ.map PaperLJ.Section3.Formula.toLK)
          (PaperLJ.Section3.Formula.toLK A ::ₘ 0) := by
        simpa [rightContext] using ihA
      have hSecond : PaperLK.Section3.LK
          (PaperLJ.Section3.Formula.toLK A ::ₘ
            Γ'.map PaperLJ.Section3.Formula.toLK) (rightContext Δ') := by
        simpa [Multiset.map_cons, rightContext] using ihB
      simpa [rightContext, Multiset.map_add, Multiset.map_cons,
        add_assoc, add_comm, add_left_comm] using
        (PaperLK.Section3.LK.cut hFirst hSecond)

private theorem quantifierCount_openBinder_atom (A : LKFormula) (q : Nat) :
    PaperLK.Section3.Formula.quantifierCount
        (PaperLK.Section3.Formula.openBinder A (.atom q)) =
      PaperLK.Section3.Formula.quantifierCount A :=
  PaperSemantics.Section3.LK.quantifierCount_openBinder_of_noQuantifiers
    A (.atom q) trivial

-- すべての付値で真となるwell-scoped式から、対応するLJ導出を再帰的に構成する。
-- 停止性は量化子数、次に論理記号数を比べる辞書式順序で示す。
private theorem completeFormula :
    (A : LKFormula) →
    (∀ v, meaningTotal v A = true) →
    WellScoped 0 A →
    LJProof 0 (some (PaperLK.Section3.Formula.toLJ A))
  | .atom p, hValid, _ => by
      -- pを偽にする付値を選ぶと、恒真という仮定に反する。
      have hFalse := hValid (fun _ => false)
      simp [meaningTotal, evalWith] at hFalse
  | .bound n, _, hScoped => by
      cases hScoped with
      | bound hn => omega
  | .top, _, _ =>
      by
        simpa [PaperLK.Section3.Formula.toLJ] using
          (PaperLJ.Section3.LJ.topRight :
            LJProof 0 (some PaperLJ.Section3.Formula.top))
  | .bot, hValid, _ => by
      have hFalse := hValid (fun _ => false)
      simp [meaningTotal, evalWith] at hFalse
  | .conj B C, hValid, hScoped => by
      -- 恒真な連言の各部分式も恒真なので、帰納法の導出を∧右規則でまとめる。
      cases hScoped with
      | conj hBScoped hCScoped =>
          have hBValid : ∀ v, meaningTotal v B = true := by
            intro v
            have h := hValid v
            simp [meaningTotal, evalWith] at h
            exact h.1
          have hCValid : ∀ v, meaningTotal v C = true := by
            intro v
            have h := hValid v
            simp [meaningTotal, evalWith] at h
            exact h.2
          exact PaperLJ.Section3.LJ.conjRight
            (completeFormula B hBValid hBScoped)
            (completeFormula C hCValid hCScoped)
  | .neg B, hValid, hScoped => by
      -- ¬Bが恒真ならBが真になる付値はない。Bを左辺に置いたS₀-treeを作り、
      -- Lemma 17でその木をLJ導出へ変換してから否定右規則を適用する。
      cases hScoped with
      | neg hBScoped =>
          let S : Sequent := ⟨B ::ₘ 0, 0⟩
          have hS0 : IsS₀ S := by
            intro v hLeft
            have hBTrue : meaningTotal v B = true := by
              exact hLeft B (by simp [S])
            have hBFalse : evalWith v (fun _ => false) B = false := by
              simpa [meaningTotal, evalWith] using hValid v
            change evalWith v (fun _ => false) B = true at hBTrue
            rw [hBFalse] at hBTrue
            cases hBTrue
          have hTreeScoped : WellScopedSequent S := by
            constructor
            · intro D hD
              change D ∈ B ::ₘ 0 at hD
              simp only [Multiset.mem_cons] at hD
              rcases hD with hEq | hD
              · subst D
                exact hBScoped
              · simp at hD
            · intro D hD
              change D ∈ (0 : Multiset LKFormula) at hD
              simp at hD
          obtain ⟨tree⟩ := lemma15_construct_s0Tree S hS0 hTreeScoped
          have hNegated := PaperSemantics.Section3.Lemma17.lemma17
            tree hTreeScoped
          have hChild : LJProof
              (PaperLK.Section3.Formula.toLJ B ::ₘ 0) none := by
            simpa [S, starAntecedent, negatedSuccedent,
              PaperLK.Section3.Formula.toLJ,
              Multiset.map_cons] using hNegated
          simpa [PaperLK.Section3.Formula.toLJ] using
            (PaperLJ.Section3.LJ.negRight hChild)
  | .ex B, hValid, hScoped => by
      -- 存在式からLemma 16の6行目で証人式Eを右辺に持つS₀-sequentを得る。
      -- Eを帰納法で証明し、その証明を存在右規則で元の式に戻す。
      cases hScoped with
      | ex hBScoped =>
          let S : Sequent := ⟨0, .ex B ::ₘ 0⟩
          have hS0 : IsS₀ S := by
            intro v _
            exact ⟨.ex B, by simp [S],
              by simpa [S, meaningTotal] using hValid v⟩
          have hChildS0 : IsS₀
              ⟨0, line6ExistentialFormula 0 0 0 B ::ₘ 0⟩ :=
            PaperSemantics.Section3.LK.lemma16_line6 hS0
              (n := 0) (Γ := 0) (Δ := 0) (A := B) (by
                simpa [PaperLK.Section3.Formula.wrapAll] using
                  (WellScoped.ex hBScoped))
          let E := line6ExistentialFormula 0 0 0 B
          have hEValid : ∀ v, meaningTotal v E = true := by
            intro v
            obtain ⟨D, hD, hDTrue⟩ := hChildS0 v (by simp [antecedentTrue])
            have hEq : D = E := by simpa [E] using hD
            simpa [E, hEq, meaningTotal] using hDTrue
          have hEScoped : WellScoped 0 E := by
            simpa [E] using
              (line6ExistentialFormula_wellScoped 0 0 0 B
                (by simpa [PaperLK.Section3.Formula.wrapAll] using
                  (WellScoped.ex hBScoped)))
          have hBody := completeFormula E hEValid hEScoped
          have hOpenEq : E =
              PaperLK.Section3.Formula.openBinder B
                (existentialWitnessFormula S B) := by
            simp [E, line6ExistentialFormula, S,
              PaperLK.Section3.Formula.wrapAll,
              PaperLK.Section3.Formula.openAllPrefix,
              PaperLK.Section3.Formula.freshVars,
              PaperLK.Section3.Formula.renameFreshVariablesToBound,
              PaperLK.Section3.Formula.renameFreshVarsToBound]
          have hOpenProof : LJProof 0
              (some (PaperLJ.Section3.Formula.openBinder
                (PaperLK.Section3.Formula.toLJ B)
                (PaperLK.Section3.Formula.toLJ
                  (existentialWitnessFormula S B)))) := by
            simpa [hOpenEq, PaperLK.Section3.Formula.toLJ_openBinder] using hBody
          simpa [PaperLK.Section3.Formula.toLJ] using
            (PaperLJ.Section3.LJ.exRight hOpenProof)
  | .all B, hValid, hScoped => by
      -- Bを新鮮な自由変数qで開く。開いた式のLJ導出を作り、
      -- qの固有変数条件を満たす全称右規則で全称量化子を導入する。
      cases hScoped with
      | all hBScoped =>
          let q := B.freeVars.toList.foldl max 0 + 1
          have hFresh : q ∉ B.freeVars := by
            apply PaperSemantics.Section3.LK.freshVars_not_mem 1 B.freeVars q
            simp [q, PaperLK.Section3.Formula.freshVars]
          have hOpenScoped : WellScoped 0
              (PaperLK.Section3.Formula.openBinder B (.atom q)) :=
            PaperSemantics.Section3.LK.openBinder_wellScoped hBScoped .atom
          have hOpenValid : ∀ v, meaningTotal v
              (PaperLK.Section3.Formula.openBinder B (.atom q)) = true := by
            intro v
            exact PaperSemantics.Section3.LK.meaningTotal_all_openBinder
              v B (.atom q) (hValid v)
          have hBody := completeFormula
            (PaperLK.Section3.Formula.openBinder B (.atom q))
            hOpenValid hOpenScoped
          have hBody' : LJProof 0
              (some (PaperLJ.Section3.Formula.openBinder
                (PaperLK.Section3.Formula.toLJ B) (.atom q))) := by
            simpa [PaperLK.Section3.Formula.toLJ_openBinder,
              PaperLK.Section3.Formula.toLJ] using hBody
          have hAllRight := PaperLJ.Section3.LJ.allRight
            (A := PaperLK.Section3.Formula.toLJ B) (q := q)
            hBody' (by simpa using hFresh)
            (by intro D hD; simp at hD)
          simpa [PaperLK.Section3.Formula.toLJ] using hAllRight
termination_by A _hValid _hScoped =>
  -- 構造的な部分式でない証人式への再帰も扱えるよう、明示的な停止尺度を指定する。
  (PaperLK.Section3.Formula.quantifierCount A,
    PaperLK.Section3.Formula.logicalSymbolCount A)
decreasing_by
  all_goals
    simp_wf
    simp [PaperLK.Section3.Formula.quantifierCount,
      PaperLK.Section3.Formula.logicalSymbolCount,
      PaperSemantics.Section3.LK.line6ExistentialFormula_quantifierCount,
      quantifierCount_openBinder_atom]
    omega

theorem theorem18 (A : LKFormula) (hA : WellScoped 0 A) :
    (PaperLK.Section3.LK 0 (A ::ₘ 0)) ↔
      LJProof 0 (some (PaperLK.Section3.Formula.toLJ A)) := by
  constructor
  · intro derivation
    -- LKの健全性からAが全付値で真と分かるので、完全性構成関数を適用する。
    have hValid : ∀ v, meaningTotal v A = true := by
      intro v
      have hSound := PaperSemantics.Section3.LK.LK_soundness derivation v
      have hLeft : antecedentTrue v (0 : Multiset LKFormula) := by
        simp [antecedentTrue]
      obtain ⟨B, hB, hBTrue⟩ := hSound hLeft
      have hEq : B = A := by simpa using hB
      simpa [hEq, meaningTotal] using hBTrue
    exact completeFormula A hValid hA
  · intro derivation
    -- 逆方向はLJ導出をLK導出へ写す変換で示す。
    have hLK := lj_to_lk derivation
    simpa [rightContext] using hLK

end PaperSemantics.Section3.Theorem18
