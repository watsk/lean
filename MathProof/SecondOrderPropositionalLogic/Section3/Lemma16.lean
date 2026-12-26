import SecondOrderPropositionalLogic.Section3.Lemma15
import SecondOrderPropositionalLogic.Section3.Lemma12

namespace PaperSemantics.Section3.LK

open PaperLK.Section3

-- 全称式が真なら、束縛変数を真偽どちらかに割り当てて開いた本体も真。
-- Bool値の評価では、全称量化子はtrue/false両方の評価の論理積として定義されている。
theorem meaningTotal_all_openBinder (v : Valuation) (A R : Formula)
    (hAll : meaningTotal v (.all A) = true) :
    meaningTotal v (Formula.openBinder A R) = true := by
  have ⟨hTop, hBot⟩ := meaningTotal_all_cases v A hAll
  cases hR : meaningTotal v R with
  | false =>
      have hEq : meaningTotal v R = meaningTotal v .bot := by
        simpa [meaningTotal, evalWith] using hR
      rw [meaningTotal_openBinder_congr v A R .bot hEq]
      exact hBot
  | true =>
      have hEq : meaningTotal v R = meaningTotal v .top := by
        simpa [meaningTotal, evalWith] using hR
      rw [meaningTotal_openBinder_congr v A R .top hEq]
      exact hTop

-- n個の全称量化子に覆われている形を、帰納的な述語として記録する。
inductive HasUniversalPrefix : Nat → Formula → Prop where
  | zero (A : Formula) : HasUniversalPrefix 0 A
  | succ {n : Nat} {A : Formula} :
      HasUniversalPrefix n A → HasUniversalPrefix (n + 1) (.all A)

theorem hasUniversalPrefix_wrapAll (n : Nat) (A : Formula) :
    HasUniversalPrefix n (Formula.wrapAll n A) := by
  induction n with
  | zero => exact .zero A
  | succ n ih =>
      simpa [Formula.wrapAll] using (HasUniversalPrefix.succ ih)

theorem openAux_preserves_universalPrefix {n : Nat} {A R : Formula}
    (depth : Nat) (h : HasUniversalPrefix n A) :
    HasUniversalPrefix n (Formula.openAux depth R A) := by
  induction h generalizing depth R with
  | zero A => exact .zero _
  | succ h ih =>
      simp only [Formula.openAux]
      exact .succ (ih (depth + 1))

theorem openBinder_preserves_universalPrefix {n : Nat} {A R : Formula}
    (h : HasUniversalPrefix n A) :
    HasUniversalPrefix n (Formula.openBinder A R) := by
  simpa [Formula.openBinder] using openAux_preserves_universalPrefix 0 h

theorem evalWith_openAllPrefix_true (v : Valuation) (n : Nat)
    (qs : List Nat) (A : Formula) (hLen : qs.length = n)
    (hPrefix : HasUniversalPrefix n A)
    (hEval : evalWith v (fun _ => false) A = true) :
    evalWith v (fun _ => false) (Formula.openAllPrefix qs A) = true := by
  -- prefixの長さnで帰納する。各段階で先頭の全称量化子をqに割り当てて開く。
  induction n generalizing qs A with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      simpa [Formula.openAllPrefix] using hEval
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          cases hPrefix with
          | succ hBody =>
              rename_i body
              have hOpen : evalWith v (fun _ => false)
                  (Formula.openBinder body (.atom q)) = true := by
                exact meaningTotal_all_openBinder v body (.atom q) (by
                  simpa [meaningTotal] using hEval)
              have hOpenedPrefix :
                  HasUniversalPrefix n (Formula.openBinder body (.atom q)) :=
                openBinder_preserves_universalPrefix hBody
              simpa [Formula.openAllPrefix] using
                ih qs (Formula.openBinder body (.atom q)) hTail hOpenedPrefix hOpen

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

theorem openAllPrefix_wrapAll_neg_shape (n : Nat) (qs : List Nat)
    (A : Formula) (hLen : qs.length = n) :
    ∃ B, Formula.openAllPrefix qs (Formula.wrapAll n (.neg A)) = .neg B := by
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
          obtain ⟨B, hOpen⟩ := openBinder_wrapAll_neg_shape n q A
          obtain ⟨C, hTailOpen⟩ := ih qs B hTail
          refine ⟨C, ?_⟩
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [hOpen, hTailOpen]

theorem evalWith_wrapAll_conj (v : Valuation) (boundEnv : Nat → Bool)
    (n : Nat) (A B : Formula) :
    evalWith v boundEnv (Formula.wrapAll n (.conj A B)) =
      (evalWith v boundEnv (Formula.wrapAll n A) &&
        evalWith v boundEnv (Formula.wrapAll n B)) := by
  induction n generalizing boundEnv with
  | zero => simp [Formula.wrapAll, evalWith]
  | succ n ih =>
      simp only [Formula.wrapAll, evalWith]
      rw [ih (fun k => if k = 0 then true else boundEnv (k - 1))]
      rw [ih (fun k => if k = 0 then false else boundEnv (k - 1))]
      cases evalWith v
          (fun k => if k = 0 then true else boundEnv (k - 1))
          (Formula.wrapAll n A) <;>
        cases evalWith v
          (fun k => if k = 0 then false else boundEnv (k - 1))
          (Formula.wrapAll n A) <;>
        cases evalWith v
          (fun k => if k = 0 then true else boundEnv (k - 1))
          (Formula.wrapAll n B) <;>
        cases evalWith v
          (fun k => if k = 0 then false else boundEnv (k - 1))
          (Formula.wrapAll n B) <;>
        decide

-- bitsに格納した真偽値を、de Bruijn環境の先頭から順に割り当てた環境を作る。
def binderEnv : List Bool → (Nat → Bool) → Nat → Bool
  | [], boundEnv => boundEnv
  | b :: bits, boundEnv =>
      binderEnv bits (fun n => if n = 0 then b else boundEnv (n - 1))

theorem evalWith_wrapAll_true_iff_assignments (v : Valuation)
    (boundEnv : Nat → Bool) (n : Nat) (A : Formula) :
    evalWith v boundEnv (Formula.wrapAll n A) = true ↔
      ∀ bits, bits.length = n →
        evalWith v (binderEnv bits boundEnv) A = true := by
  -- n個の全称量化子が真であることと、長さnの全割当てで本体が真であることの同値。
  induction n generalizing boundEnv A with
  | zero =>
      constructor
      · intro h bits hlen
        have hbits : bits = [] :=
          List.eq_nil_iff_length_eq_zero.mpr (by simpa using hlen)
        subst bits
        simpa [Formula.wrapAll, binderEnv] using h
      · intro h
        simpa [Formula.wrapAll, binderEnv] using h [] rfl
  | succ n ih =>
      simp only [Formula.wrapAll, evalWith, Bool.and_eq_true]
      constructor
      · rintro ⟨hTrue, hFalse⟩ bits hlen
        cases bits with
        | nil => simp at hlen
        | cons b bits =>
            have hTail : bits.length = n := by
              simp only [List.length_cons] at hlen
              omega
            cases b
            · exact (ih (fun k => if k = 0 then false else boundEnv (k - 1)) A).mp
                hFalse bits hTail
            · exact (ih (fun k => if k = 0 then true else boundEnv (k - 1)) A).mp
                hTrue bits hTail
      · intro h
        constructor
        · apply (ih (fun k => if k = 0 then true else boundEnv (k - 1)) A).mpr
          intro bits hbits
          exact h (true :: bits) (by simp [hbits])
        · apply (ih (fun k => if k = 0 then false else boundEnv (k - 1)) A).mpr
          intro bits hbits
          exact h (false :: bits) (by simp [hbits])

theorem openAux_wrapAll (depth n : Nat) (R A : Formula) :
    Formula.openAux depth R (Formula.wrapAll n A) =
      Formula.wrapAll n (Formula.openAux (depth + n) R A) := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih =>
      simpa [Formula.wrapAll, Formula.openAux, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        congrArg Formula.all (ih (depth + 1))

theorem openBinder_wrapAll (n : Nat) (A R : Formula) :
    Formula.openBinder (Formula.wrapAll n A) R =
      Formula.wrapAll n (Formula.openAux n R A) := by
  simpa [Formula.openBinder] using openAux_wrapAll 0 n R A

private theorem openBinder_wrapAll_ex_shape (n q : Nat) (A : Formula) :
    Formula.openBinder (Formula.wrapAll n (.ex A)) (.atom q) =
      Formula.wrapAll n (.ex (Formula.openAux (n + 1) (.atom q) A)) := by
  rw [openBinder_wrapAll]
  simp [Formula.openAux, Formula.wrapAll]

theorem openAllPrefix_wrapAll_ex_shape (n : Nat) (qs : List Nat)
    (A : Formula) (hLen : qs.length = n) :
    ∃ Aplus, Formula.openAllPrefix qs (Formula.wrapAll n (.ex A)) = .ex Aplus := by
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
          obtain ⟨Aplus, hTailShape⟩ :=
            ih qs (Formula.openAux (n + 1) (.atom q) A) hTail
          refine ⟨Aplus, ?_⟩
          simp only [Formula.openAllPrefix, Formula.wrapAll]
          rw [openBinder_wrapAll_ex_shape, hTailShape]

-- qsの自由変数を、全称prefixの束縛環境として評価する環境へ変換する。
def prefixEvalEnv (qs : List Nat) (v : Valuation) (boundEnv : Nat → Bool) :
    Nat → Bool :=
  match qs with
  | [] => boundEnv
  | q :: qs =>
      openEvalEnv v (prefixEvalEnv qs v boundEnv) qs.length (.atom q)

theorem binderEnv_ge (bits : List Bool) (env : Nat → Bool)
    {i : Nat} (hi : bits.length ≤ i) :
    binderEnv bits env i = env (i - bits.length) := by
  induction bits generalizing i env with
  | nil => simp [binderEnv]
  | cons b bits ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [List.length_cons] at hi
          have hi' : bits.length ≤ i := by omega
          have h := ih (fun n => if n = 0 then b else env (n - 1))
            (i := i + 1) (by omega)
          have hIndex : i + 1 - bits.length - 1 = i - bits.length := by omega
          have hNonzero : i + 1 - bits.length ≠ 0 := by omega
          simpa [binderEnv, hIndex, hNonzero] using h

theorem binderEnv_lt (bits : List Bool) (env₁ env₂ : Nat → Bool)
    {i : Nat} (hi : i < bits.length) :
    binderEnv bits env₁ i = binderEnv bits env₂ i := by
  induction bits generalizing i env₁ env₂ with
  | nil => simp at hi
  | cons b bits ih =>
      simp only [List.length_cons] at hi
      by_cases hlt : i < bits.length
      · change binderEnv bits
          (fun n => if n = 0 then b else env₁ (n - 1)) i =
        binderEnv bits
          (fun n => if n = 0 then b else env₂ (n - 1)) i
        exact ih _ _ hlt
      · have heq : i = bits.length := by omega
        subst i
        change binderEnv bits
            (fun n => if n = 0 then b else env₁ (n - 1)) bits.length =
          binderEnv bits
            (fun n => if n = 0 then b else env₂ (n - 1)) bits.length
        rw [binderEnv_ge bits (fun n => if n = 0 then b else env₁ (n - 1))
            (i := bits.length) (Nat.le_refl _)]
        rw [binderEnv_ge bits (fun n => if n = 0 then b else env₂ (n - 1))
            (i := bits.length) (Nat.le_refl _)]
        simp

theorem openEvalEnv_atom (v : Valuation) (boundEnv : Nat → Bool)
    (depth q : Nat) :
    openEvalEnv v boundEnv depth (.atom q) =
      fun n => if n < depth then boundEnv n
        else if n = depth then v q else boundEnv (n - 1) := by
  funext n
  simp [openEvalEnv, evalWith, dropBoundEnv]

theorem prefixEvalEnv_congr (qs : List Nat) (v w : Valuation)
    (boundEnv : Nat → Bool)
    (h : ∀ q ∈ qs, v q = w q) :
    prefixEvalEnv qs v boundEnv = prefixEvalEnv qs w boundEnv := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      have hq : v q = w q := h q (by simp)
      have hTail : ∀ r ∈ qs, v r = w r := by
        intro r hr
        exact h r (by simp [hr])
      rw [prefixEvalEnv, prefixEvalEnv, ih hTail]
      rw [openEvalEnv_atom, openEvalEnv_atom, hq]

-- 付値vをqsに沿ってbitsの真偽値で更新する。リストの長さは後で一致を仮定する。
def updateVarsByBits : List Nat → List Bool → Valuation → Valuation
  | [], _, v => v
  | _ :: _, [], v => v
  | q :: qs, b :: bits, v => updateValuation (updateVarsByBits qs bits v) q b

theorem prefixEvalEnv_updateVarsByBits (qs : List Nat) (bits : List Bool)
    (v : Valuation) (boundEnv : Nat → Bool)
    (hLen : qs.length = bits.length) (hNodup : qs.Nodup) :
    prefixEvalEnv qs (updateVarsByBits qs bits v) boundEnv =
      binderEnv bits boundEnv := by
  induction qs generalizing bits v boundEnv with
  | nil =>
      cases bits with
      | nil => rfl
      | cons b bits => simp at hLen
  | cons q qs ih =>
      cases bits with
      | nil => simp at hLen
      | cons b bits =>
          have hTailLen : qs.length = bits.length := by
            simp only [List.length_cons] at hLen
            omega
          have hqNotMem : q ∉ qs := (List.nodup_cons.mp hNodup).1
          let tailVal := updateVarsByBits qs bits v
          let allVal := updateValuation tailVal q b
          have hAgree : ∀ r ∈ qs, allVal r = tailVal r := by
            intro r hr
            have hrq : r ≠ q := by
              intro heq
              subst r
              exact hqNotMem hr
            simp [allVal, updateValuation, hrq]
          have hInner' :
              prefixEvalEnv qs allVal boundEnv =
                binderEnv bits boundEnv := by
            rw [prefixEvalEnv_congr qs allVal tailVal boundEnv hAgree]
            exact ih bits v boundEnv hTailLen
              (List.nodup_cons.mp hNodup).2
          change openEvalEnv allVal (prefixEvalEnv qs allVal boundEnv)
            qs.length (.atom q) = binderEnv (b :: bits) boundEnv
          rw [openEvalEnv_atom, hInner']
          have hAtQ : allVal q = b := by
            simp [allVal, updateValuation]
          funext i
          by_cases hi : i < qs.length
          · have hRight := binderEnv_lt bits
              boundEnv (fun k => if k = 0 then b else boundEnv (k - 1))
              (i := i) (by omega)
            have hTarget :
                binderEnv (b :: bits) boundEnv i =
                  binderEnv bits (fun k => if k = 0 then b else boundEnv (k - 1)) i := rfl
            rw [hTarget, hRight]
            simp [hi]
          · by_cases heq : i = qs.length
            · subst i
              have hAt : binderEnv bits
                  (fun k => if k = 0 then b else boundEnv (k - 1)) bits.length = b := by
                rw [binderEnv_ge bits
                  (fun k => if k = 0 then b else boundEnv (k - 1))
                  (i := bits.length) (Nat.le_refl _)]
                simp
              simp [hAtQ, hAt, binderEnv, hTailLen]
            · have hgt : qs.length < i := by omega
              have hRight := binderEnv_ge bits
                (fun k => if k = 0 then b else boundEnv (k - 1))
                (i := i) (by omega)
              have hInnerEnv := binderEnv_ge bits boundEnv
                (i := i - 1) (by omega)
              have hTarget : binderEnv (b :: bits) boundEnv i =
                  binderEnv bits
                    (fun k => if k = 0 then b else boundEnv (k - 1)) i := rfl
              rw [hTarget, hRight, hInnerEnv]
              have hFalse : ¬ i < bits.length := by omega
              have hNonzero : i - bits.length ≠ 0 := by omega
              have hNeBits : i ≠ bits.length := by omega
              have hIndex : i - 1 - bits.length = i - bits.length - 1 := by omega
              simp [hi, hFalse, hNonzero, hNeBits, hIndex, hTailLen]

theorem evalWith_openAllPrefix (v : Valuation) (boundEnv : Nat → Bool)
    (n : Nat) (qs : List Nat) (A : Formula) (hLen : qs.length = n) :
    evalWith v boundEnv (Formula.openAllPrefix qs (Formula.wrapAll n A)) =
      evalWith v (prefixEvalEnv qs v boundEnv) A := by
  induction n generalizing qs A boundEnv with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      simp [Formula.openAllPrefix, Formula.wrapAll, prefixEvalEnv]
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by
            simp only [List.length_cons] at hLen
            omega
          simp only [Formula.wrapAll, Formula.openAllPrefix]
          rw [openBinder_wrapAll]
          rw [ih boundEnv qs (Formula.openAux n (.atom q) A) hTail]
          rw [evalWith_openAux]
          simp [prefixEvalEnv, hTail]

-- 以降は有限変数集合に基づく付値パターンを扱う補題。
private theorem foldl_max_ge (xs : List Nat) (initial : Nat) :
    initial ≤ xs.foldl max initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left _ _) (ih (max initial a))

private theorem list_mem_le_foldl_max (xs : List Nat) (p : Nat)
    (hp : p ∈ xs) (initial : Nat) :
    p ≤ xs.foldl max initial := by
  induction xs generalizing initial with
  | nil => simp at hp
  | cons a xs ih =>
      simp only [List.mem_cons] at hp
      simp only [List.foldl_cons]
      rcases hp with rfl | hp
      · exact le_trans (Nat.le_max_right _ _) (foldl_max_ge xs _)
      · exact ih hp _

theorem freshVars_not_mem (n : Nat) (used : Finset Nat) :
    ∀ q ∈ Formula.freshVars n used, q ∉ used := by
  induction n generalizing used with
  | zero => simp [Formula.freshVars]
  | succ n ih =>
      intro q hq
      simp only [Formula.freshVars, List.mem_cons] at hq
      rcases hq with rfl | hq
      · intro hqUsed
        have hle := list_mem_le_foldl_max used.toList _
          (Finset.mem_toList.mpr hqUsed) 0
        omega
      · intro hqUsed
        exact ih (insert (used.toList.foldl max 0 + 1) used) q hq
          (Finset.mem_insert.mpr (Or.inr hqUsed))

theorem freshVars_nodup (n : Nat) (used : Finset Nat) :
    (Formula.freshVars n used).Nodup := by
  induction n generalizing used with
  | zero => simp [Formula.freshVars]
  | succ n ih =>
      let q := used.toList.foldl max 0 + 1
      simp only [Formula.freshVars, List.nodup_cons]
      constructor
      · intro hq
        have hNotMem := freshVars_not_mem n (insert q used) q hq
        exact hNotMem (Finset.mem_insert_self _ _)
      · exact ih (insert q used)

theorem bigConjunction_true_iff (v : Valuation) (formulas : List Formula) :
    evalWith v (fun _ => false) (bigConjunction formulas) = true ↔
      ∀ A ∈ formulas, evalWith v (fun _ => false) A = true := by
  -- bigConjunctionの定義に沿ってリスト長で帰納する。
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
  -- 連言が偽になるのは、構成要素の少なくとも1つが偽になる場合に限る。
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
  -- bigDisjunctionは∨を使わず否定・連言で符号化してあるため、
  -- 上のbigConjunction_false_iffを使って「ある要素が真」と同値にする。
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

theorem evalWith_congr_freeVars (v w : Valuation) (boundEnv : Nat → Bool)
    (A : Formula) (h : ∀ p ∈ A.freeVars, v p = w p) :
    evalWith v boundEnv A = evalWith w boundEnv A := by
  -- Aに自由変数として現れる場所でvとwが一致すれば、Aの評価値も一致する。
  -- 式Aの構造について帰納し、量化子の下では束縛環境をそのまま保つ。
  induction A generalizing boundEnv with
  | atom n => exact h n (by simp [Formula.freeVars])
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
  | all A ih =>
      simp only [Formula.freeVars] at h
      simp only [evalWith, ih (fun n => if n = 0 then true else boundEnv (n - 1)) h,
        ih (fun n => if n = 0 then false else boundEnv (n - 1)) h]

theorem evalWith_congr_boundEnv {depth : Nat} {A : Formula}
    (hA : WellScoped depth A) (v : Valuation) (env₁ env₂ : Nat → Bool)
    (hEnv : ∀ i, i < depth → env₁ i = env₂ i) :
    evalWith v env₁ A = evalWith v env₂ A := by
  -- depthより小さいbound indexだけ環境が一致すれば、深さdepthの式の評価は一致する。
  -- WellScopedが参照可能なindexを制限していることが要点。
  induction A generalizing depth env₁ env₂ with
  | atom => rfl
  | bound n =>
      cases hA with
      | bound h => exact hEnv n h
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          simp only [evalWith]
          rw [ihA hA env₁ env₂ hEnv, ihB hB env₁ env₂ hEnv]
  | neg A ih =>
      cases hA with
      | neg hA =>
          simp only [evalWith]
          rw [ih hA env₁ env₂ hEnv]
  | ex A ih =>
      cases hA with
      | ex hBody =>
          simp only [evalWith]
          congr 1
          · apply ih hBody
            intro i hi
            by_cases hZero : i = 0
            · simp [hZero]
            · have hIndex : i - 1 < depth := by omega
              simp [hZero]
              exact hEnv (i - 1) hIndex
          · apply ih hBody
            intro i hi
            by_cases hZero : i = 0
            · simp [hZero]
            · have hIndex : i - 1 < depth := by omega
              simp [hZero]
              exact hEnv (i - 1) hIndex
  | all A ih =>
      cases hA with
      | all hBody =>
          simp only [evalWith]
          congr 1
          · apply ih hBody
            intro i hi
            by_cases hZero : i = 0
            · simp [hZero]
            · have hIndex : i - 1 < depth := by omega
              simp [hZero]
              exact hEnv (i - 1) hIndex
          · apply ih hBody
            intro i hi
            by_cases hZero : i = 0
            · simp [hZero]
            · have hIndex : i - 1 < depth := by omega
              simp [hZero]
              exact hEnv (i - 1) hIndex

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

private noncomputable def trueVariablesOn (S : Sequent) (v : Valuation) :
    Finset Nat :=
  (sequentFreeVars S).filter fun p => v p = true

theorem patternValuation_agrees (S : Sequent) (v : Valuation) :
    ∀ p ∈ sequentFreeVars S,
      patternValuation (trueVariablesOn S v) p = v p := by
  intro p hp
  cases hv : v p <;>
    simp [patternValuation, trueVariablesOn, Finset.mem_filter, hp, hv]

theorem valuationPatternFormula_eval_true (v : Valuation)
    (variableNames : List Nat) (trueVars : Finset Nat)
    (h : ∀ p ∈ variableNames,
      v p = if p ∈ trueVars then true else false) :
    evalWith v (fun _ => false)
      (valuationPatternFormula variableNames trueVars) = true := by
  -- 指定変数ごとのリテラルが真であることから、それらの連言全体も真と示す。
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
    (hEval : evalWith v (fun _ => false)
      (valuationPatternFormula variableNames trueVars) = true) :
    ∀ p ∈ variableNames,
      v p = if p ∈ trueVars then true else false := by
  -- 逆向き。パターン式が真なら、含まれる各リテラルから各変数の値が決まる。
  have hall := (bigConjunction_true_iff v _).mp hEval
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

-- 存在証人式が真なら、それを構成した付値パターンで開いた本体も真になる。
theorem existentialWitness_true_implies_top_true (S : Sequent) (A : Formula)
    (hMain : Formula.ex A ∈ S.succedent) (v : Valuation)
    (h : evalWith v (fun _ => false) (existentialWitnessFormula S A) = true) :
    evalWith v (fun _ => false) (Formula.openBinder A .top) = true := by
  classical
  unfold existentialWitnessFormula at h
  dsimp only at h
  obtain ⟨term, hPattern, hTermTrue⟩ := (bigDisjunction_true_iff v _).mp h
  obtain ⟨patternVars, _, hCodeEq⟩ := List.mem_map.mp hPattern
  by_cases hTop :
      evalWith (patternValuation patternVars) (fun _ => false)
        (Formula.openBinder A .top) = true
  · have hPatternEval : evalWith v (fun _ => false)
        (valuationPatternFormula (sequentFreeVars S).toList patternVars) = true := by
      rw [← hCodeEq] at hTermTrue
      simpa [hTop] using hTermTrue
    have hAllAgree : ∀ p ∈ sequentFreeVars S,
        v p = patternValuation patternVars p := by
      intro p hp
      have hMatch := valuationPatternFormula_eval_true_implies_agree v
        (sequentFreeVars S).toList patternVars hPatternEval p
        (Finset.mem_toList.mpr hp)
      simpa [patternValuation] using hMatch
    have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
      Finset.Subset.trans (freeVars_openBinder_top_subset A)
        (freeVars_subset_sequentFreeVars S (A := .ex A) (Or.inr hMain))
    have hEval := evalWith_congr_freeVars v (patternValuation patternVars)
      (fun _ => false) (Formula.openBinder A .top)
      (fun p hp => hAllAgree p (hSupport hp))
    rw [hEval]
    exact hTop
  · rw [← hCodeEq] at hTermTrue
    simp [hTop, evalWith] at hTermTrue

theorem existentialWitness_true_of_residual (S : Sequent) (A : Formula)
    (hMain : Formula.ex A ∈ S.succedent) (v : Valuation)
    (hLeft : antecedentTrue v S.antecedent)
    (hRight : succedentFalse v (removeOneFormula S.succedent (.ex A)))
    (hTop : evalWith v (fun _ => false) (Formula.openBinder A .top) = true) :
    evalWith v (fun _ => false) (existentialWitnessFormula S A) = true := by
  classical
  -- vと同じsequentFreeVars上の値を持つ有限パターンを選び、列挙された証人式へ戻す。
  let trueVars := trueVariablesOn S v
  have hEquiv : valuationEquivalent S v (patternValuation trueVars) := by
    intro p hp
    exact (patternValuation_agrees S v p hp).symm
  have hClassEq := valuationClass_eq_of_equivalent S v
    (patternValuation trueVars) hEquiv
  have hResidual : valuationClass S v ∈ rightResidualValuations S (.ex A) :=
    ⟨v, rfl, hLeft, hRight⟩
  have hPatternResidual :
      valuationClass S (patternValuation trueVars) ∈ rightResidualValuations S (.ex A) := by
    rw [← hClassEq]
    exact hResidual
  have hVarsSubset : trueVars ⊆ sequentFreeVars S := Finset.filter_subset _ _
  have hPatternList : trueVars ∈ (sequentFreeVars S).powerset.toList := by
    apply Finset.mem_toList.mpr
    exact Finset.mem_powerset.mpr hVarsSubset
  have hFiltered :
      trueVars ∈ ((sequentFreeVars S).powerset.toList.filter fun patternVars =>
        valuationClass S (patternValuation patternVars) ∈
          rightResidualValuations S (.ex A)) := by
    apply List.mem_filter.mpr
    exact ⟨hPatternList, by simp [hPatternResidual]⟩
  have hPatternMatch : ∀ p ∈ (sequentFreeVars S).toList,
      v p = if p ∈ trueVars then true else false := by
    intro p hp
    have hpFree : p ∈ sequentFreeVars S := Finset.mem_toList.mp hp
    simpa [patternValuation] using hEquiv p hpFree
  have hPatternTrue := valuationPatternFormula_eval_true v
    (sequentFreeVars S).toList trueVars hPatternMatch
  have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
    Finset.Subset.trans (freeVars_openBinder_top_subset A)
      (freeVars_subset_sequentFreeVars S (A := .ex A) (Or.inr hMain))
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

-- 全称反例式が真なら、選ばれたパターンでは開いた本体が偽になる。
theorem universalWitness_true_implies_top_false (S : Sequent) (A : Formula)
    (hMain : Formula.all A ∈ S.antecedent) (v : Valuation)
    (h : evalWith v (fun _ => false) (universalWitnessFormula S A) = true) :
    evalWith v (fun _ => false) (Formula.openBinder A .top) = false := by
  classical
  unfold universalWitnessFormula at h
  dsimp only at h
  obtain ⟨term, hPattern, hTermTrue⟩ := (bigDisjunction_true_iff v _).mp h
  obtain ⟨patternVars, _, hCodeEq⟩ := List.mem_map.mp hPattern
  by_cases hTop :
      evalWith (patternValuation patternVars) (fun _ => false)
        (Formula.openBinder A .top) = true
  · rw [← hCodeEq] at hTermTrue
    simp [hTop, evalWith] at hTermTrue
  · have hPatternEval : evalWith v (fun _ => false)
        (valuationPatternFormula (sequentFreeVars S).toList patternVars) = true := by
      rw [← hCodeEq] at hTermTrue
      simpa [hTop] using hTermTrue
    have hAllAgree : ∀ p ∈ sequentFreeVars S,
        v p = patternValuation patternVars p := by
      intro p hp
      have hMatch := valuationPatternFormula_eval_true_implies_agree v
        (sequentFreeVars S).toList patternVars hPatternEval p
        (Finset.mem_toList.mpr hp)
      simpa [patternValuation] using hMatch
    have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
      Finset.Subset.trans (freeVars_openBinder_top_subset A)
        (freeVars_subset_sequentFreeVars S (A := .all A) (Or.inl hMain))
    have hEval := evalWith_congr_freeVars v (patternValuation patternVars)
      (fun _ => false) (Formula.openBinder A .top)
      (fun p hp => hAllAgree p (hSupport hp))
    rw [hEval]
    exact Bool.eq_false_of_not_eq_true hTop

theorem universalWitness_true_of_residual (S : Sequent) (A : Formula)
    (hMain : Formula.all A ∈ S.antecedent) (v : Valuation)
    (hLeft : antecedentTrue v (removeOneFormula S.antecedent (.all A)))
    (hRight : succedentFalse v S.succedent)
    (hTop : evalWith v (fun _ => false) (Formula.openBinder A .top) = false) :
    evalWith v (fun _ => false) (universalWitnessFormula S A) = true := by
  classical
  -- 左残余条件を満たす付値パターンを選び、そのパターンの式を有限選言から取り出す。
  let trueVars := trueVariablesOn S v
  have hEquiv : valuationEquivalent S v (patternValuation trueVars) := by
    intro p hp
    exact (patternValuation_agrees S v p hp).symm
  have hClassEq := valuationClass_eq_of_equivalent S v
    (patternValuation trueVars) hEquiv
  have hResidual : valuationClass S v ∈ leftResidualValuations S (.all A) :=
    ⟨v, rfl, hLeft, hRight⟩
  have hPatternResidual :
      valuationClass S (patternValuation trueVars) ∈ leftResidualValuations S (.all A) := by
    rw [← hClassEq]
    exact hResidual
  have hVarsSubset : trueVars ⊆ sequentFreeVars S := Finset.filter_subset _ _
  have hPatternList : trueVars ∈ (sequentFreeVars S).powerset.toList := by
    apply Finset.mem_toList.mpr
    exact Finset.mem_powerset.mpr hVarsSubset
  have hFiltered :
      trueVars ∈ ((sequentFreeVars S).powerset.toList.filter fun patternVars =>
        valuationClass S (patternValuation patternVars) ∈
          leftResidualValuations S (.all A)) := by
    apply List.mem_filter.mpr
    exact ⟨hPatternList, by simp [hPatternResidual]⟩
  have hPatternMatch : ∀ p ∈ (sequentFreeVars S).toList,
      v p = if p ∈ trueVars then true else false := by
    intro p hp
    have hpFree : p ∈ sequentFreeVars S := Finset.mem_toList.mp hp
    simpa [patternValuation] using hEquiv p hpFree
  have hPatternTrue := valuationPatternFormula_eval_true v
    (sequentFreeVars S).toList trueVars hPatternMatch
  have hSupport : (Formula.openBinder A .top).freeVars ⊆ sequentFreeVars S :=
    Finset.Subset.trans (freeVars_openBinder_top_subset A)
      (freeVars_subset_sequentFreeVars S (A := .all A) (Or.inl hMain))
  have hPatternTop :
      evalWith (patternValuation trueVars) (fun _ => false)
        (Formula.openBinder A .top) = false := by
    have hEval := evalWith_congr_freeVars v (patternValuation trueVars)
      (fun _ => false) (Formula.openBinder A .top)
      (fun p hp => hEquiv p (hSupport hp))
    rw [← hEval]
    exact hTop
  unfold universalWitnessFormula
  dsimp only
  apply (bigDisjunction_true_iff v _).2
  refine ⟨valuationPatternFormula (sequentFreeVars S).toList trueVars, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨trueVars, hFiltered, ?_⟩
    simp [hPatternTop]
  · simpa [hPatternTop] using hPatternTrue

-- 自由変数名namesに、binderEnvの先頭側の値を割り当てた付値を作る。
-- renameFreshVariablesToBound後の評価と、元の開いた式の評価を対応づける。
def renameValuation (names : List Nat) (index : Nat) (v : Valuation)
    (boundEnv : Nat → Bool) : Valuation :=
  match names with
  | [] => v
  | q :: names =>
      updateValuation (renameValuation names (index - 1) v boundEnv) q
        (boundEnv index)

private theorem renameValuation_eq_of_not_mem (names : List Nat) (index : Nat)
    (v : Valuation) (boundEnv : Nat → Bool) {p : Nat}
    (hp : p ∉ names) :
    renameValuation names index v boundEnv p = v p := by
  induction names generalizing index v with
  | nil => rfl
  | cons q names ih =>
      have hpq : p ≠ q := by
        intro h
        subst p
        exact hp (by simp)
      have hpTail : p ∉ names := by
        intro h
        exact hp (by simp [h])
      simp [renameValuation, updateValuation, hpq,
        ih (index - 1) v hpTail]

theorem evalWith_replaceFreeAtomWithBound (v : Valuation)
    (boundEnv : Nat → Bool) (q index depth : Nat) (A : Formula)
    :
    evalWith v boundEnv (Formula.replaceFreeAtomWithBound q index depth A) =
      evalWith (updateValuation v q (boundEnv (index + depth))) boundEnv A := by
  -- 原子qをbound indexへ変えた式の評価は、vでqを該当環境値に更新した評価と一致する。
  induction A generalizing v boundEnv depth with
  | atom n =>
      by_cases hEq : n = q
      · subst n
        simp [Formula.replaceFreeAtomWithBound, evalWith, updateValuation]
      · simp [Formula.replaceFreeAtomWithBound, evalWith, updateValuation, hEq]
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [Formula.replaceFreeAtomWithBound, evalWith, ihA, ihB]
  | neg A ih =>
      exact congrArg Bool.not (ih v boundEnv depth)
  | ex A ih =>
      simp only [Formula.replaceFreeAtomWithBound, evalWith]
      rw [ih v (fun k => if k = 0 then true else boundEnv (k - 1))
        (depth + 1)]
      rw [ih v (fun k => if k = 0 then false else boundEnv (k - 1))
        (depth + 1)]
      simp [updateValuation]
  | all A ih =>
      simp only [Formula.replaceFreeAtomWithBound, evalWith]
      rw [ih v (fun k => if k = 0 then true else boundEnv (k - 1))
        (depth + 1)]
      rw [ih v (fun k => if k = 0 then false else boundEnv (k - 1))
        (depth + 1)]
      simp [updateValuation]

theorem hasNoQuantifiers_replaceFreeAtomWithBound (q index depth : Nat)
    (A : Formula) (hA : HasNoQuantifiers A) :
    HasNoQuantifiers (Formula.replaceFreeAtomWithBound q index depth A) := by
  induction A generalizing depth with
  | atom n =>
      by_cases h : n = q <;>
        simp [Formula.replaceFreeAtomWithBound, HasNoQuantifiers, h]
  | bound n => trivial
  | top => trivial
  | bot => trivial
  | conj A B ihA ihB => exact ⟨ihA depth hA.1, ihB depth hA.2⟩
  | neg A ih => exact ih depth hA
  | ex A => cases hA
  | all A => cases hA

theorem evalWith_renameFreshVarsToBound (names : List Nat) (index : Nat)
    (v : Valuation) (boundEnv : Nat → Bool) (A : Formula) :
    evalWith v boundEnv (Formula.renameFreshVarsToBound names index A) =
      evalWith (renameValuation names index v boundEnv) boundEnv A := by
  -- namesの各自由変数を順に束縛変数へ置き換える操作を、付値の更新に読み替える。
  induction names generalizing index v A with
  | nil => rfl
  | cons q names ih =>
      simp only [Formula.renameFreshVarsToBound, renameValuation]
      rw [ih (index - 1) v
        (Formula.replaceFreeAtomWithBound q index 0 A)]
      exact evalWith_replaceFreeAtomWithBound
        (renameValuation names (index - 1) v boundEnv) boundEnv q index 0 A

theorem evalWith_renameFreshVariablesToBound (names : List Nat)
    (v : Valuation) (boundEnv : Nat → Bool) (A : Formula) :
    evalWith v boundEnv (Formula.renameFreshVariablesToBound names A) =
      evalWith (renameValuation names (names.length - 1) v boundEnv)
        boundEnv A := by
  exact evalWith_renameFreshVarsToBound names (names.length - 1) v
    boundEnv A

theorem lemma16_generalizeFreshVariables {n : Nat} {qs : List Nat}
    {B : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, B ::ₘ Δ⟩)
    (hBScoped : WellScoped 0 B)
    (hLen : qs.length = n)
    (hFreshΓ : ∀ q ∈ qs, ∀ C ∈ Γ, q ∉ C.freeVars)
    (hFreshΔ : ∀ q ∈ qs, ∀ C ∈ Δ, q ∉ C.freeVars) :
    IsS₀
      ⟨Γ, Formula.wrapAll n (Formula.renameFreshVariablesToBound qs B) ::ₘ Δ⟩ := by
  -- S₀性を保ったまま、qsに対応する自由変数をn個の全称束縛変数へ戻す。
  -- qsが左右の文脈に現れないため、変換しても文脈の真偽は変わらない。
  intro v hΓ
  by_cases hDelta : ∃ C, C ∈ Δ ∧ evalWith v (fun _ => false) C = true
  · obtain ⟨C, hC, hCTrue⟩ := hDelta
    exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩
  · have hDeltaFalse : succedentFalse v Δ := by
      intro C hC
      have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
        intro hTrue
        exact hDelta ⟨C, hC, hTrue⟩
      cases hEval : evalWith v (fun _ => false) C <;> simp_all
    have hWrap : evalWith v (fun _ => false)
        (Formula.wrapAll n (Formula.renameFreshVariablesToBound qs B)) = true :=
      (evalWith_wrapAll_true_iff_assignments v (fun _ => false) n
        (Formula.renameFreshVariablesToBound qs B)).2 (by
          intro bits hBits
          let w := renameValuation qs (qs.length - 1) v
            (binderEnv bits (fun _ => false))
          have hΓw : antecedentTrue w Γ := by
            intro C hC
            have hAgree : ∀ p ∈ C.freeVars, w p = v p := by
              intro p hp
              have hpNot : p ∉ qs := by
                intro hpQs
                exact hFreshΓ p hpQs C hC hp
              exact renameValuation_eq_of_not_mem qs _ _ _ hpNot
            have hEval := evalWith_congr_freeVars w v (fun _ => false) C hAgree
            rw [hEval]
            exact hΓ C hC
          obtain ⟨C, hC, hCTrue⟩ := hParent w hΓw
          rcases Multiset.mem_cons.mp hC with hB | hC
          · subst C
            have hRenamed := evalWith_renameFreshVariablesToBound qs v
              (binderEnv bits (fun _ => false)) B
            have hEvalBound :
                evalWith w (binderEnv bits (fun _ => false)) B =
                  evalWith w (fun _ => false) B := by
              exact evalWith_congr_boundEnv hBScoped w
                (binderEnv bits (fun _ => false)) (fun _ => false)
                (by intro i hi; omega)
            rw [hRenamed, hEvalBound]
            exact hCTrue
          · have hAgree : ∀ p ∈ C.freeVars, w p = v p := by
              intro p hp
              have hpNot : p ∉ qs := by
                intro hpQs
                exact hFreshΔ p hpQs C hC hp
              exact renameValuation_eq_of_not_mem qs _ _ _ hpNot
            have hEval := evalWith_congr_freeVars w v (fun _ => false) C hAgree
            have hContradiction : evalWith v (fun _ => false) C = true := by
              rw [← hEval]
              exact hCTrue
            rw [hDeltaFalse C hC] at hContradiction
            contradiction)
    exact ⟨_, Multiset.mem_cons.mpr (Or.inl rfl), hWrap⟩

theorem lemma16_openExistentialPrefix {n : Nat} {A Aplus : Formula}
    {Γ Δ : Multiset Formula} {qs : List Nat}
    (hParent : IsS₀ ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
    (hLen : qs.length = n)
    (hShape : Formula.openAllPrefix qs (Formula.wrapAll n (.ex A)) = .ex Aplus) :
    IsS₀ ⟨Γ, .ex Aplus ::ₘ Δ⟩ := by
  -- 全称prefixを新鮮な変数で開いた前提の真理を、元のS₀条件から引き継ぐ。
  intro v hΓ
  by_cases hDelta : ∃ C, C ∈ Δ ∧ evalWith v (fun _ => false) C = true
  · obtain ⟨C, hC, hCTrue⟩ := hDelta
    exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩
  · have hDeltaFalse : succedentFalse v Δ := by
      intro C hC
      have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
        intro hTrue
        exact hDelta ⟨C, hC, hTrue⟩
      cases hEval : evalWith v (fun _ => false) C <;> simp_all
    obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
    rcases Multiset.mem_cons.mp hC with hMain | hC
    · subst C
      have hOpened : evalWith v (fun _ => false)
          (Formula.openAllPrefix qs (Formula.wrapAll n (.ex A))) = true :=
        evalWith_openAllPrefix_true v n qs _ hLen
          (hasUniversalPrefix_wrapAll n (.ex A)) hCTrue
      rw [hShape] at hOpened
      exact ⟨.ex Aplus, Multiset.mem_cons.mpr (Or.inl rfl), hOpened⟩
    · exact False.elim (hDelta ⟨C, hC, hCTrue⟩)

theorem lemma16_existentialWitness {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, .ex A ::ₘ Δ⟩) :
    IsS₀
      ⟨Γ, Formula.openBinder A (existentialWitnessFormula ⟨Γ, .ex A ::ₘ Δ⟩ A)
        ::ₘ Δ⟩ := by
  classical
  -- 有限パターンから作った証人Gを使い、開いた本体へ置き換えてもS₀性が保たれる。
  let S : Sequent := ⟨Γ, .ex A ::ₘ Δ⟩
  let G := existentialWitnessFormula S A
  intro v hΓ
  by_cases hDelta : ∃ C, C ∈ Δ ∧ evalWith v (fun _ => false) C = true
  · obtain ⟨C, hC, hCTrue⟩ := hDelta
    exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩
  · have hDeltaFalse : succedentFalse v Δ := by
      intro C hC
      have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
        intro hTrue
        exact hDelta ⟨C, hC, hTrue⟩
      cases hEval : evalWith v (fun _ => false) C <;> simp_all
    obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
    rcases Multiset.mem_cons.mp hC with hMain | hC
    · subst C
      have hEx : meaningTotal v (.ex A) = true := by
        simpa [meaningTotal] using hCTrue
      rw [meaningTotal_ex] at hEx
      simp only [Bool.or_eq_true] at hEx
      by_cases hTop : meaningTotal v (Formula.openBinder A .top) = true
      · have hWitness : meaningTotal v G = true := by
          exact existentialWitness_true_of_residual S A (by simp [S])
            v hΓ (by simpa [S, removeOneFormula] using hDeltaFalse)
            (by simpa [meaningTotal] using hTop)
        have hOpen : meaningTotal v (Formula.openBinder A G) = true := by
          have hCong := meaningTotal_openBinder_congr v A G .top
            (by simpa [meaningTotal, evalWith] using hWitness)
          rw [hCong]
          exact hTop
        exact ⟨_, Multiset.mem_cons.mpr (Or.inl rfl),
          by simpa [meaningTotal] using hOpen⟩
      · have hBot : meaningTotal v (Formula.openBinder A .bot) = true := by
          rcases hEx with hTopTrue | hBotTrue
          · exact False.elim (hTop hTopTrue)
          · exact hBotTrue
        have hWitnessFalse : meaningTotal v G = false := by
          cases hWitness : meaningTotal v G with
          | false => rfl
          | true =>
              have hTopTrue := existentialWitness_true_implies_top_true
                S A (by simp [S]) v (by simpa [meaningTotal] using hWitness)
              exact False.elim (hTop hTopTrue)
        have hOpen : meaningTotal v (Formula.openBinder A G) = true := by
          have hCong := meaningTotal_openBinder_congr v A G .bot
            (by simpa [meaningTotal, evalWith] using hWitnessFalse)
          rw [hCong]
          exact hBot
        exact ⟨_, Multiset.mem_cons.mpr (Or.inl rfl),
          by simpa [meaningTotal] using hOpen⟩
    · exact False.elim (hDelta ⟨C, hC, hCTrue⟩)

theorem lemma16_line6 {n : Nat} {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
    (hScoped : WellScoped 0 (Formula.wrapAll n (.ex A))) :
    IsS₀
      ⟨Γ, Formula.wrapAll n (line6ExistentialFormula Γ Δ n A) ::ₘ Δ⟩ := by
  classical
  -- 論文の6行目をまとめる。全称prefixを開く→存在証人を作る→自由変数を束縛変数へ戻す。
  let S : Sequent := ⟨Γ, Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  let qs := Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := freshVars_length n _
  obtain ⟨Aplus, hShape⟩ := openAllPrefix_wrapAll_ex_shape n qs A hLen
  have hOpened : IsS₀ ⟨Γ, .ex Aplus ::ₘ Δ⟩ :=
    lemma16_openExistentialPrefix hParent hLen hShape
  have hWitness : IsS₀
      ⟨Γ, Formula.openBinder Aplus
        (existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus) ::ₘ Δ⟩ :=
    lemma16_existentialWitness hOpened
  have hAplus : WellScoped 1 Aplus := by
    have hScope := openAllPrefix_wellScoped qs
      (Formula.wrapAll n (.ex A)) hScoped
    rw [hShape] at hScope
    cases hScope with
    | ex hAplus => simpa using hAplus
  have hGScoped : WellScoped 0
      (existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus) :=
    wellScoped_of_noBoundOrQuantifiers
      (existentialWitnessFormula_noBoundOrQuantifiers _ _) 0
  have hMatrixScoped : WellScoped 0
      (Formula.openBinder Aplus
        (existentialWitnessFormula ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus)) :=
    openBinder_wellScoped hAplus hGScoped
  have hFreshΓ : ∀ q ∈ qs, ∀ C ∈ Γ, q ∉ C.freeVars := by
    intro q hq C hC hp
    have hUsed : q ∈ sequentFreeVars S :=
      (freeVars_subset_sequentFreeVars S (A := C) (Or.inl hC)) hp
    exact (freshVars_not_mem n (sequentFreeVars S) q hq) hUsed
  have hFreshΔ : ∀ q ∈ qs, ∀ C ∈ Δ, q ∉ C.freeVars := by
    intro q hq C hC hp
    have hUsed : q ∈ sequentFreeVars S :=
      (freeVars_subset_sequentFreeVars S (A := C)
        (Or.inr (Multiset.mem_cons.mpr (Or.inr hC)))) hp
    exact (freshVars_not_mem n (sequentFreeVars S) q hq) hUsed
  have hGeneralized := lemma16_generalizeFreshVariables hWitness
    hMatrixScoped hLen hFreshΓ hFreshΔ
  simpa [line6ExistentialFormula, S, qs, hShape] using hGeneralized

theorem lemma16_line7 {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨.all A ::ₘ Γ, Δ⟩) :
    IsS₀
      ⟨Formula.openBinder A
        (universalWitnessFormula ⟨.all A ::ₘ Γ, Δ⟩ A) ::ₘ Γ, Δ⟩ := by
  classical
  -- 左の全称式を、全称Witnessで開いた式に置き換えてもS₀性が保たれることを示す。
  let S : Sequent := ⟨.all A ::ₘ Γ, Δ⟩
  let W := universalWitnessFormula S A
  intro v hLeft
  have hInstance : evalWith v (fun _ => false) (Formula.openBinder A W) = true :=
    hLeft _ (Multiset.mem_cons.mpr (Or.inl rfl))
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr hC))
  by_cases hDelta : ∃ C, C ∈ Δ ∧ evalWith v (fun _ => false) C = true
  · obtain ⟨C, hC, hCTrue⟩ := hDelta
    exact ⟨C, hC, hCTrue⟩
  · have hDeltaFalse : succedentFalse v Δ := by
      intro C hC
      have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
        intro hTrue
        exact hDelta ⟨C, hC, hTrue⟩
      cases hEval : evalWith v (fun _ => false) C <;> simp_all
    have hResidualΓ :
        antecedentTrue v (removeOneFormula S.antecedent (.all A)) := by
      simpa [S, removeOneFormula] using hΓ
    cases hW : evalWith v (fun _ => false) W with
    | true =>
        have hTopFalse := universalWitness_true_implies_top_false S A
          (by simp [S]) v (by simpa [W] using hW)
        have hSame : meaningTotal v W = meaningTotal v .top := by
          simpa [meaningTotal, evalWith] using hW
        have hTopTrue : meaningTotal v (Formula.openBinder A .top) = true := by
          have hCong := meaningTotal_openBinder_congr v A W .top hSame
          rw [← hCong]
          simpa [meaningTotal] using hInstance
        have hTopTrue' : evalWith v (fun _ => false)
            (Formula.openBinder A .top) = true := by
          simpa [meaningTotal] using hTopTrue
        rw [hTopTrue'] at hTopFalse
        contradiction
    | false =>
        have hTopTrue : evalWith v (fun _ => false)
            (Formula.openBinder A .top) = true := by
          cases hTop : evalWith v (fun _ => false)
              (Formula.openBinder A .top) with
          | true => rfl
          | false =>
              have hWitness := universalWitness_true_of_residual S A
                (by simp [S]) v hResidualΓ hDeltaFalse hTop
              rw [hW] at hWitness
              contradiction
        have hSame : meaningTotal v W = meaningTotal v .bot := by
          simp [meaningTotal, evalWith, hW]
        have hBotTrue : evalWith v (fun _ => false)
            (Formula.openBinder A .bot) = true := by
          have hCong := meaningTotal_openBinder_congr v A W .bot hSame
          have hInstance' : meaningTotal v (Formula.openBinder A W) = true := by
            simpa [meaningTotal] using hInstance
          have hBot' : meaningTotal v (Formula.openBinder A .bot) = true := by
            rw [← hCong]
            exact hInstance'
          simpa [meaningTotal] using hBot'
        have hAll : meaningTotal v (.all A) = true := by
          rw [meaningTotal_all]
          simpa [meaningTotal, hTopTrue, hBotTrue]
        have hAllEval : evalWith v (fun _ => false) (.all A) = true := by
          simpa [meaningTotal] using hAll
        have hParentLeft : antecedentTrue v (.all A ::ₘ Γ) := by
          intro C hC
          rcases Multiset.mem_cons.mp hC with hEq | hC
          · simpa [hEq] using hAllEval
          · exact hΓ C hC
        obtain ⟨C, hC, hCTrue⟩ := hParent v hParentLeft
        exact False.elim (hDelta ⟨C, hC, hCTrue⟩)

theorem lemma16_line1 {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨.neg A ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨Γ, A ::ₘ Δ⟩ := by
  -- 左辺の否定式が真ならAは偽。そうでなければA自身を右辺の真な式にする。
  intro v hΓ
  by_cases hA : evalWith v (fun _ => false) A = true
  · exact ⟨A, Multiset.mem_cons.mpr (Or.inl rfl), hA⟩
  · have hNeg : evalWith v (fun _ => false) (.neg A) = true := by
      simp [evalWith, hA]
    have hLeft : antecedentTrue v (.neg A ::ₘ Γ) := by
      intro C hC
      rcases Multiset.mem_cons.mp hC with hEq | hC
      · simpa [hEq] using hNeg
      · exact hΓ C hC
    obtain ⟨B, hB, hBTrue⟩ := hParent v hLeft
    exact ⟨B, Multiset.mem_cons.mpr (Or.inr hB), hBTrue⟩

theorem lemma16_line3 {A B : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨.conj A B ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨A ::ₘ B ::ₘ Γ, Δ⟩ := by
  -- 左の連言が真であることをAとBの真から再構成し、親のS₀性を使う。
  intro v hLeft
  have hA : evalWith v (fun _ => false) A = true :=
    hLeft A (Multiset.mem_cons.mpr (Or.inl rfl))
  have hB : evalWith v (fun _ => false) B = true :=
    hLeft B (Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inl rfl))))
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C
      (Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr hC))))
  have hConj : evalWith v (fun _ => false) (.conj A B) = true := by
    simp [evalWith, hA, hB]
  have hParentLeft : antecedentTrue v (.conj A B ::ₘ Γ) := by
    intro C hC
    rcases Multiset.mem_cons.mp hC with hEq | hC
    · simpa [hEq] using hConj
    · exact hΓ C hC
  exact hParent v hParentLeft

theorem lemma16_line5 {A : Formula} {Γ Δ : Multiset Formula} {q : Nat}
    (hParent : IsS₀ ⟨.ex A ::ₘ Γ, Δ⟩) :
    IsS₀ ⟨Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ := by
  -- qが真なら.openBinder A ⊤、偽なら.openBinder A ⊥の評価を使い、
  -- どちらの場合も元の存在式が真になることを示す。
  intro v hLeft
  have hOpen :
      evalWith v (fun _ => false) (Formula.openBinder A (.atom q)) = true :=
    hLeft _ (Multiset.mem_cons.mpr (Or.inl rfl))
  have hEx : evalWith v (fun _ => false) (.ex A) = true := by
    cases hq : v q with
    | false =>
        have hEq : meaningTotal v (.atom q) = meaningTotal v .bot := by
          simp [meaningTotal, evalWith, hq]
        have hBot : meaningTotal v (Formula.openBinder A .bot) = true := by
          rw [← meaningTotal_openBinder_congr v A (.atom q) .bot hEq]
          simpa [meaningTotal] using hOpen
        have hEx' : meaningTotal v (.ex A) = true := by
          rw [meaningTotal_ex]
          simp [hBot]
        simpa [meaningTotal] using hEx'
    | true =>
        have hEq : meaningTotal v (.atom q) = meaningTotal v .top := by
          simp [meaningTotal, evalWith, hq]
        have hTop : meaningTotal v (Formula.openBinder A .top) = true := by
          rw [← meaningTotal_openBinder_congr v A (.atom q) .top hEq]
          simpa [meaningTotal] using hOpen
        have hEx' : meaningTotal v (.ex A) = true := by
          rw [meaningTotal_ex]
          simp [hTop]
        simpa [meaningTotal] using hEx'
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr hC))
  have hParentLeft : antecedentTrue v (.ex A ::ₘ Γ) := by
    intro C hC
    rcases Multiset.mem_cons.mp hC with hEq | hC
    · simpa [hEq] using hEx
    · exact hΓ C hC
  exact hParent v hParentLeft

theorem lemma16_line2 {n : Nat} {A : Formula} {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩) :
    IsS₀
      ⟨openUniversalNegPrefix n
        (sequentFreeVars ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩) A
        ::ₘ Γ, Δ⟩ := by
  classical
  -- 右の全称否定prefixを新鮮変数で開く。左辺の開いた否定本体が真なら、
  -- 親の右辺の全称否定も真になり、右辺全体が偽という仮定と矛盾する。
  let S : Sequent := ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩
  let qs := Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := by
    dsimp [qs]
    exact freshVars_length n _
  obtain ⟨B, hShape⟩ := openAllPrefix_wrapAll_neg_shape n qs A hLen
  have hOpenEq :
      openUniversalNegPrefix n (sequentFreeVars S) A = B := by
    dsimp [openUniversalNegPrefix, qs]
    rw [hShape]
  intro v hLeft
  have hB : evalWith v (fun _ => false)
      (openUniversalNegPrefix n (sequentFreeVars S) A) = true :=
    hLeft _ (Multiset.mem_cons.mpr (Or.inl rfl))
  have hB' : evalWith v (fun _ => false) B = true := by
    simpa [hOpenEq] using hB
  by_contra hNoTrue
  have hDeltaFalse : succedentFalse v Δ := by
    intro C hC
    have hNotTrue : evalWith v (fun _ => false) C ≠ true := by
      intro hTrue
      exact hNoTrue ⟨C, hC, hTrue⟩
    cases hEval : evalWith v (fun _ => false) C <;> simp_all
  have hΓ : antecedentTrue v Γ := by
    intro C hC
    exact hLeft C (Multiset.mem_cons.mpr (Or.inr hC))
  obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hC with hMain | hC
  · subst C
    have hMainTrue :
        evalWith v (fun _ => false) (Formula.wrapAll n (.neg A)) = true := by
      simpa using hCTrue
    have hOpenedTrue : evalWith v (fun _ => false)
        (Formula.openAllPrefix qs (Formula.wrapAll n (.neg A))) = true :=
      evalWith_openAllPrefix_true v n qs _ hLen
        (hasUniversalPrefix_wrapAll n (.neg A)) hMainTrue
    rw [hShape] at hOpenedTrue
    simp [evalWith] at hOpenedTrue
    rw [hB'] at hOpenedTrue
    contradiction
  · exact hNoTrue ⟨C, hC, hCTrue⟩

theorem lemma16_line4_left {n : Nat} {A B : Formula}
    {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩) :
    IsS₀ ⟨Γ, Formula.wrapAll n A ::ₘ Δ⟩ := by
  -- 全称prefix下の連言評価を左右の積へ分解し、左の全称式を得る。
  intro v hΓ
  obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hC with hMain | hC
  · subst C
    have hParts : evalWith v (fun _ => false) (Formula.wrapAll n A) = true ∧
        evalWith v (fun _ => false) (Formula.wrapAll n B) = true := by
      have hAnd := evalWith_wrapAll_conj v (fun _ => false) n A B
      rw [hAnd] at hCTrue
      simpa only [Bool.and_eq_true] using hCTrue
    exact ⟨Formula.wrapAll n A, Multiset.mem_cons.mpr (Or.inl rfl), hParts.1⟩
  · exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩

theorem lemma16_line4_right {n : Nat} {A B : Formula}
    {Γ Δ : Multiset Formula}
    (hParent : IsS₀ ⟨Γ, Formula.wrapAll n (.conj A B) ::ₘ Δ⟩) :
    IsS₀ ⟨Γ, Formula.wrapAll n B ::ₘ Δ⟩ := by
  -- 同じ分解の右成分を取り出して、右の全称式についてS₀性を示す。
  intro v hΓ
  obtain ⟨C, hC, hCTrue⟩ := hParent v hΓ
  rcases Multiset.mem_cons.mp hC with hMain | hC
  · subst C
    have hParts : evalWith v (fun _ => false) (Formula.wrapAll n A) = true ∧
        evalWith v (fun _ => false) (Formula.wrapAll n B) = true := by
      have hAnd := evalWith_wrapAll_conj v (fun _ => false) n A B
      rw [hAnd] at hCTrue
      simpa only [Bool.and_eq_true] using hCTrue
    exact ⟨Formula.wrapAll n B, Multiset.mem_cons.mpr (Or.inl rfl), hParts.2⟩
  · exact ⟨C, Multiset.mem_cons.mpr (Or.inr hC), hCTrue⟩

-- 根とすべての子孫にS₀性があることを、木の構造に沿って定義する。
def S0TreeNode.AllNodesS₀ {S : Sequent} : S0TreeNode S → Prop
  | .leaf _ => IsS₀ S
  | .line1 child => IsS₀ S ∧ child.AllNodesS₀
  | .line2 _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line3 _ _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line4 _ _ _ childA childB =>
      IsS₀ S ∧ childA.AllNodesS₀ ∧ childB.AllNodesS₀
  | .line5 _ _ _ _ _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line6 _ _ _ _ _ child => IsS₀ S ∧ child.AllNodesS₀
  | .line7 _ _ _ _ _ _ child => IsS₀ S ∧ child.AllNodesS₀

theorem lemma16_allNodesS₀ {S : Sequent} (nodes : S0TreeNode S)
    (hRoot : IsS₀ S) (hScoped : WellScopedSequent S) :
    nodes.AllNodesS₀ := by
  -- 木の形で帰納する。各枝では対応するlemma16_line*を使って子のS₀性を得る。
  induction nodes with
  | @leaf S semiprime => exact hRoot
  | @line1 A Γ Δ child ih =>
      have hAScoped : WellScoped 0 A := by
        have hNeg := hScoped.1 (.neg A) (by simp)
        cases hNeg with
        | neg hA => exact hA
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C hC
      have hChildScoped : WellScopedSequent ⟨Γ, A ::ₘ Δ⟩ :=
        ⟨hΓ, wellScopedContext_cons hAScoped hΔ⟩
      exact ⟨hRoot, ih (lemma16_line1 hRoot) hChildScoped⟩
  | @line2 n A Γ Δ notLine1 child ih =>
      classical
      let S : Sequent := ⟨Γ, Formula.wrapAll n (.neg A) ::ₘ Δ⟩
      let qs := Formula.freshVars n (sequentFreeVars S)
      have hLen : qs.length = n := freshVars_length n _
      obtain ⟨B, hShape⟩ := openAllPrefix_wrapAll_neg_shape n qs A hLen
      have hOpenEq :
          openUniversalNegPrefix n (sequentFreeVars S) A = B := by
        dsimp [openUniversalNegPrefix, qs]
        rw [hShape]
      have hMainScoped : WellScoped 0 (Formula.wrapAll n (.neg A)) :=
        hScoped.2 _ (by simp)
      have hOpenedScoped := openAllPrefix_wellScoped qs
        (Formula.wrapAll n (.neg A)) hMainScoped
      rw [hShape] at hOpenedScoped
      have hBScoped : WellScoped 0
          (openUniversalNegPrefix n (sequentFreeVars S) A) := by
        rw [hOpenEq]
        cases hOpenedScoped with
        | neg hB => exact hB
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildScoped : WellScopedSequent
          ⟨openUniversalNegPrefix n (sequentFreeVars S) A ::ₘ Γ, Δ⟩ :=
        ⟨wellScopedContext_cons hBScoped hScoped.1, hΔ⟩
      exact ⟨hRoot, ih (lemma16_line2 hRoot) hChildScoped⟩
  | @line3 A B Γ Δ notLine1 notLine2 child ih =>
      have hConj := hScoped.1 (.conj A B) (by simp)
      cases hConj with
      | conj hA hB =>
          have hΓ : WellScopedContext Γ := by
            intro C hC
            exact hScoped.1 C
              (Multiset.mem_cons.mpr (Or.inr hC))
          have hChildΓ : WellScopedContext (A ::ₘ B ::ₘ Γ) :=
            wellScopedContext_cons hA (wellScopedContext_cons hB hΓ)
          have hChildScoped : WellScopedSequent ⟨A ::ₘ B ::ₘ Γ, Δ⟩ :=
            ⟨hChildΓ, hScoped.2⟩
          exact ⟨hRoot, ih (lemma16_line3 hRoot) hChildScoped⟩
  | @line4 n A B Γ Δ notLine1 notLine2 notLine3 childA childB ihA ihB =>
      have hMainScoped : WellScoped 0 (Formula.wrapAll n (.conj A B)) :=
        hScoped.2 _ (by simp)
      have hParts : WellScoped n A ∧ WellScoped n B := by
        have hUnwrapped := wellScoped_unwrapAll n 0 hMainScoped
        cases hUnwrapped with
        | conj hA hB => exact ⟨by simpa using hA, by simpa using hB⟩
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildAScoped : WellScopedSequent ⟨Γ, Formula.wrapAll n A ::ₘ Δ⟩ :=
        ⟨hScoped.1, wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hParts.1)) hΔ⟩
      have hChildBScoped : WellScopedSequent ⟨Γ, Formula.wrapAll n B ::ₘ Δ⟩ :=
        ⟨hScoped.1, wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hParts.2)) hΔ⟩
      exact ⟨hRoot, ihA (lemma16_line4_left hRoot) hChildAScoped,
        ihB (lemma16_line4_right hRoot) hChildBScoped⟩
  | @line5 A Γ Δ q notLine1 notLine2 notLine3 notLine4 fresh child ih =>
      have hMainScoped : WellScoped 0 (.ex A) := hScoped.1 _ (by simp)
      have hBodyScoped : WellScoped 1 A := by
        cases hMainScoped with
        | ex hA => exact hA
      have hOpenScoped : WellScoped 0 (Formula.openBinder A (.atom q)) :=
        openBinder_wellScoped hBodyScoped .atom
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildΓ : WellScopedContext (Formula.openBinder A (.atom q) ::ₘ Γ) :=
        wellScopedContext_cons hOpenScoped hΓ
      have hChildScoped : WellScopedSequent
          ⟨Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ :=
        ⟨hChildΓ, hScoped.2⟩
      exact ⟨hRoot, ih (lemma16_line5 hRoot) hChildScoped⟩
  | @line6 n A Γ Δ notLine1 notLine2 notLine3 notLine4 notLine5 child ih =>
      have hMainScoped : WellScoped 0 (Formula.wrapAll n (.ex A)) :=
        hScoped.2 _ (by simp)
      have hFormulaScoped : WellScoped n (line6ExistentialFormula Γ Δ n A) :=
        line6ExistentialFormula_wellScoped Γ Δ n A hMainScoped
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildΔ : WellScopedContext
          (Formula.wrapAll n (line6ExistentialFormula Γ Δ n A) ::ₘ Δ) :=
        wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hFormulaScoped)) hΔ
      have hChildScoped : WellScopedSequent
          ⟨Γ, Formula.wrapAll n (line6ExistentialFormula Γ Δ n A) ::ₘ Δ⟩ :=
        ⟨hScoped.1, hChildΔ⟩
      exact ⟨hRoot, ih (lemma16_line6 hRoot hMainScoped) hChildScoped⟩
  | @line7 A Γ Δ notLine1 notLine2 notLine3 notLine4 notLine5 notLine6 child ih =>
      have hMainScoped : WellScoped 0 (.all A) := hScoped.1 _ (by simp)
      have hBodyScoped : WellScoped 1 A := by
        cases hMainScoped with
        | all hA => exact hA
      have hWScoped : WellScoped 0
          (universalWitnessFormula ⟨.all A ::ₘ Γ, Δ⟩ A) :=
        wellScoped_of_noBoundOrQuantifiers
          (universalWitnessFormula_noBoundOrQuantifiers _ _) 0
      have hOpenScoped : WellScoped 0
          (Formula.openBinder A (universalWitnessFormula ⟨.all A ::ₘ Γ, Δ⟩ A)) :=
        openBinder_wellScoped hBodyScoped hWScoped
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildΓ : WellScopedContext
          (Formula.openBinder A (universalWitnessFormula ⟨.all A ::ₘ Γ, Δ⟩ A) ::ₘ Γ) :=
        wellScopedContext_cons hOpenScoped hΓ
      have hChildScoped : WellScopedSequent
          ⟨Formula.openBinder A (universalWitnessFormula ⟨.all A ::ₘ Γ, Δ⟩ A)
            ::ₘ Γ, Δ⟩ :=
        ⟨hChildΓ, hScoped.2⟩
      exact ⟨hRoot, ih (lemma16_line7 hRoot) hChildScoped⟩

-- Lemma 16の最終形。構成済みS₀-treeの全ノードがS₀であることをまとめる。
theorem lemma16 (tree : S0Tree S) (hScoped : WellScopedSequent S) :
    tree.nodes.AllNodesS₀ :=
  lemma16_allNodesS₀ tree.nodes tree.rootIsTrue hScoped

end PaperSemantics.Section3.LK
