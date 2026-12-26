import SecondOrderPropositionalLogic.Section3.Lemma16

namespace PaperLK.Section3.Formula

-- LKとLJは別の式型を持つため、LK式を構造に沿ってLJ式へ写す。
-- 否定・量化子を含め、式の構成子はそのまま保つ。
def toLJ : PaperLK.Section3.Formula → PaperLJ.Section3.Formula
  | .atom n => .atom n
  | .bound n => .bound n
  | .top => .top
  | .bot => .bot
  | .conj A B => .conj (toLJ A) (toLJ B)
  | .neg A => .neg (toLJ A)
  | .ex A => .ex (toLJ A)
  | .all A => .all (toLJ A)

@[simp] theorem toLJ_freeVars (A : PaperLK.Section3.Formula) :
    (toLJ A).freeVars = A.freeVars := by
  induction A with
  | atom n => rfl
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLJ, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ihA, ihB]
  | neg A ih =>
      simp [toLJ, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]
  | ex A ih =>
      simp [toLJ, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]
  | all A ih =>
      simp [toLJ, PaperLK.Section3.Formula.freeVars,
        PaperLJ.Section3.Formula.freeVars, ih]

theorem toLJ_shiftBound (amount cutoff : Nat) (A : PaperLK.Section3.Formula) :
    toLJ (Formula.shiftBound amount cutoff A) =
      PaperLJ.Section3.Formula.shiftBound amount cutoff (toLJ A) := by
  induction A generalizing cutoff with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n <;>
        simp [toLJ, PaperLK.Section3.Formula.shiftBound,
          PaperLJ.Section3.Formula.shiftBound, h]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp [toLJ, PaperLK.Section3.Formula.shiftBound,
        PaperLJ.Section3.Formula.shiftBound, ihA, ihB]
  | neg A ih =>
      simp [toLJ, PaperLK.Section3.Formula.shiftBound,
        PaperLJ.Section3.Formula.shiftBound, ih]
  | ex A ih =>
      simp [toLJ, PaperLK.Section3.Formula.shiftBound,
        PaperLJ.Section3.Formula.shiftBound, ih]
  | all A ih =>
      simp [toLJ, PaperLK.Section3.Formula.shiftBound,
        PaperLJ.Section3.Formula.shiftBound, ih]

-- de Bruijn indexで変数を開く操作と式変換が可換であることを示す。
-- 量化子規則の前提をLJ式へ移すときに用いる。
theorem toLJ_openAux (depth : Nat) (replacement A : PaperLK.Section3.Formula) :
    toLJ (Formula.openAux depth replacement A) =
      PaperLJ.Section3.Formula.openAux depth (toLJ replacement) (toLJ A) := by
  induction A generalizing depth with
  | atom n =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux]
  | bound n =>
      by_cases hEq : n = depth
      · simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux,
          toLJ_shiftBound, hEq]
      · by_cases hLt : depth < n
        · simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux,
            hEq, hLt]
        · simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux,
            hEq, hLt]
  | top =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux]
  | bot =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux]
  | conj A B ihA ihB =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux, ihA, ihB]
  | neg A ih =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux, ih]
  | ex A ih =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux, ih]
  | all A ih =>
      simp [toLJ, Formula.openAux, PaperLJ.Section3.Formula.openAux, ih]

@[simp] theorem toLJ_openBinder (body replacement : PaperLK.Section3.Formula) :
    toLJ (Formula.openBinder body replacement) =
      PaperLJ.Section3.Formula.openBinder (toLJ body) (toLJ replacement) := by
  simp [Formula.openBinder, PaperLJ.Section3.Formula.openBinder, toLJ_openAux]

end PaperLK.Section3.Formula

namespace PaperSemantics.Section3.Lemma17

open PaperSemantics.Section3.LK

-- 証明中の長い型名を読みやすくするための略記。
abbrev LKFormula := PaperLK.Section3.Formula
abbrev LJFormula := PaperLJ.Section3.Formula
abbrev LKSequent := PaperSemantics.Section3.LK.Sequent
abbrev LJProof := PaperLJ.Section3.LJ

-- LKの右辺にある各式を否定し、LJの左辺に並べる。
def negatedSuccedent (Δ : Multiset LKFormula) : Multiset LJFormula :=
  Δ.map fun A => PaperLJ.Section3.Formula.neg (PaperLK.Section3.Formula.toLJ A)

-- LKシークエント Γ ⇒ Δ をLJで扱う左辺 Γ* に変換する。
-- 左辺の式と右辺を否定した式の多重集合を足し合わせる。
def starAntecedent (Γ Δ : Multiset LKFormula) : Multiset LJFormula :=
  Γ.map PaperLK.Section3.Formula.toLJ + negatedSuccedent Δ

-- 複数の量化子prefixを作る関数群。PrefixKindで全称・存在のどちらを追加するか選ぶ。
def wrapEx : Nat → LJFormula → LJFormula
  | 0, A => A
  | n + 1, A => .ex (wrapEx n A)

def wrapAllLJ : Nat → LJFormula → LJFormula
  | 0, A => A
  | n + 1, A => .all (wrapAllLJ n A)

inductive PrefixKind where
  | universal
  | existential

-- kindに応じた量化子をn個追加する。openPrefixは対応するprefixを新鮮な名前で開く。
def wrapPrefix (kind : PrefixKind) : Nat → LKFormula → LKFormula
  | 0, A => A
  | n + 1, A =>
      match kind with
      | .universal => .all (wrapPrefix kind n A)
      | .existential => .ex (wrapPrefix kind n A)

def openPrefix (kind : PrefixKind) : List Nat → LKFormula → LKFormula
  | [], A => A
  | q :: qs, A =>
      match kind, A with
      | .universal, .all body =>
          openPrefix kind qs (PaperLK.Section3.Formula.openBinder body (.atom q))
      | .existential, .ex body =>
          openPrefix kind qs (PaperLK.Section3.Formula.openBinder body (.atom q))
      | _, _ => A

def wrapExLK : Nat → LKFormula → LKFormula
  | 0, A => A
  | n + 1, A => .ex (wrapExLK n A)

def wrapExLJ : Nat → LJFormula → LJFormula
  | 0, A => A
  | n + 1, A => .ex (wrapExLJ n A)

def openAllPrefixLJ : List Nat → LJFormula → LJFormula
  | [], A => A
  | q :: qs, .all body =>
      openAllPrefixLJ qs (PaperLJ.Section3.Formula.openBinder body (.atom q))
  | _ :: _, A => A

def openExPrefixLJ : List Nat → LJFormula → LJFormula
  | [], A => A
  | q :: qs, .ex body =>
      openExPrefixLJ qs (PaperLJ.Section3.Formula.openBinder body (.atom q))
  | _ :: _, A => A

private theorem replaceFreeAtomWithBound_wellScoped (q index depth ambient : Nat)
    (A : LKFormula) (hA : WellScoped (depth + ambient) A)
    (hIndex : index < ambient) :
    WellScoped (depth + ambient)
      (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index depth A) := by
  induction A generalizing ambient depth with
  | atom n =>
      by_cases hEq : n = q
      · simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound, hEq]
        exact .bound (by omega)
      · simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound, hEq] using
          (WellScoped.atom (depth := depth + ambient))
  | bound n =>
      cases hA with
      | bound hn =>
          simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound] using
            (WellScoped.bound hn)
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

-- 式を使える束縛環境の深さを増やしてもwellScoped性は保たれる。
private theorem wellScoped_weaken (A : LKFormula) {small large : Nat}
    (hLE : small ≤ large) (hA : WellScoped small A) :
    WellScoped large A := by
  induction hA generalizing large with
  | atom => exact .atom
  | bound h => exact .bound (Nat.lt_of_lt_of_le h hLE)
  | top => exact .top
  | bot => exact .bot
  | conj hA hB ihA ihB => exact .conj (ihA hLE) (ihB hLE)
  | neg hA ih => exact .neg (ih hLE)
  | ex hA ih => exact .ex (ih (by omega))
  | all hA ih => exact .all (ih (by omega))

-- 置換を行ったあと、指定した自由変数を束縛変数として見直しても評価が対応する。
private theorem openAux_reabstract (index depth q : Nat) (A : LKFormula)
    (hA : WellScoped depth A) :
    PaperLK.Section3.Formula.openAux (index + depth) (.atom q)
      (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index depth A) = A := by
  induction A generalizing depth with
  | atom n =>
      by_cases hEq : n = q <;>
        simp [PaperLK.Section3.Formula.openAux,
          PaperLK.Section3.Formula.replaceFreeAtomWithBound,
          PaperLK.Section3.Formula.shiftBound, hEq]
  | bound n =>
      cases hA with
      | bound hn =>
          have hTargetNe : n ≠ index + depth := by omega
          have hTargetNotLt : ¬ index + depth < n := by omega
          simp [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            hTargetNe, hTargetNotLt]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          simp only [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            ihA depth hA, ihB depth hB]
  | neg A ih =>
      cases hA with
      | neg hA =>
          simp [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound, ih depth hA]
  | ex A ih =>
      cases hA with
      | ex hA =>
          simpa [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            congrArg PaperLK.Section3.Formula.ex (ih (depth + 1) hA)
  | all A ih =>
      cases hA with
      | all hA =>
          simpa [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            congrArg PaperLK.Section3.Formula.all (ih (depth + 1) hA)

-- 自由原子の置換とopenAuxの順序を入れ替えるための補題。
private theorem openAux_replace_commute (q r target depth index : Nat)
    (A : LKFormula) (hneq : r ≠ q) (hIndex : index < target)
    (hA : WellScoped (target + 1 + depth) A) :
    PaperLK.Section3.Formula.openAux (target + depth) (.atom q)
        (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index depth A) =
      PaperLK.Section3.Formula.replaceFreeAtomWithBound r index depth
        (PaperLK.Section3.Formula.openAux (target + depth) (.atom q) A) := by
  induction A generalizing depth with
  | atom n =>
      by_cases hr : n = r <;> by_cases hq : n = q
      · exact False.elim (hneq (hr.symm.trans hq))
      · have hlt : index + depth < target + depth := by omega
        have hNe : index + depth ≠ target + depth := by omega
        have hNotLt : ¬ target + depth < index + depth := by omega
        have hIndexNe : index ≠ target := by omega
        simp [PaperLK.Section3.Formula.openAux,
          PaperLK.Section3.Formula.replaceFreeAtomWithBound, hr,
          hNotLt, hIndexNe]
      · have hqr : q ≠ r := Ne.symm hneq
        simp [PaperLK.Section3.Formula.openAux,
          PaperLK.Section3.Formula.replaceFreeAtomWithBound, hq, hqr]
      · simp [PaperLK.Section3.Formula.openAux,
          PaperLK.Section3.Formula.replaceFreeAtomWithBound, hr]
  | bound n =>
      cases hA with
      | bound hn =>
          by_cases hEq : n = target + depth
          · simp [PaperLK.Section3.Formula.openAux,
              PaperLK.Section3.Formula.replaceFreeAtomWithBound,
              PaperLK.Section3.Formula.shiftBound, hEq, Ne.symm hneq]
          · by_cases hLt : target + depth < n
            · simp [PaperLK.Section3.Formula.openAux,
                PaperLK.Section3.Formula.replaceFreeAtomWithBound, hEq, hLt]
            · simp [PaperLK.Section3.Formula.openAux,
                PaperLK.Section3.Formula.replaceFreeAtomWithBound, hEq, hLt]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      cases hA with
      | conj hA hB =>
          simp only [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            ihA depth hA,
            ihB depth hB]
  | neg A ih =>
      cases hA with
      | neg hA =>
          simpa [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound] using
            congrArg PaperLK.Section3.Formula.neg
              (ih depth hA)
  | ex A ih =>
      cases hA with
      | ex hA =>
          simpa [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            congrArg PaperLK.Section3.Formula.ex
              (ih (depth := depth + 1)
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
                )
  | all A ih =>
      cases hA with
      | all hA =>
          simpa [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.replaceFreeAtomWithBound,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            congrArg PaperLK.Section3.Formula.all
              (ih (depth := depth + 1)
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA)
                )

-- openAuxと複数の新鮮変数の束縛化を交換する。prefix変換の証明に使う。
private theorem openAux_renameFreshVarsToBound (q target : Nat) (names : List Nat)
    (index : Nat) (A : LKFormula) (hNames : ∀ r ∈ names, r ≠ q)
    (hIndex : names = [] ∨ index < target) (hA : WellScoped (target + 1) A) :
    PaperLK.Section3.Formula.openAux target (.atom q)
        (PaperLK.Section3.Formula.renameFreshVarsToBound names index A) =
      PaperLK.Section3.Formula.renameFreshVarsToBound names index
        (PaperLK.Section3.Formula.openAux target (.atom q) A) := by
  induction names generalizing index A with
  | nil => rfl
  | cons r names ih =>
      have hIndexLt : index < target := by
        rcases hIndex with hNil | hLt
        · simp at hNil
        · exact hLt
      have hrq : r ≠ q := hNames r (by simp)
      have hTailNames : ∀ s ∈ names, s ≠ q := by
        intro s hs
        exact hNames s (by simp [hs])
      have hReplaced : WellScoped (target + 1)
          (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index 0 A) :=
        by
          simpa [Nat.zero_add] using
            replaceFreeAtomWithBound_wellScoped r index 0 (target + 1) A
              (by simpa using hA) (by omega)
      have hComm := openAux_replace_commute q r target 0 index A hrq hIndexLt
        (by simpa using hA)
      simp only [PaperLK.Section3.Formula.renameFreshVarsToBound]
      calc
        PaperLK.Section3.Formula.openAux target (.atom q)
            (PaperLK.Section3.Formula.renameFreshVarsToBound names (index - 1)
              (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index 0 A)) =
          PaperLK.Section3.Formula.renameFreshVarsToBound names (index - 1)
            (PaperLK.Section3.Formula.openAux target (.atom q)
              (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index 0 A)) :=
          ih (index - 1) (PaperLK.Section3.Formula.replaceFreeAtomWithBound
            r index 0 A) hTailNames (by right; omega) hReplaced
        _ = PaperLK.Section3.Formula.renameFreshVarsToBound names (index - 1)
            (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index 0
              (PaperLK.Section3.Formula.openAux target (.atom q) A)) := by
          exact congrArg
            (PaperLK.Section3.Formula.renameFreshVarsToBound names (index - 1))
            (by simpa using hComm)

-- 量化子を開く操作とwrapPrefixとの関係を示す補助補題。
private theorem openAux_wrapPrefix (kind : PrefixKind) (n depth q : Nat)
    (A : LKFormula) :
    PaperLK.Section3.Formula.openAux depth (.atom q) (wrapPrefix kind n A) =
      wrapPrefix kind n (PaperLK.Section3.Formula.openAux (depth + n) (.atom q) A) := by
  cases kind with
  | universal =>
      induction n generalizing A depth q with
      | zero =>
          simp [wrapPrefix]
      | succ n ih =>
          simp only [wrapPrefix, PaperLK.Section3.Formula.openAux]
          rw [ih (depth + 1) q A]
          congr 1
          simp [Nat.add_comm, Nat.add_left_comm]
  | existential =>
      induction n generalizing A depth q with
      | zero =>
          simp [wrapPrefix]
      | succ n ih =>
          simp only [wrapPrefix, PaperLK.Section3.Formula.openAux]
          rw [ih (depth + 1) q A]
          congr 1
          simp [Nat.add_comm, Nat.add_left_comm]

private theorem openBinder_wrapPrefix (kind : PrefixKind) (n q : Nat)
    (A : LKFormula) :
    PaperLK.Section3.Formula.openBinder (wrapPrefix kind n A) (.atom q) =
      wrapPrefix kind n (PaperLK.Section3.Formula.openAux n (.atom q) A) := by
  simpa [PaperLK.Section3.Formula.openBinder] using
    (openAux_wrapPrefix kind n 0 q A)

private theorem openPrefix_cons_wrapPrefix (kind : PrefixKind) (q : Nat)
    (names : List Nat) (A : LKFormula) :
    openPrefix kind (q :: names) (wrapPrefix kind (names.length + 1) A) =
      openPrefix kind names
        (wrapPrefix kind names.length
          (PaperLK.Section3.Formula.openAux names.length (.atom q) A)) := by
  cases kind <;>
    simp [openPrefix, wrapPrefix, openBinder_wrapPrefix]

-- 新鮮変数でprefixを開き、束縛変数へ戻すと元のprefixに戻ることを示す。
private theorem openPrefix_roundtrip (kind : PrefixKind) (names : List Nat)
    (A : LKFormula) (hA : WellScoped 0 A) (hNodup : names.Nodup) :
    openPrefix kind names
      (wrapPrefix kind names.length
        (PaperLK.Section3.Formula.renameFreshVariablesToBound names A)) = A := by
  induction names generalizing A with
  | nil => rfl
  | cons q names ih =>
      have hTailNodup := List.nodup_cons.mp hNodup |>.2
      have hqNotTail : ∀ r ∈ names, r ≠ q := by
        intro r hr
        have hqNotMem : q ∉ names := (List.nodup_cons.mp hNodup).1
        intro hEq
        exact hqNotMem (hEq ▸ hr)
      have hAWeakened : WellScoped (names.length + 1) A :=
        wellScoped_weaken A (by omega) hA
      have hScopedReplaced : WellScoped (names.length + 1)
          (PaperLK.Section3.Formula.replaceFreeAtomWithBound q names.length 0 A) :=
        by
          simpa [Nat.zero_add] using
            replaceFreeAtomWithBound_wellScoped q names.length 0 (names.length + 1) A
              (by simpa using hAWeakened) (by omega)
      have hRename :
          PaperLK.Section3.Formula.renameFreshVariablesToBound (q :: names) A =
            PaperLK.Section3.Formula.renameFreshVarsToBound names (names.length - 1)
              (PaperLK.Section3.Formula.replaceFreeAtomWithBound
                q names.length 0 A) := by
        simp [PaperLK.Section3.Formula.renameFreshVariablesToBound,
          PaperLK.Section3.Formula.renameFreshVarsToBound]
      have hOpen :
          PaperLK.Section3.Formula.openAux names.length (.atom q)
            (PaperLK.Section3.Formula.renameFreshVariablesToBound (q :: names) A) =
              PaperLK.Section3.Formula.renameFreshVariablesToBound names A := by
        rw [hRename]
        have hCommute := openAux_renameFreshVarsToBound q names.length names
          (names.length - 1)
          (PaperLK.Section3.Formula.replaceFreeAtomWithBound
            q names.length 0 A) hqNotTail
          (by
            by_cases hNil : names = []
            · exact Or.inl hNil
            · exact Or.inr (by
                have hPos : 0 < names.length := by
                  cases names with
                  | nil => contradiction
                  | cons r rs => simp
                omega))
          hScopedReplaced
        calc
          PaperLK.Section3.Formula.openAux names.length (.atom q)
              (PaperLK.Section3.Formula.renameFreshVarsToBound names
                (names.length - 1)
                (PaperLK.Section3.Formula.replaceFreeAtomWithBound
                  q names.length 0 A)) =
            PaperLK.Section3.Formula.renameFreshVarsToBound names
              (names.length - 1)
              (PaperLK.Section3.Formula.openAux names.length (.atom q)
                (PaperLK.Section3.Formula.replaceFreeAtomWithBound
                  q names.length 0 A)) := by
                simpa [Nat.add_zero] using hCommute
          _ = PaperLK.Section3.Formula.renameFreshVariablesToBound names A := by
            simpa [PaperLK.Section3.Formula.renameFreshVariablesToBound] using
              congrArg
                (PaperLK.Section3.Formula.renameFreshVarsToBound names
                  (names.length - 1))
                (by
                  simpa [Nat.add_zero] using
                    openAux_reabstract names.length 0 q A hA)
      simp only [List.length_cons]
      rw [openPrefix_cons_wrapPrefix kind q names
        (PaperLK.Section3.Formula.renameFreshVariablesToBound (q :: names) A)]
      rw [hOpen]
      exact ih A hA hTailNodup

@[simp] private theorem freeVars_wrapAllLJ (n : Nat) (A : LJFormula) :
    (wrapAllLJ n A).freeVars = A.freeVars := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [wrapAllLJ, PaperLJ.Section3.Formula.freeVars] using ih

@[simp] private theorem toLJ_wrapAll (n : Nat) (A : LKFormula) :
    PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n A) =
      wrapAllLJ n (PaperLK.Section3.Formula.toLJ A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [PaperLK.Section3.Formula.wrapAll, wrapAllLJ,
        PaperLK.Section3.Formula.toLJ, ih]

-- LJ側でも、すでにprefixで閉じた原子式や⊤は、さらにopenAuxしても変化しない。
private theorem openAux_wrapAllLJ_atom (n depth p q : Nat) :
    PaperLJ.Section3.Formula.openAux depth (.atom q)
        (wrapAllLJ n (.atom p)) = wrapAllLJ n (.atom p) := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih =>
      simp only [wrapAllLJ, PaperLJ.Section3.Formula.openAux]
      rw [ih]

private theorem openAux_wrapAllLJ_top (n depth q : Nat) :
    PaperLJ.Section3.Formula.openAux depth (.atom q) (wrapAllLJ n .top) =
      wrapAllLJ n .top := by
  induction n generalizing depth with
  | zero => rfl
  | succ n ih =>
      simp only [wrapAllLJ, PaperLJ.Section3.Formula.openAux]
      rw [ih]

-- LJの左辺に多重集合全体を弱化で追加するための補題。
private theorem lj_weakenLeftMultiset {Γ : Multiset LJFormula}
    {Δ : Option LJFormula} (h : LJProof Γ Δ) (Ξ : Multiset LJFormula) :
    LJProof (Ξ + Γ) Δ := by
  induction Ξ using Multiset.induction_on with
  | empty => simpa using h
  | @cons A Ξ ih =>
      simpa [Multiset.cons_add, add_assoc] using
        (PaperLJ.Section3.LJ.weakeningLeft (A := A) ih)

private theorem lj_weakenToContext {A : LJFormula} {Γ : Multiset LJFormula}
    (hA : A ∈ Γ) (h : LJProof (A ::ₘ 0) none) : LJProof Γ none := by
  rcases Multiset.exists_cons_of_mem hA with ⟨Ξ, hΞ⟩
  rw [hΞ]
  have h' := lj_weakenLeftMultiset h Ξ
  have hEq : Ξ + (A ::ₘ 0) = A ::ₘ Ξ := by
    rw [add_comm, Multiset.cons_add, zero_add]
  exact hEq ▸ h'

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

private theorem wrapAll_atom_eval (v : Valuation) (boundEnv : Nat → Bool)
    (n p : Nat) :
    evalWith v boundEnv (PaperLK.Section3.Formula.wrapAll n (.atom p)) = v p := by
  induction n generalizing boundEnv with
  | zero => rfl
  | succ n ih =>
      simp only [PaperLK.Section3.Formula.wrapAll, evalWith]
      rw [ih, ih]
      cases v p <;> rfl

private theorem binderEnv_allFalse (n : Nat) :
    PaperSemantics.Section3.LK.binderEnv (List.replicate n false)
      (fun _ => false) = fun _ => false := by
  funext k
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, PaperSemantics.Section3.LK.binderEnv]
      have hEnv : (fun i => if i = 0 then false else false) = fun _ => false := by
        funext i
        split <;> rfl
      rw [hEnv]
      exact ih k

private theorem wrapAll_bot_eval_false (v : Valuation) (boundEnv : Nat → Bool)
    (n : Nat) :
    evalWith v boundEnv (PaperLK.Section3.Formula.wrapAll n .bot) = false := by
  induction n generalizing boundEnv with
  | zero => rfl
  | succ n ih =>
      simp [PaperLK.Section3.Formula.wrapAll, evalWith, ih]

private theorem wrapAll_bound_eval_false (v : Valuation) (n k : Nat) :
    evalWith v (fun _ => false) (PaperLK.Section3.Formula.wrapAll n (.bound k)) =
      false := by
  by_contra h
  have hTrue :
      evalWith v (fun _ => false) (PaperLK.Section3.Formula.wrapAll n (.bound k)) =
        true := by
    cases hEval : evalWith v (fun _ => false)
        (PaperLK.Section3.Formula.wrapAll n (.bound k)) <;> simp_all
  have hAssignments :=
    (PaperSemantics.Section3.LK.evalWith_wrapAll_true_iff_assignments
      v (fun _ => false) n (.bound k)).mp hTrue
  have hAllFalse := hAssignments (List.replicate n false) (by simp)
  rw [binderEnv_allFalse] at hAllFalse
  simp [evalWith] at hAllFalse

-- 葉に現れるuniversal-prime式の形を分解し、後続の葉ケースを有限個に整理する。
-- 全称prefix付き⊥やbound式は、空環境では真にならないことを先に除外する。
private theorem universalPrime_decompose (A : LKFormula)
    (h : IsUniversalPrimeFormula A) :
    ∃ n Q, A = PaperLK.Section3.Formula.wrapAll n Q ∧ IsPrimeFormula Q := by
  induction h with
  | prime hPrime =>
      exact ⟨0, _, by simp [PaperLK.Section3.Formula.wrapAll], hPrime⟩
  | @all A hA ih =>
      obtain ⟨n, Q, rfl, hPrime⟩ := ih
      exact ⟨n + 1, Q, by simp [PaperLK.Section3.Formula.wrapAll], hPrime⟩

-- S₀-treeの葉では、⊥・全称prefix付き⊤・左右に共通する原子式のいずれかがある。
private theorem primeLeafAlternatives (S : LKSequent)
    (hPrime : IsSemiprimeSequent S) (hS0 : IsS₀ S)
    (hScoped : WellScopedSequent S) :
    PaperLK.Section3.Formula.bot ∈ S.antecedent ∨
      (∃ n, PaperLK.Section3.Formula.wrapAll n .top ∈ S.succedent) ∨
      (∃ p n, PaperLK.Section3.Formula.atom p ∈ S.antecedent ∧
        PaperLK.Section3.Formula.wrapAll n (.atom p) ∈ S.succedent) := by
  classical
  by_cases hBot : PaperLK.Section3.Formula.bot ∈ S.antecedent
  · exact Or.inl hBot
  · right
    let v : Valuation := fun p =>
      if PaperLK.Section3.Formula.atom p ∈ S.antecedent then true else false
    have hLeft : antecedentTrue v S.antecedent := by
      intro C hC
      have hCPrime := hPrime.1 C hC
      cases C with
      | atom p => simp [evalWith, v, hC]
      | top => simp [evalWith]
      | bot => exact False.elim (hBot hC)
      | bound n =>
          have hCScoped := hScoped.1 (.bound n) hC
          cases hCScoped with
          | bound hBound => omega
      | conj A B => cases hCPrime
      | neg A => cases hCPrime
      | ex A => cases hCPrime
      | all A => cases hCPrime
    obtain ⟨C, hC, hCTrue⟩ := hS0 v hLeft
    have hUniversal := hPrime.2 C hC
    obtain ⟨n, Q, hEq, hQPrime⟩ := universalPrime_decompose C hUniversal
    have hCMem : PaperLK.Section3.Formula.wrapAll n Q ∈ S.succedent :=
      hEq ▸ hC
    have hCTrue' :
        evalWith v (fun _ => false)
          (PaperLK.Section3.Formula.wrapAll n Q) = true := by
      rw [← hEq]
      exact hCTrue
    have hCScoped : WellScoped 0 (PaperLK.Section3.Formula.wrapAll n Q) :=
      hScoped.2 _ hCMem
    have hQScoped := wellScoped_unwrapAll n 0 hCScoped
    cases Q with
    | top =>
        exact Or.inl ⟨n, hCMem⟩
    | bot =>
        have hFalse := wrapAll_bot_eval_false v (fun _ => false) n
        rw [hFalse] at hCTrue'
        contradiction
    | atom p =>
        have hEval : v p = true := by
          simpa [wrapAll_atom_eval] using hCTrue'
        have hAtom : PaperLK.Section3.Formula.atom p ∈ S.antecedent := by
          simpa [v] using hEval
        exact Or.inr ⟨p, n, hAtom, hCMem⟩
    | bound k =>
        have hFalse := wrapAll_bound_eval_false v n k
        rw [hFalse] at hCTrue'
        contradiction
    | conj A B => cases hQPrime
    | neg A => cases hQPrime
    | ex A => cases hQPrime
    | all A => cases hQPrime

-- n個の全称量化子で囲んだ⊤を、LJの全称右規則で証明する。
private theorem lj_allRight_top (n : Nat) :
    LJProof 0 (some (wrapAllLJ n .top)) := by
  induction n with
  | zero => simpa [wrapAllLJ] using
      PaperLJ.Section3.LJ.topRight
  | succ n ih =>
      have hopen :
          PaperLJ.Section3.Formula.openBinder
              (wrapAllLJ n .top) (.atom 0) = wrapAllLJ n .top := by
        simpa [PaperLJ.Section3.Formula.openBinder] using
          openAux_wrapAllLJ_top n 0 0
      have hPrem : LJProof 0
          (some (PaperLJ.Section3.Formula.openBinder
            (wrapAllLJ n .top) (.atom 0))) := by
        simpa [hopen] using ih
      have hAll := PaperLJ.Section3.LJ.allRight hPrem
        (by simp [PaperLJ.Section3.Formula.freeVars])
        (by simp)
      simpa [wrapAllLJ] using hAll

-- 新鮮変数qs上で原子式pを各段階で導入し、全称prefixを閉じる補助証明。
private theorem lj_allRight_atom (p : Nat) (n : Nat) (qs : List Nat)
    (hLen : qs.length = n) (hFresh : ∀ q ∈ qs, q ≠ p) :
    LJProof (PaperLJ.Section3.Formula.atom p ::ₘ 0)
      (some (wrapAllLJ n (.atom p))) := by
  induction n generalizing qs with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      simpa [wrapAllLJ] using
        PaperLJ.Section3.LJ.identity (.atom p)
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by simp only [List.length_cons] at hLen; omega
          have hq : q ≠ p := hFresh q (by simp)
          have hPrev := ih qs hTail (by
            intro r hr
            exact hFresh r (by simp [hr]))
          have hopen :
              PaperLJ.Section3.Formula.openBinder
                      (wrapAllLJ n (.atom p)) (.atom q) =
                    wrapAllLJ n (.atom p) := by
                simpa [PaperLJ.Section3.Formula.openBinder] using
                  openAux_wrapAllLJ_atom n 0 p q
          have hPrem : LJProof (PaperLJ.Section3.Formula.atom p ::ₘ 0)
              (some (PaperLJ.Section3.Formula.openBinder
                    (wrapAllLJ n (.atom p)) (.atom q))) := by
            simpa [hopen] using hPrev
          have hAll := PaperLJ.Section3.LJ.allRight hPrem
            (by simpa [PaperLJ.Section3.Formula.freeVars] using hq)
            (by
              intro C hC
              rcases Multiset.mem_cons.mp hC with hEq | hEmpty
              · subst C
                simpa [PaperLJ.Section3.Formula.freeVars] using hq
              · simp at hEmpty)
          simpa [wrapAllLJ] using hAll

private theorem freeVars_openAux_subset (depth q : Nat) (A : LKFormula) :
    (PaperLK.Section3.Formula.openAux depth (.atom q) A).freeVars ⊆
      A.freeVars ∪ {q} := by
  induction A generalizing depth with
  | atom n => simp [PaperLK.Section3.Formula.openAux, PaperLK.Section3.Formula.freeVars]
  | bound n =>
      by_cases hEq : n = depth
      · subst n
        simp [PaperLK.Section3.Formula.openAux,
          PaperLK.Section3.Formula.freeVars,
          PaperLK.Section3.Formula.shiftBound]
      · by_cases hLt : depth < n <;>
          simp [PaperLK.Section3.Formula.openAux,
            PaperLK.Section3.Formula.freeVars, hEq, hLt]
  | top => simp [PaperLK.Section3.Formula.openAux, PaperLK.Section3.Formula.freeVars]
  | bot => simp [PaperLK.Section3.Formula.openAux, PaperLK.Section3.Formula.freeVars]
  | conj A B ihA ihB =>
      simp only [PaperLK.Section3.Formula.openAux,
        PaperLK.Section3.Formula.freeVars]
      apply Finset.union_subset
      · exact (ihA depth).trans (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
          · exact Finset.mem_union.mpr (Or.inr hx))
      · exact (ihB depth).trans (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
          · exact Finset.mem_union.mpr (Or.inr hx))
  | neg A ih =>
      simpa [PaperLK.Section3.Formula.openAux,
        PaperLK.Section3.Formula.freeVars] using ih depth
  | ex A ih =>
      simpa [PaperLK.Section3.Formula.openAux,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)
  | all A ih =>
      simpa [PaperLK.Section3.Formula.openAux,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)

@[simp] private theorem freeVars_wrapAllLK (n : Nat) (A : LKFormula) :
    (PaperLK.Section3.Formula.wrapAll n A).freeVars = A.freeVars := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa [PaperLK.Section3.Formula.wrapAll,
        PaperLK.Section3.Formula.freeVars] using ih

private theorem freeVars_openBinder_subset (q : Nat) (A : LKFormula) :
    (PaperLK.Section3.Formula.openBinder A (.atom q)).freeVars ⊆
      A.freeVars ∪ {q} := by
  simpa [PaperLK.Section3.Formula.openBinder] using
    freeVars_openAux_subset 0 q A

private theorem freeVars_replaceFreeAtomWithBound_subset
    (q index depth : Nat) (A : LKFormula) :
    (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index depth A).freeVars
      ⊆ A.freeVars := by
  induction A generalizing depth with
  | atom n =>
      by_cases hEq : n = q <;>
        simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
          PaperLK.Section3.Formula.freeVars, hEq]
  | bound n =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | top =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | bot =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | conj A B ihA ihB =>
      simp only [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
      exact Finset.union_subset_union (ihA depth) (ihB depth)
  | neg A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih depth
  | ex A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)
  | all A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)

-- 自由変数の集合が、openAuxやfresh variableの束縛化でどのように変わるかを追跡する。
-- 以下の補題は、開く・名前を束縛する操作の前後で自由変数の範囲を追跡する。
private theorem target_not_free_after_replace
    (q index depth : Nat) (A : LKFormula) :
    q ∉ (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index depth A).freeVars := by
  induction A generalizing depth with
  | atom n =>
      by_cases hEq : n = q
      · simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
          PaperLK.Section3.Formula.freeVars, hEq]
      · simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
          PaperLK.Section3.Formula.freeVars, hEq, Ne.symm hEq]
  | bound n =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | top =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | bot =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars]
  | conj A B ihA ihB =>
      simp [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars, ihA depth, ihB depth]
  | neg A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih depth
  | ex A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)
  | all A ih =>
      simpa [PaperLK.Section3.Formula.replaceFreeAtomWithBound,
        PaperLK.Section3.Formula.freeVars] using ih (depth + 1)

private theorem freeVars_renameFreshVarsToBound_subset
    (names : List Nat) (index : Nat) (A : LKFormula) :
    (PaperLK.Section3.Formula.renameFreshVarsToBound names index A).freeVars
      ⊆ A.freeVars := by
  induction names generalizing index A with
  | nil => simp [PaperLK.Section3.Formula.renameFreshVarsToBound]
  | cons q names ih =>
      simp only [PaperLK.Section3.Formula.renameFreshVarsToBound]
      exact (ih (index - 1)
        (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index 0 A)).trans
        (freeVars_replaceFreeAtomWithBound_subset q index 0 A)

private theorem name_not_free_after_renameFreshVarsToBound
    (names : List Nat) (index q : Nat) (A : LKFormula)
    (hq : q ∈ names) :
    q ∉ (PaperLK.Section3.Formula.renameFreshVarsToBound names index A).freeVars := by
  induction names generalizing index A with
  | nil => simp at hq
  | cons r names ih =>
      simp only [List.mem_cons] at hq
      simp only [PaperLK.Section3.Formula.renameFreshVarsToBound]
      rcases hq with hqr | hq
      · subst r
        intro hFree
        have hSubset := freeVars_renameFreshVarsToBound_subset
          names (index - 1)
          (PaperLK.Section3.Formula.replaceFreeAtomWithBound q index 0 A) hFree
        exact target_not_free_after_replace q index 0 A hSubset
      · exact ih (index - 1)
          (PaperLK.Section3.Formula.replaceFreeAtomWithBound r index 0 A) hq

private theorem openPrefix_universal_eq_openAllPrefix
    (qs : List Nat) (A : LKFormula) :
    openPrefix PrefixKind.universal qs A =
      PaperLK.Section3.Formula.openAllPrefix qs A := by
  induction qs generalizing A with
  | nil => rfl
  | cons q qs ih =>
      cases A <;> simp [openPrefix, PaperLK.Section3.Formula.openAllPrefix, ih]

private theorem wrapPrefix_universal_eq_wrapAll (n : Nat) (A : LKFormula) :
    wrapPrefix PrefixKind.universal n A =
      PaperLK.Section3.Formula.wrapAll n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [wrapPrefix, PaperLK.Section3.Formula.wrapAll, ih]

-- n重の全称prefixを個別の全称左規則で閉じる。openPrefixした前提から元の式を得る。
private theorem lj_allLeft_openPrefix {qs : List Nat} {A : LKFormula}
    {Γ : Multiset LJFormula} {Δ : Option LJFormula}
    (hPrefix : PaperSemantics.Section3.LK.HasUniversalPrefix qs.length A)
    (h : LJProof
      (PaperLK.Section3.Formula.toLJ
        (openPrefix PrefixKind.universal qs A) ::ₘ Γ) Δ) :
    LJProof (PaperLK.Section3.Formula.toLJ A ::ₘ Γ) Δ := by
  induction qs generalizing A with
  | nil => simpa [openPrefix] using h
  | cons q qs ih =>
      cases hPrefix with
      | succ hBody =>
          rename_i B
          have hOpened := ih (A := PaperLK.Section3.Formula.openBinder B (.atom q))
            (PaperSemantics.Section3.LK.openBinder_preserves_universalPrefix hBody)
            (by simpa [openPrefix] using h)
          have hOpened' : LJProof
              (PaperLJ.Section3.Formula.openBinder
                (PaperLK.Section3.Formula.toLJ B)
                (PaperLJ.Section3.Formula.atom q) ::ₘ Γ) Δ := by
            simpa [PaperLK.Section3.Formula.toLJ] using hOpened
          exact PaperLJ.Section3.LJ.allLeft hOpened'

-- openPrefixした式のLJ導出から、全称右規則をqsの要素ごとに適用してprefixを戻す。
-- 新鮮性とNodupにより、各固有変数条件を満たす。
private theorem lj_allRight_openPrefix {qs : List Nat} {A : LKFormula}
    {Γ : Multiset LJFormula}
    (hPrefix : PaperSemantics.Section3.LK.HasUniversalPrefix qs.length A)
    (hNodup : qs.Nodup)
    (hFreshA : ∀ q ∈ qs, q ∉ A.freeVars)
    (hFreshΓ : ∀ q ∈ qs, ∀ C ∈ Γ, q ∉ C.freeVars)
    (h : LJProof Γ
      (some (PaperLK.Section3.Formula.toLJ
        (openPrefix PrefixKind.universal qs A)))) :
    LJProof Γ (some (PaperLK.Section3.Formula.toLJ A)) := by
  induction qs generalizing A with
  | nil => simpa [openPrefix] using h
  | cons q qs ih =>
      cases hPrefix with
      | succ hBody =>
          rename_i B
          have hTailNodup := List.nodup_cons.mp hNodup |>.2
          have hQBody : q ∉ B.freeVars := hFreshA q (by simp)
          have hOpenedFreshA : ∀ r ∈ qs,
              r ∉ (PaperLK.Section3.Formula.openBinder B (.atom q)).freeVars := by
            intro r hr hMem
            have hSubset := freeVars_openBinder_subset q B hMem
            rcases Finset.mem_union.mp hSubset with hRB | hRq
            · exact hFreshA r (by simp [hr]) hRB
            · have hNe : r ≠ q := by
                intro hEq
                subst r
                exact (List.nodup_cons.mp hNodup).1 hr
              exact hNe (Finset.mem_singleton.mp hRq)
          have hOpenedFreshΓ : ∀ r ∈ qs, ∀ C ∈ Γ, r ∉ C.freeVars := by
            intro r hr C hC
            exact hFreshΓ r (by simp [hr]) C hC
          have hTail := ih
            (A := PaperLK.Section3.Formula.openBinder B (.atom q))
            (PaperSemantics.Section3.LK.openBinder_preserves_universalPrefix hBody)
            hTailNodup hOpenedFreshA hOpenedFreshΓ
            (by simpa [openPrefix] using h)
          have hTail' : LJProof Γ
              (some (PaperLJ.Section3.Formula.openBinder
                (PaperLK.Section3.Formula.toLJ B)
                (PaperLJ.Section3.Formula.atom q))) := by
            simpa [PaperLK.Section3.Formula.toLJ] using hTail
          have hAll := PaperLJ.Section3.LJ.allRight hTail'
            (by simpa using hQBody)
            (by
              intro C hC
              exact hFreshΓ q (by simp) C hC)
          simpa [PaperLK.Section3.Formula.toLJ] using hAll

-- Definition 14の6行目をLJ導出へ移すための変換。
-- 子で使われたline6 witnessを開き、存在右・全称左・全称右とcutで親の形に戻す。
private theorem lemma17_line6_conversion {n : Nat} {A : LKFormula}
    {Γ Δ : Multiset LKFormula}
    (hScoped : WellScopedSequent
      ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.ex A) ::ₘ Δ⟩)
    (hChild : LJProof
      (starAntecedent Γ
        (PaperLK.Section3.Formula.wrapAll n
          (PaperSemantics.Section3.LK.line6ExistentialFormula Γ Δ n A) ::ₘ Δ))
      none) :
    LJProof
      (starAntecedent Γ
        (PaperLK.Section3.Formula.wrapAll n (.ex A) ::ₘ Δ)) none := by
  classical
  let S : LKSequent := ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.ex A) ::ₘ Δ⟩
  let qs := PaperLK.Section3.Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := by
    dsimp [qs]
    exact PaperSemantics.Section3.LK.freshVars_length n _
  obtain ⟨Aplus, hShape⟩ :=
    PaperSemantics.Section3.LK.openAllPrefix_wrapAll_ex_shape n qs A hLen
  let W := PaperSemantics.Section3.LK.existentialWitnessFormula
    ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus
  let M := PaperLK.Section3.Formula.openBinder Aplus W
  let C := PaperSemantics.Section3.LK.line6ExistentialFormula Γ Δ n A
  have hC : C =
      PaperLK.Section3.Formula.renameFreshVariablesToBound qs M := by
    dsimp [C, PaperSemantics.Section3.LK.line6ExistentialFormula, W, qs, S]
    rw [hShape]
  have hMainScoped :
      WellScoped 0 (PaperLK.Section3.Formula.wrapAll n (.ex A)) :=
    hScoped.2 _ (by simp)
  have hOpenedScoped := PaperSemantics.Section3.LK.openAllPrefix_wellScoped
    qs (PaperLK.Section3.Formula.wrapAll n (.ex A)) hMainScoped
  rw [hShape] at hOpenedScoped
  have hAplusScoped : WellScoped 1 Aplus := by
    cases hOpenedScoped with
    | ex h => simpa using h
  have hWScoped : WellScoped 0 W :=
    wellScoped_of_noBoundOrQuantifiers
      (PaperSemantics.Section3.LK.existentialWitnessFormula_noBoundOrQuantifiers
        ⟨Γ, .ex Aplus ::ₘ Δ⟩ Aplus) 0
  have hMScoped : WellScoped 0 M :=
    PaperSemantics.Section3.LK.openBinder_wellScoped hAplusScoped hWScoped
  have hNodup : qs.Nodup := by
    dsimp [qs]
    exact PaperSemantics.Section3.LK.freshVars_nodup n _
  -- 子のwitnessをqsで開くとMになることを、開いて束縛し直すroundtrip補題で確認する。
  have hOpenChild :
      PaperLK.Section3.Formula.openAllPrefix qs
          (PaperLK.Section3.Formula.wrapAll n C) = M := by
    rw [hC]
    have hRoundTrip := openPrefix_roundtrip PrefixKind.universal qs M
      hMScoped hNodup
    rw [← hLen]
    simpa [openPrefix_universal_eq_openAllPrefix,
      wrapPrefix_universal_eq_wrapAll] using hRoundTrip
  -- 元の全称prefixを同じqsで開くと、存在式.ex Aplusになる。
  have hOpenParent :
      openPrefix PrefixKind.universal qs
          (PaperLK.Section3.Formula.wrapAll n (.ex A)) =
        .ex Aplus := by
    simpa [openPrefix_universal_eq_openAllPrefix, hLen] using hShape
  -- Mの恒等導出から存在右規則で.ex Aplusを導入する。
  have hBase : LJProof (PaperLK.Section3.Formula.toLJ M ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ (.ex Aplus))) := by
    have hId : LJProof (PaperLK.Section3.Formula.toLJ M ::ₘ 0)
        (some (PaperLJ.Section3.Formula.openBinder
          (PaperLK.Section3.Formula.toLJ Aplus)
          (PaperLK.Section3.Formula.toLJ W))) := by
        simpa [M, PaperLK.Section3.Formula.toLJ_openBinder] using
        (PaperLJ.Section3.LJ.identity (PaperLK.Section3.Formula.toLJ M))
    have hEx := PaperLJ.Section3.LJ.exRight
      (A := PaperLK.Section3.Formula.toLJ Aplus)
      (B := PaperLK.Section3.Formula.toLJ W)
      (by simpa using hId)
    simpa [PaperLK.Section3.Formula.toLJ] using hEx
  have hOpenBase : LJProof
      (PaperLK.Section3.Formula.toLJ
        (openPrefix PrefixKind.universal qs
          (PaperLK.Section3.Formula.wrapAll n C)) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ (.ex Aplus))) := by
    rw [openPrefix_universal_eq_openAllPrefix]
    simpa [hOpenChild] using hBase
  -- 全称左規則で子の全称prefixを開き、子が証明するwitness式へ移る。
  have hByLeft : LJProof
      (PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n C) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ (.ex Aplus))) :=
    lj_allLeft_openPrefix
      (by simpa [hLen] using
        PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n C)
      hOpenBase
  -- qsが親式・子文脈に自由に現れないことを示し、全称右規則で親prefixを戻す。
  have hFreshParent : ∀ q ∈ qs,
      q ∉ (PaperLK.Section3.Formula.wrapAll n (.ex A)).freeVars := by
    have hMainMem :
        PaperLK.Section3.Formula.wrapAll n (.ex A) ∈ S.succedent := by
      simp [S]
    intro q hq
    have hqNotS : q ∉ sequentFreeVars S := by
      intro hqS
      exact (PaperSemantics.Section3.LK.freshVars_not_mem
        n (sequentFreeVars S) q hq) hqS
    intro hqFree
    apply hqNotS
    apply freeVars_subset_sequentFreeVars S (Or.inr hMainMem)
    simpa [PaperLK.Section3.Formula.freeVars] using hqFree
  have hFreshC : ∀ q ∈ qs, ∀ D ∈
      PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n C) ::ₘ (0 : Multiset LJFormula),
      q ∉ D.freeVars := by
    intro q hq D hD
    rcases Multiset.mem_cons.mp hD with hEq | hEmpty
    · subst D
      have hNotFree := name_not_free_after_renameFreshVarsToBound
        qs (qs.length - 1) q M hq
      intro hqFree
      exact hNotFree (by
        simpa [hC, PaperLK.Section3.Formula.toLJ_freeVars,
          PaperLK.Section3.Formula.renameFreshVariablesToBound] using hqFree)
    · simp at hEmpty
  have hByRight := lj_allRight_openPrefix
    (by simpa [hLen] using
      PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n (.ex A))
    hNodup hFreshParent hFreshC
    (by
      rw [hOpenParent]
      exact hByLeft)
  have hImp : LJProof
      (PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n C) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n (.ex A)))) := by
    simpa using hByRight
  have hNegImp : LJProof
      (PaperLJ.Section3.Formula.neg
          (PaperLK.Section3.Formula.toLJ
            (PaperLK.Section3.Formula.wrapAll n (.ex A))) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n C) ::ₘ 0) none :=
    PaperLJ.Section3.LJ.negLeft hImp
  have hNegImp' : LJProof
      (PaperLJ.Section3.Formula.neg
          (PaperLK.Section3.Formula.toLJ
            (PaperLK.Section3.Formula.wrapAll n (.ex A))) ::ₘ 0)
      (some (PaperLJ.Section3.Formula.neg
        (PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n C)))) := by
    have hSwap : PaperLJ.Section3.Formula.neg
          (PaperLK.Section3.Formula.toLJ
            (PaperLK.Section3.Formula.wrapAll n (.ex A))) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n C) ::ₘ 0 =
      PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n C) ::ₘ
        PaperLJ.Section3.Formula.neg
          (PaperLK.Section3.Formula.toLJ
            (PaperLK.Section3.Formula.wrapAll n (.ex A))) ::ₘ 0 :=
      Multiset.cons_swap _ _ 0
    exact PaperLJ.Section3.LJ.negRight (hSwap ▸ hNegImp)
  have hChild' : LJProof
      (PaperLJ.Section3.Formula.neg
          (PaperLK.Section3.Formula.toLJ
            (PaperLK.Section3.Formula.wrapAll n C)) ::ₘ
        starAntecedent Γ Δ) none := by
    simpa [C, starAntecedent, negatedSuccedent,
      PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
      add_comm, add_left_comm, add_assoc] using hChild
  have hCut := PaperLJ.Section3.LJ.cut hNegImp' hChild'
  simpa [C, starAntecedent, negatedSuccedent,
    PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
    add_comm, add_left_comm, add_assoc] using hCut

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
      (by simpa [PaperLJ.Section3.Formula.freeVars] using hqC)

-- Definition 14の2行目の変換。否定右で開いた式を得てから、
-- 新鮮変数に対する全称右規則を繰り返し適用し、否定左で元の式へ戻す。
private theorem lemma17_line2_conversion {n : Nat} {A : LKFormula}
    {Γ Δ : Multiset LKFormula}
    (hChild : LJProof
      (starAntecedent
        (PaperSemantics.Section3.LK.openUniversalNegPrefix n
          (sequentFreeVars
            ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.neg A) ::ₘ Δ⟩) A
          ::ₘ Γ) Δ) none) :
    LJProof
      (starAntecedent Γ
        (PaperLK.Section3.Formula.wrapAll n (.neg A) ::ₘ Δ)) none := by
  classical
  let S : LKSequent := ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.neg A) ::ₘ Δ⟩
  let qs := PaperLK.Section3.Formula.freshVars n (sequentFreeVars S)
  have hLen : qs.length = n := by
    dsimp [qs]
    exact PaperSemantics.Section3.LK.freshVars_length n _
  obtain ⟨B, hShape⟩ :=
    PaperSemantics.Section3.LK.openAllPrefix_wrapAll_neg_shape n qs A hLen
  have hOpenEq :
      PaperSemantics.Section3.LK.openUniversalNegPrefix n
        (sequentFreeVars S) A = B := by
    dsimp [PaperSemantics.Section3.LK.openUniversalNegPrefix, qs]
    rw [hShape]
  have hChild' : LJProof
      (PaperLK.Section3.Formula.toLJ B ::ₘ starAntecedent Γ Δ) none := by
    simpa [S, hOpenEq, starAntecedent, negatedSuccedent,
      PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
      add_comm, add_left_comm, add_assoc] using hChild
  have hNegB := PaperLJ.Section3.LJ.negRight hChild'
  have hNodup : qs.Nodup := by
    dsimp [qs]
    exact PaperSemantics.Section3.LK.freshVars_nodup n _
  have hFreshA : ∀ q ∈ qs,
      q ∉ (PaperLK.Section3.Formula.wrapAll n (.neg A)).freeVars := by
    have hMainMem :
        PaperLK.Section3.Formula.wrapAll n (.neg A) ∈ S.succedent := by
      simp [S]
    intro q hq
    have hqNotS : q ∉ sequentFreeVars S := by
      intro hqS
      have hFresh := PaperSemantics.Section3.LK.freshVars_not_mem
        n (sequentFreeVars S) q hq
      exact hFresh hqS
    intro hqFree
    apply hqNotS
    apply freeVars_subset_sequentFreeVars S (Or.inr hMainMem)
    simpa [PaperLK.Section3.Formula.freeVars] using hqFree
  have hFreshΓ : ∀ q ∈ qs, ∀ C ∈ starAntecedent Γ Δ, q ∉ C.freeVars := by
    intro q hq C hC
    have hqNotS : q ∉ sequentFreeVars S := by
      intro hqS
      have hFresh := PaperSemantics.Section3.LK.freshVars_not_mem
        n (sequentFreeVars S) q hq
      exact hFresh hqS
    exact q_not_free_in_star S hqNotS
      (by intro D hD; exact hD)
      (by intro D hD; exact Multiset.mem_cons.mpr (Or.inr hD))
      hC
  have hAll := lj_allRight_openPrefix
    (by simpa [hLen] using
      PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n (.neg A))
    hNodup hFreshA hFreshΓ
    (by
      rw [openPrefix_universal_eq_openAllPrefix, hShape]
      simpa [hOpenEq, PaperLK.Section3.Formula.toLJ] using hNegB)
  have hNegMain := PaperLJ.Section3.LJ.negLeft hAll
  simpa [starAntecedent, negatedSuccedent, PaperLK.Section3.Formula.toLJ,
    Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hNegMain

private theorem openAllPrefix_wrapAll_conj (n : Nat) (qs : List Nat)
    (A B : LKFormula) (hLen : qs.length = n) :
    PaperLK.Section3.Formula.openAllPrefix qs
        (PaperLK.Section3.Formula.wrapAll n (.conj A B)) =
      .conj
        (PaperLK.Section3.Formula.openAllPrefix qs
          (PaperLK.Section3.Formula.wrapAll n A))
        (PaperLK.Section3.Formula.openAllPrefix qs
          (PaperLK.Section3.Formula.wrapAll n B)) := by
  induction n generalizing qs A B with
  | zero =>
      have hqs : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (by simpa using hLen)
      subst qs
      rfl
  | succ n ih =>
      cases qs with
      | nil => simp at hLen
      | cons q qs =>
          have hTail : qs.length = n := by simp only [List.length_cons] at hLen; omega
          have hConjOpen :
              PaperLK.Section3.Formula.openBinder
                  (PaperLK.Section3.Formula.wrapAll n (.conj A B)) (.atom q) =
                PaperLK.Section3.Formula.wrapAll n
                  (.conj
                    (PaperLK.Section3.Formula.openAux n (.atom q) A)
                    (PaperLK.Section3.Formula.openAux n (.atom q) B)) := by
            rw [PaperSemantics.Section3.LK.openBinder_wrapAll]
            simp [PaperLK.Section3.Formula.openAux]
          have hAOpen :
              PaperLK.Section3.Formula.openBinder
                  (PaperLK.Section3.Formula.wrapAll n A) (.atom q) =
                PaperLK.Section3.Formula.wrapAll n
                  (PaperLK.Section3.Formula.openAux n (.atom q) A) := by
            exact PaperSemantics.Section3.LK.openBinder_wrapAll n A (.atom q)
          have hBOpen :
              PaperLK.Section3.Formula.openBinder
                  (PaperLK.Section3.Formula.wrapAll n B) (.atom q) =
                PaperLK.Section3.Formula.wrapAll n
                  (PaperLK.Section3.Formula.openAux n (.atom q) B) := by
            exact PaperSemantics.Section3.LK.openBinder_wrapAll n B (.atom q)
          simp only [PaperLK.Section3.Formula.wrapAll,
            PaperLK.Section3.Formula.openAllPrefix]
          rw [hConjOpen, hAOpen, hBOpen]
          exact ih qs
            (PaperLK.Section3.Formula.openAux n (.atom q) A)
            (PaperLK.Section3.Formula.openAux n (.atom q) B) hTail

-- 2つの全称prefix付き式から、全称prefix付き連言をLJで導く。
-- prefixを開いた位置で∧右を使い、全称左・右規則で束縛構造を戻す。
private theorem lj_wrapAll_conj {n : Nat} {qs : List Nat}
    {A B : LKFormula} (hLen : qs.length = n) (hNodup : qs.Nodup)
    (hFreshA : ∀ q ∈ qs, q ∉ A.freeVars)
    (hFreshB : ∀ q ∈ qs, q ∉ B.freeVars) :
    LJProof
      (PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n B) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n (.conj A B)))) := by
  let Aopen := PaperLK.Section3.Formula.openAllPrefix qs
    (PaperLK.Section3.Formula.wrapAll n A)
  let Bopen := PaperLK.Section3.Formula.openAllPrefix qs
    (PaperLK.Section3.Formula.wrapAll n B)
  let Copen := PaperLK.Section3.Formula.openAllPrefix qs
    (PaperLK.Section3.Formula.wrapAll n (.conj A B))
  have hA : LJProof
      (PaperLK.Section3.Formula.toLJ Aopen ::ₘ
        PaperLK.Section3.Formula.toLJ Bopen ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Aopen)) := by
    have h := lj_weakenLeftMultiset
      (PaperLJ.Section3.LJ.identity (PaperLK.Section3.Formula.toLJ Aopen))
      (PaperLK.Section3.Formula.toLJ Bopen ::ₘ 0)
    exact (Multiset.cons_swap _ _ 0) ▸ h
  have hB : LJProof
      (PaperLK.Section3.Formula.toLJ Aopen ::ₘ
        PaperLK.Section3.Formula.toLJ Bopen ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Bopen)) :=
    lj_weakenLeftMultiset
      (PaperLJ.Section3.LJ.identity (PaperLK.Section3.Formula.toLJ Bopen))
      (PaperLK.Section3.Formula.toLJ Aopen ::ₘ 0)
  have hConj := PaperLJ.Section3.LJ.conjRight hA hB
  have hOpenConj :
      PaperLK.Section3.Formula.openAllPrefix qs
          (PaperLK.Section3.Formula.wrapAll n (.conj A B)) =
        .conj Aopen Bopen := by
    simpa [Aopen, Bopen] using
      openAllPrefix_wrapAll_conj n qs A B hLen
  have hOpenProof : LJProof
      (PaperLK.Section3.Formula.toLJ Aopen ::ₘ
        PaperLK.Section3.Formula.toLJ Bopen ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) := by
    simpa [Copen, Aopen, Bopen, hOpenConj,
      PaperLK.Section3.Formula.toLJ] using hConj
  have hOpenProof' : LJProof
      (PaperLK.Section3.Formula.toLJ
          (openPrefix PrefixKind.universal qs
            (PaperLK.Section3.Formula.wrapAll n A)) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (openPrefix PrefixKind.universal qs
            (PaperLK.Section3.Formula.wrapAll n B)) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) := by
    simpa [Aopen, Bopen, openPrefix_universal_eq_openAllPrefix] using hOpenProof
  have hAClosed : LJProof
      (PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (openPrefix PrefixKind.universal qs
            (PaperLK.Section3.Formula.wrapAll n B)) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) :=
    lj_allLeft_openPrefix (qs := qs)
      (by simpa [hLen] using
        PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n A)
      hOpenProof'
  have hAClosed' : LJProof
      (PaperLK.Section3.Formula.toLJ
          (openPrefix PrefixKind.universal qs
            (PaperLK.Section3.Formula.wrapAll n B)) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) := by
    exact (Multiset.cons_swap _ _ 0) ▸ hAClosed
  have hBothClosed : LJProof
      (PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n B) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) :=
    lj_allLeft_openPrefix (qs := qs)
      (by simpa [hLen] using
        PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n B)
      hAClosed'
  have hContext : LJProof
      (PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n B) ::ₘ 0)
      (some (PaperLK.Section3.Formula.toLJ Copen)) := by
    exact (Multiset.cons_swap _ _ 0) ▸ hBothClosed
  have hFreshTarget : ∀ q ∈ qs,
      q ∉ (PaperLK.Section3.Formula.wrapAll n (.conj A B)).freeVars := by
    intro q hq
    simp only [PaperLK.Section3.Formula.freeVars,
      freeVars_wrapAllLK]
    intro h
    rcases Finset.mem_union.mp h with hA | hB
    · exact hFreshA q hq hA
    · exact hFreshB q hq hB
  have hFreshContext : ∀ q ∈ qs, ∀ C ∈
      PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n A) ::ₘ
        PaperLK.Section3.Formula.toLJ
          (PaperLK.Section3.Formula.wrapAll n B) ::ₘ 0,
      q ∉ C.freeVars := by
    intro q hq C hC
    rcases Multiset.mem_cons.mp hC with hEqA | hRest
    · subst C
      simpa using hFreshA q hq
    · rcases Multiset.mem_cons.mp hRest with hEqB | hEmpty
      · subst C
        simpa using hFreshB q hq
      · simp at hEmpty
  have hAll := lj_allRight_openPrefix
    (by simpa [hLen] using
      PaperSemantics.Section3.LK.hasUniversalPrefix_wrapAll n (.conj A B))
    hNodup hFreshTarget hFreshContext
    (by
      rw [openPrefix_universal_eq_openAllPrefix]
      exact hContext)
  simpa [Copen, PaperLK.Section3.Formula.toLJ] using hAll

private theorem negImpDoubleNegConflict (A B C : LJFormula)
    (hImp : LJProof (A ::ₘ B ::ₘ 0) (some C)) :
    LJProof
      (PaperLJ.Section3.Formula.conj
          (PaperLJ.Section3.Formula.neg (PaperLJ.Section3.Formula.neg A))
          (PaperLJ.Section3.Formula.neg (PaperLJ.Section3.Formula.neg B)) ::ₘ
        PaperLJ.Section3.Formula.neg C ::ₘ 0) none := by
  -- A,BからCが導けるなら、¬¬A ∧ ¬¬B と ¬C は矛盾する。
  -- 否定左右規則でA,Bを仮定から得て、連言左規則と縮約でまとめる。
  let negC := PaperLJ.Section3.Formula.neg C
  let doubleNegA := PaperLJ.Section3.Formula.neg
    (PaperLJ.Section3.Formula.neg A)
  let doubleNegB := PaperLJ.Section3.Formula.neg
    (PaperLJ.Section3.Formula.neg B)
  have hBase : LJProof (A ::ₘ B ::ₘ negC ::ₘ 0) none := by
    have hNeg := PaperLJ.Section3.LJ.negLeft hImp
    have hEq1 : negC ::ₘ A ::ₘ B ::ₘ 0 =
        A ::ₘ negC ::ₘ B ::ₘ 0 :=
      Multiset.cons_swap negC A (B ::ₘ 0)
    have hEq2 : A ::ₘ negC ::ₘ B ::ₘ 0 =
        A ::ₘ B ::ₘ negC ::ₘ 0 :=
      congrArg (fun rest => A ::ₘ rest)
        (Multiset.cons_swap negC B 0)
    exact (hEq1.trans hEq2) ▸ hNeg
  have hNegA : LJProof (doubleNegA ::ₘ B ::ₘ negC ::ₘ 0) none :=
    PaperLJ.Section3.LJ.negLeft (PaperLJ.Section3.LJ.negRight hBase)
  have hNegAReordered : LJProof (B ::ₘ doubleNegA ::ₘ negC ::ₘ 0) none := by
    simpa [Multiset.cons_swap] using hNegA
  have hBoth : LJProof (doubleNegA ::ₘ doubleNegB ::ₘ negC ::ₘ 0) none := by
    simpa [doubleNegA, doubleNegB, negC, Multiset.cons_swap] using
      (PaperLJ.Section3.LJ.negLeft
        (PaperLJ.Section3.LJ.negRight hNegAReordered))
  have hFirstConj := PaperLJ.Section3.LJ.conjLeft1
    (A := doubleNegA) (B := doubleNegB) hBoth
  have hFirstConjReordered : LJProof
      (doubleNegB ::ₘ
        PaperLJ.Section3.Formula.conj doubleNegA doubleNegB ::ₘ negC ::ₘ 0)
      none := by
    simpa [doubleNegA, doubleNegB, negC, Multiset.cons_swap] using hFirstConj
  have hSecondConj :=
    PaperLJ.Section3.LJ.conjLeft2
      (A := doubleNegB) (B := doubleNegA) hFirstConjReordered
  have hRepeated :
      LJProof
        (PaperLJ.Section3.Formula.conj doubleNegA doubleNegB ::ₘ
          PaperLJ.Section3.Formula.conj doubleNegA doubleNegB ::ₘ negC ::ₘ 0)
        none := by
    simpa [doubleNegA, doubleNegB, negC] using hSecondConj
  simpa [doubleNegA, doubleNegB, negC] using
    (PaperLJ.Section3.LJ.contractionLeft hRepeated)

theorem lemma17_node {S : LKSequent} (nodes : S0TreeNode S)
    (hS0 : IsS₀ S) (hScoped : WellScopedSequent S) :
    LJProof (starAntecedent S.antecedent S.succedent) none := by
  -- S₀-treeの構造について帰納する。各子のLJ導出を、その行に対応するLJ規則で親へ戻す。
  induction nodes with
  | @leaf S prime =>
      -- 葉の素式の形を調べ、⊥左、⊤右、または共通原子式から閉じた導出を作る。
      rcases primeLeafAlternatives S prime hS0 hScoped with
        hBot | ⟨n, hTop⟩ | ⟨p, n, hLeft, hRight⟩
      · apply lj_weakenToContext
          (A := PaperLK.Section3.Formula.toLJ .bot)
          (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_map.mpr
              ⟨PaperLK.Section3.Formula.bot, hBot, rfl⟩)))
        exact PaperLJ.Section3.LJ.botLeft
      · apply lj_weakenToContext
          (A := PaperLJ.Section3.Formula.neg
            (PaperLK.Section3.Formula.toLJ
              (PaperLK.Section3.Formula.wrapAll n .top)))
          (Multiset.mem_add.mpr
            (Or.inr (Multiset.mem_map.mpr
              ⟨PaperLK.Section3.Formula.wrapAll n .top, hTop, rfl⟩)))
        have hTopProof : LJProof 0
            (some (PaperLK.Section3.Formula.toLJ
              (PaperLK.Section3.Formula.wrapAll n .top))) := by
          simpa [wrapAllLJ, PaperLK.Section3.Formula.toLJ] using
            lj_allRight_top n
        exact PaperLJ.Section3.LJ.negLeft hTopProof
      · have hS : p ∈ sequentFreeVars S := by
          apply freeVars_subset_sequentFreeVars S (Or.inl hLeft)
          simp [PaperLK.Section3.Formula.freeVars]
        let qs := PaperLK.Section3.Formula.freshVars n (sequentFreeVars S)
        have hLen : qs.length = n := by
          dsimp [qs]
          exact PaperSemantics.Section3.LK.freshVars_length n _
        have hFresh : ∀ q ∈ qs, q ≠ p := by
          intro q hq hEq
          subst q
          exact (PaperSemantics.Section3.LK.freshVars_not_mem
            n (sequentFreeVars S) p hq) hS
        have hPositive := lj_allRight_atom p n qs hLen hFresh
        have hConflict : LJProof
            (PaperLK.Section3.Formula.toLJ (.atom p) ::ₘ
              PaperLJ.Section3.Formula.neg
                (PaperLK.Section3.Formula.toLJ
                  (PaperLK.Section3.Formula.wrapAll n (.atom p))) ::ₘ 0)
            none := by
          have hNeg := PaperLJ.Section3.LJ.negLeft hPositive
          have hNeg' : LJProof
              (PaperLJ.Section3.Formula.neg
                  (PaperLK.Section3.Formula.toLJ
                    (PaperLK.Section3.Formula.wrapAll n (.atom p))) ::ₘ
                PaperLK.Section3.Formula.toLJ (.atom p) ::ₘ 0) none := by
            simpa [wrapAllLJ, PaperLK.Section3.Formula.toLJ] using hNeg
          exact (Multiset.cons_swap _ _ 0) ▸ hNeg'
        apply lj_weakenToContextTwo
          (A := PaperLK.Section3.Formula.toLJ (.atom p))
          (B := PaperLJ.Section3.Formula.neg
            (PaperLK.Section3.Formula.toLJ
              (PaperLK.Section3.Formula.wrapAll n (.atom p))))
          (Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_map.mpr
              ⟨PaperLK.Section3.Formula.atom p, hLeft, rfl⟩)))
          (Multiset.mem_add.mpr
            (Or.inr (Multiset.mem_map.mpr
              ⟨PaperLK.Section3.Formula.wrapAll n (.atom p), hRight, rfl⟩)))
          (by intro h; cases h)
        exact hConflict
  | @line1 A Γ Δ child ih =>
      -- 左辺の否定を展開した子の導出は、star変換後も親と同じ形になる。
      have hA : WellScoped 0 A := by
        have h := hScoped.1 (.neg A) (by simp)
        cases h with
        | neg hA => exact hA
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C hC
      have hChildScoped : WellScopedSequent ⟨Γ, A ::ₘ Δ⟩ :=
        ⟨hΓ, wellScopedContext_cons hA hΔ⟩
      have hChild := ih (PaperSemantics.Section3.LK.lemma16_line1 hS0)
        hChildScoped
      simpa [starAntecedent, negatedSuccedent,
        PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
        add_comm, add_left_comm, add_assoc] using hChild
  | @line2 n A Γ Δ notLine1 child ih =>
      -- 子の導出を補助変換に渡し、全称否定prefixを親の文脈へ戻す。
      classical
      let S : LKSequent :=
        ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.neg A) ::ₘ Δ⟩
      let qs := PaperLK.Section3.Formula.freshVars n (sequentFreeVars S)
      have hLen : qs.length = n := by
        dsimp [qs]
        exact PaperSemantics.Section3.LK.freshVars_length n _
      obtain ⟨B, hShape⟩ :=
        PaperSemantics.Section3.LK.openAllPrefix_wrapAll_neg_shape n qs A hLen
      have hOpenEq :
          PaperSemantics.Section3.LK.openUniversalNegPrefix n
            (sequentFreeVars S) A = B := by
        dsimp [PaperSemantics.Section3.LK.openUniversalNegPrefix, qs]
        rw [hShape]
      have hMainScoped : WellScoped 0
          (PaperLK.Section3.Formula.wrapAll n (.neg A)) :=
        hScoped.2 _ (by simp)
      have hOpenedScoped := PaperSemantics.Section3.LK.openAllPrefix_wellScoped
        qs (PaperLK.Section3.Formula.wrapAll n (.neg A)) hMainScoped
      rw [hShape] at hOpenedScoped
      have hBScoped : WellScoped 0
          (PaperSemantics.Section3.LK.openUniversalNegPrefix n
            (sequentFreeVars S) A) := by
        rw [hOpenEq]
        cases hOpenedScoped with
        | neg hB => exact hB
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C hC
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildScoped : WellScopedSequent
          ⟨PaperSemantics.Section3.LK.openUniversalNegPrefix n
            (sequentFreeVars S) A ::ₘ Γ, Δ⟩ :=
        ⟨wellScopedContext_cons hBScoped hΓ, hΔ⟩
      have hChild := ih (PaperSemantics.Section3.LK.lemma16_line2 hS0)
        hChildScoped
      exact lemma17_line2_conversion hChild
  | @line3 A B Γ Δ notLine1 notLine2 child ih =>
      -- 子の左辺A,BをLJの連言左規則でまとめる。2つの左規則の間で式順序を交換する。
      have hConj := hScoped.1 (.conj A B) (by simp)
      cases hConj with
      | conj hA hB =>
          have hΓ : WellScopedContext Γ := by
            intro C hC
            exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
          have hChildΓ : WellScopedContext (A ::ₘ B ::ₘ Γ) :=
            wellScopedContext_cons hA (wellScopedContext_cons hB hΓ)
          have hChildScoped : WellScopedSequent ⟨A ::ₘ B ::ₘ Γ, Δ⟩ :=
            ⟨hChildΓ, hScoped.2⟩
          have hChild := ih
            (PaperSemantics.Section3.LK.lemma16_line3 hS0) hChildScoped
          have hChild' : LJProof
              (PaperLK.Section3.Formula.toLJ A ::ₘ
                PaperLK.Section3.Formula.toLJ B ::ₘ
                starAntecedent Γ Δ) none := by
            simpa [starAntecedent, negatedSuccedent,
              Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hChild
          have hFirst := PaperLJ.Section3.LJ.conjLeft1
            (A := PaperLK.Section3.Formula.toLJ A)
            (B := PaperLK.Section3.Formula.toLJ B) hChild'
          have hFirst' : LJProof
              (PaperLK.Section3.Formula.toLJ B ::ₘ
                PaperLJ.Section3.Formula.conj
                  (PaperLK.Section3.Formula.toLJ A)
                  (PaperLK.Section3.Formula.toLJ B) ::ₘ
                starAntecedent Γ Δ) none := by
            simpa [Multiset.cons_swap] using hFirst
          have hSecond := PaperLJ.Section3.LJ.conjLeft2
            (A := PaperLK.Section3.Formula.toLJ B)
            (B := PaperLK.Section3.Formula.toLJ A) hFirst'
          simpa [starAntecedent, negatedSuccedent,
            PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
            add_comm, add_left_comm, add_assoc] using
            PaperLJ.Section3.LJ.contractionLeft hSecond
  | @line4 n A B Γ Δ notLine1 notLine2 notLine3 childA childB ihA ihB =>
      -- 2つの子から各連言要素の否定否定を得る。全称prefix付き連言の導出とcutで結ぶ。
      classical
      let S : LKSequent :=
        ⟨Γ, PaperLK.Section3.Formula.wrapAll n (.conj A B) ::ₘ Δ⟩
      have hMainScoped : WellScoped 0
          (PaperLK.Section3.Formula.wrapAll n (.conj A B)) :=
        hScoped.2 _ (by simp)
      have hParts : WellScoped n A ∧ WellScoped n B := by
        have hUnwrapped := wellScoped_unwrapAll n 0 hMainScoped
        cases hUnwrapped with
        | conj hA hB => exact ⟨by simpa using hA, by simpa using hB⟩
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildAScoped : WellScopedSequent
          ⟨Γ, PaperLK.Section3.Formula.wrapAll n A ::ₘ Δ⟩ :=
        ⟨hScoped.1, wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hParts.1)) hΔ⟩
      have hChildBScoped : WellScopedSequent
          ⟨Γ, PaperLK.Section3.Formula.wrapAll n B ::ₘ Δ⟩ :=
        ⟨hScoped.1, wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hParts.2)) hΔ⟩
      have hChildA := ihA
        (PaperSemantics.Section3.LK.lemma16_line4_left hS0) hChildAScoped
      have hChildB := ihB
        (PaperSemantics.Section3.LK.lemma16_line4_right hS0) hChildBScoped
      let Aw := PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n A)
      let Bw := PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n B)
      let Cw := PaperLK.Section3.Formula.toLJ
        (PaperLK.Section3.Formula.wrapAll n (.conj A B))
      have hChildA' : LJProof
          (PaperLJ.Section3.Formula.neg Aw ::ₘ starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Aw,
          Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hChildA
      have hChildB' : LJProof
          (PaperLJ.Section3.Formula.neg Bw ::ₘ starAntecedent Γ Δ) none := by
        simpa [starAntecedent, negatedSuccedent, Bw,
          Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hChildB
      have hDoubleA := PaperLJ.Section3.LJ.negRight hChildA'
      have hDoubleB := PaperLJ.Section3.LJ.negRight hChildB'
      have hDouble := PaperLJ.Section3.LJ.conjRight hDoubleA hDoubleB
      let qs := PaperLK.Section3.Formula.freshVars n (sequentFreeVars S)
      have hLen : qs.length = n := by
        dsimp [qs]
        exact PaperSemantics.Section3.LK.freshVars_length n _
      have hNodup : qs.Nodup := by
        dsimp [qs]
        exact PaperSemantics.Section3.LK.freshVars_nodup n _
      have hFreshA : ∀ q ∈ qs, q ∉ A.freeVars := by
        have hMainMem :
            PaperLK.Section3.Formula.wrapAll n (.conj A B) ∈ S.succedent := by
          simp [S]
        intro q hq
        have hqNotS : q ∉ sequentFreeVars S := by
          intro hqS
          exact (PaperSemantics.Section3.LK.freshVars_not_mem
            n (sequentFreeVars S) q hq) hqS
        intro hqA
        apply hqNotS
        apply freeVars_subset_sequentFreeVars S (Or.inr hMainMem)
        simp only [freeVars_wrapAllLK,
          PaperLK.Section3.Formula.freeVars]
        exact Finset.mem_union.mpr (Or.inl hqA)
      have hFreshB : ∀ q ∈ qs, q ∉ B.freeVars := by
        have hMainMem :
            PaperLK.Section3.Formula.wrapAll n (.conj A B) ∈ S.succedent := by
          simp [S]
        intro q hq
        have hqNotS : q ∉ sequentFreeVars S := by
          intro hqS
          exact (PaperSemantics.Section3.LK.freshVars_not_mem
            n (sequentFreeVars S) q hq) hqS
        intro hqB
        apply hqNotS
        apply freeVars_subset_sequentFreeVars S (Or.inr hMainMem)
        simp only [freeVars_wrapAllLK,
          PaperLK.Section3.Formula.freeVars]
        exact Finset.mem_union.mpr (Or.inr hqB)
      have hImp := lj_wrapAll_conj hLen hNodup hFreshA hFreshB
      have hConflict := negImpDoubleNegConflict Aw Bw Cw hImp
      simpa [starAntecedent, negatedSuccedent, Aw, Bw, Cw,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using
        PaperLJ.Section3.LJ.cut hDouble hConflict
  | @line5 A Γ Δ q notLine1 notLine2 notLine3 notLine4 fresh child ih =>
      -- 新鮮変数qで開いた子の証明を、LJの存在左規則で親の存在式に戻す。
      have hMainScoped : WellScoped 0 (.ex A) := hScoped.1 _ (by simp)
      have hBodyScoped : WellScoped 1 A := by
        cases hMainScoped with
        | ex hA => exact hA
      have hOpenScoped : WellScoped 0
          (PaperLK.Section3.Formula.openBinder A (.atom q)) :=
        PaperSemantics.Section3.LK.openBinder_wellScoped hBodyScoped .atom
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildScoped : WellScopedSequent
          ⟨PaperLK.Section3.Formula.openBinder A (.atom q) ::ₘ Γ, Δ⟩ :=
        ⟨wellScopedContext_cons hOpenScoped hΓ, hScoped.2⟩
      have hChild := ih
        (PaperSemantics.Section3.LK.lemma16_line5 hS0) hChildScoped
      have hMainMem : PaperLK.Section3.Formula.ex A ∈
          (⟨PaperLK.Section3.Formula.ex A ::ₘ Γ, Δ⟩ : LKSequent).antecedent := by
        simp
      have hqNotS : q ∉ sequentFreeVars
          (⟨PaperLK.Section3.Formula.ex A ::ₘ Γ, Δ⟩ : LKSequent) := fresh
      have hQBody : q ∉ A.freeVars := by
        intro hqA
        apply hqNotS
        exact freeVars_subset_sequentFreeVars
          (⟨PaperLK.Section3.Formula.ex A ::ₘ Γ, Δ⟩ : LKSequent)
          (Or.inl hMainMem) (by simpa [PaperLK.Section3.Formula.freeVars] using hqA)
      have hChild' : LJProof
          (PaperLJ.Section3.Formula.openBinder
              (PaperLK.Section3.Formula.toLJ A)
              (PaperLJ.Section3.Formula.atom q) ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [PaperLK.Section3.Formula.toLJ_openBinder,
          PaperLK.Section3.Formula.toLJ,
          starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChild
      have hFreshContext :
          ∀ C ∈ starAntecedent Γ Δ, q ∉ C.freeVars := by
        intro C hC
        exact q_not_free_in_star
          ⟨PaperLK.Section3.Formula.ex A ::ₘ Γ, Δ⟩ fresh
          (by intro D hD; exact Multiset.mem_cons.mpr (Or.inr hD))
          (by intro D hD; exact hD) hC
      have hEx := PaperLJ.Section3.LJ.exLeft
        (A := PaperLK.Section3.Formula.toLJ A) (q := q) hChild'
        (by simpa using hQBody) hFreshContext (by
          simp [PaperLJ.Section3.rightFreeVars])
      simpa [starAntecedent, negatedSuccedent, PaperLK.Section3.Formula.toLJ,
        Multiset.map_cons, add_comm, add_left_comm, add_assoc] using hEx
  | @line6 n A Γ Δ notLine1 notLine2 notLine3 notLine4 notLine5 child ih =>
      -- 6行目は専用変換で処理する。子の式はLemma 16で作ったwitnessを含む。
      have hMainScoped : WellScoped 0
          (PaperLK.Section3.Formula.wrapAll n (.ex A)) :=
        hScoped.2 _ (by simp)
      have hFormulaScoped : WellScoped n
          (PaperSemantics.Section3.LK.line6ExistentialFormula Γ Δ n A) :=
        PaperSemantics.Section3.LK.line6ExistentialFormula_wellScoped
          Γ Δ n A hMainScoped
      have hΔ : WellScopedContext Δ := by
        intro C hC
        exact hScoped.2 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildScoped : WellScopedSequent
          ⟨Γ, PaperLK.Section3.Formula.wrapAll n
              (PaperSemantics.Section3.LK.line6ExistentialFormula Γ Δ n A)
            ::ₘ Δ⟩ :=
        ⟨hScoped.1, wellScopedContext_cons
          (wellScoped_wrapAll n 0 (by simpa using hFormulaScoped)) hΔ⟩
      have hChild := ih
        (PaperSemantics.Section3.LK.lemma16_line6 hS0 hMainScoped)
        hChildScoped
      exact lemma17_line6_conversion hScoped hChild
  | @line7 A Γ Δ notLine1 notLine2 notLine3 notLine4 notLine5 notLine6 child ih =>
      -- 全称witnessで開いた子の導出に全称左規則を適用する。
      have hMainScoped : WellScoped 0 (.all A) := hScoped.1 _ (by simp)
      have hBodyScoped : WellScoped 1 A := by
        cases hMainScoped with
        | all hA => exact hA
      have hWScoped : WellScoped 0
          (PaperSemantics.Section3.LK.universalWitnessFormula
            ⟨.all A ::ₘ Γ, Δ⟩ A) :=
        wellScoped_of_noBoundOrQuantifiers
          (PaperSemantics.Section3.LK.universalWitnessFormula_noBoundOrQuantifiers
            _ _) 0
      have hOpenScoped : WellScoped 0
          (PaperLK.Section3.Formula.openBinder A
            (PaperSemantics.Section3.LK.universalWitnessFormula
              ⟨.all A ::ₘ Γ, Δ⟩ A)) :=
        PaperSemantics.Section3.LK.openBinder_wellScoped hBodyScoped hWScoped
      have hΓ : WellScopedContext Γ := by
        intro C hC
        exact hScoped.1 C (Multiset.mem_cons.mpr (Or.inr hC))
      have hChildScoped : WellScopedSequent
          ⟨PaperLK.Section3.Formula.openBinder A
              (PaperSemantics.Section3.LK.universalWitnessFormula
                ⟨.all A ::ₘ Γ, Δ⟩ A) ::ₘ Γ, Δ⟩ :=
        ⟨wellScopedContext_cons hOpenScoped hΓ, hScoped.2⟩
      have hChild := ih
        (PaperSemantics.Section3.LK.lemma16_line7 hS0) hChildScoped
      have hChild' : LJProof
          (PaperLJ.Section3.Formula.openBinder
              (PaperLK.Section3.Formula.toLJ A)
              (PaperLK.Section3.Formula.toLJ
                (PaperSemantics.Section3.LK.universalWitnessFormula
                  ⟨.all A ::ₘ Γ, Δ⟩ A)) ::ₘ
            starAntecedent Γ Δ) none := by
        simpa [PaperLK.Section3.Formula.toLJ_openBinder,
          starAntecedent, negatedSuccedent, Multiset.map_cons,
          add_comm, add_left_comm, add_assoc] using hChild
      have hAll := PaperLJ.Section3.LJ.allLeft hChild'
      simpa [starAntecedent, negatedSuccedent,
        PaperLK.Section3.Formula.toLJ, Multiset.map_cons,
        add_comm, add_left_comm, add_assoc] using hAll

theorem lemma17 (tree : S0Tree S) (hScoped : WellScopedSequent S) :
    LJProof (starAntecedent S.antecedent S.succedent) none :=
  -- 根のS₀性をnode帰納へ渡す。各子のS₀性はLemma 16の局所保存補題で導く。
  lemma17_node tree.nodes tree.rootIsTrue hScoped

end PaperSemantics.Section3.Lemma17

