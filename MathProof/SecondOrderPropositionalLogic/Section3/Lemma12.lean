import SecondOrderPropositionalLogic.Section3.Valuation_section3

namespace PaperSemantics.Section3.LK

open PaperLK.Section3

-- LKの各推論規則について、意味論的妥当性が前提から結論へ伝わることを示す。
-- 証明帰納法の途中では束縛変数環境を固定した全域評価を使い、
-- 最後にWellScopedの仮定のもとで論文の意味論へ戻す。

-- WellScopedの前提なしでも扱える、式の評価関数。
-- 束縛変数indexは偽と読むので、未束縛indexがあっても評価自体は常に定義される。
def meaningTotal (v : Valuation) (A : Formula) : Bool :=
  evalWith v (fun _ => false) A

-- 付値vにおいて、左辺がすべて真なら右辺に真の式があることを表す。
-- 論文のsequentMeaningからWellScoped条件を外した、証明帰納法用の述語。
def sequentMeaningTotal (v : Valuation) (Γ Δ : Multiset Formula) : Prop :=
  (∀ A, A ∈ Γ → meaningTotal v A = true) →
    ∃ B, B ∈ Δ ∧ meaningTotal v B = true

-- 指定した命題変数だけ値を変更する付値。固有変数の値を選び直すexLeftで使う。
def updateValuation (v : Valuation) (q : Nat) (b : Bool) : Valuation :=
  fun n => if n = q then b else v n

-- 量化子の内側に入るとき、外側の束縛変数環境を指定した深さだけ読み飛ばす。
def dropBoundEnv (boundEnv : Nat → Bool) (depth : Nat) : Nat → Bool :=
  fun n => boundEnv (n + depth)

-- openAuxで束縛index depthを置換するときの評価環境を作る。
-- depthより小さいindexは維持し、depthにはreplacementの意味を割り当て、
-- depthより大きいindexは置換で空いた位置を詰めて参照する。
def openEvalEnv (v : Valuation) (boundEnv : Nat → Bool) (depth : Nat)
    (replacement : Formula) : Nat → Bool :=
  fun n =>
    if n < depth then boundEnv n
    else if n = depth then evalWith v (dropBoundEnv boundEnv depth) replacement
    else boundEnv (n - 1)

-- 新しい量化子を環境の先頭に追加する操作と、束縛indexをずらす操作の整合性。
-- evalWith_shiftBoundの量化子ケースで、環境を先にずらした場合へ変形する。
theorem extend_shiftBoundEnv (boundEnv : Nat → Bool) (amount cutoff : Nat) (b : Bool) :
    (fun n =>
      if n < cutoff + 1 then
        (if n = 0 then b else boundEnv (n - 1))
      else
        (if n + amount = 0 then b else boundEnv (n + amount - 1))) =
    (fun n =>
      if n = 0 then b
      else if n - 1 < cutoff then boundEnv (n - 1)
      else boundEnv (n - 1 + amount)) := by
  funext n
  cases n with
  | zero => simp
  | succ n =>
      by_cases hlt : n < cutoff
      · simp [Nat.succ_lt_succ_iff]
      · by_cases heq : n = cutoff
        · subst n
          simp
        · have hgt : cutoff < n := by omega
          have hn : n ≠ 0 := by omega
          simp [Nat.succ_lt_succ_iff, hlt, hn]

-- 式側のshiftBoundと、評価環境側のindex移動が一致することを示す。
-- 量化子のケースでは、新しい束縛値true/falseそれぞれについて環境補題を適用する。
theorem evalWith_shiftBound (v : Valuation) (boundEnv : Nat → Bool)
    (amount cutoff : Nat) (A : Formula) :
    evalWith v boundEnv (Formula.shiftBound amount cutoff A) =
      evalWith v (fun n => if n < cutoff then boundEnv n else boundEnv (n + amount)) A := by
  induction A generalizing cutoff boundEnv with
  | atom n => rfl
  | bound n =>
      by_cases h : cutoff ≤ n
      · have hn : ¬ n < cutoff := by omega
        simp [Formula.shiftBound, evalWith, h, hn]
      · have hn : n < cutoff := by omega
        simp [Formula.shiftBound, evalWith, h, hn]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp only [Formula.shiftBound, evalWith, ihA, ihB]
  | neg A ih =>
      simp only [Formula.shiftBound, evalWith, ih]
  | ex A ih =>
      simp only [Formula.shiftBound, evalWith, ih]
      rw [extend_shiftBoundEnv boundEnv amount cutoff true]
      rw [extend_shiftBoundEnv boundEnv amount cutoff false]
  | all A ih =>
      simp only [Formula.shiftBound, evalWith, ih]
      rw [extend_shiftBoundEnv boundEnv amount cutoff true]
      rw [extend_shiftBoundEnv boundEnv amount cutoff false]

-- 量化子の内側でopenEvalEnvを作る順番を入れ替えられることを示す。
-- evalWith_openAuxの量化子ケースで、帰納法仮定を適用するために使う。
theorem extend_openEvalEnv (v : Valuation) (boundEnv : Nat → Bool) (depth : Nat)
    (replacement : Formula) (b : Bool) :
    (openEvalEnv v (fun n => if n = 0 then b else boundEnv (n - 1))
      (depth + 1) replacement) =
      (fun n => if n = 0 then b else openEvalEnv v boundEnv depth replacement (n - 1)) := by
  funext n
  cases n with
  | zero => simp [openEvalEnv]
  | succ n =>
      have hdrop :
          dropBoundEnv (fun k => if k = 0 then b else boundEnv (k - 1)) (depth + 1) =
            dropBoundEnv boundEnv depth := by
        funext k
        simp [dropBoundEnv]
      by_cases hlt : n < depth
      · simp [openEvalEnv, Nat.succ_lt_succ_iff, hlt]
      · by_cases heq : n = depth
        · subst n
          simp only [openEvalEnv]
          rw [hdrop]
          simp
        · have hgt : depth < n := by omega
          have hn : n ≠ 0 := by omega
          simp [openEvalEnv, Nat.succ_lt_succ_iff, hlt, heq, hn]

-- 式構文のopenAuxと、評価環境上での束縛index置換が一致する中心補題。
theorem evalWith_openAux (v : Valuation) (boundEnv : Nat → Bool) (depth : Nat)
    (replacement A : Formula) :
    evalWith v boundEnv (Formula.openAux depth replacement A) =
      evalWith v (openEvalEnv v boundEnv depth replacement) A := by
  induction A generalizing depth boundEnv with
  | atom n => rfl
  | bound n =>
      by_cases hEq : n = depth
      · subst n
        simp [Formula.openAux]
        rw [evalWith_shiftBound v boundEnv depth 0 replacement]
        have hEnv :
            (fun n => if n < 0 then boundEnv n else boundEnv (n + depth)) =
              dropBoundEnv boundEnv depth := by
          funext n
          simp [dropBoundEnv]
        rw [hEnv]
        simp [evalWith, openEvalEnv]
      · by_cases hLt : depth < n
        · simp [Formula.openAux, evalWith, openEvalEnv, hEq, hLt]
          omega
        · have hGt : n < depth := by omega
          simp [Formula.openAux, evalWith, openEvalEnv, hEq, hLt, hGt]
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp only [Formula.openAux, evalWith, ihA, ihB]
  | neg A ih =>
      simp only [Formula.openAux, evalWith, ih]
  | ex A ih =>
      simp only [Formula.openAux, evalWith, ih]
      rw [← extend_openEvalEnv v boundEnv depth replacement true]
      rw [← extend_openEvalEnv v boundEnv depth replacement false]
  | all A ih =>
      simp only [Formula.openAux, evalWith, ih]
      rw [← extend_openEvalEnv v boundEnv depth replacement true]
      rw [← extend_openEvalEnv v boundEnv depth replacement false]

-- openBinderは、量化子本体のde Bruijn index 0を置換する操作である。
-- openBinderは量化子本体のindex 0を置換するため、openAuxのdepth=0に帰着する。
theorem evalWith_openBinder (v : Valuation) (A B : Formula) :
    evalWith v (fun _ => false) (Formula.openBinder A B) =
      evalWith v (openEvalEnv v (fun _ => false) 0 B) A := by
  simpa [Formula.openBinder] using
    evalWith_openAux v (fun _ => false) 0 B A

-- qが自由変数として現れない式は、付値vのqだけを変えても評価が変わらない。
-- 固有変数qの値を選び直すとき、既存の文脈・結論を保つのに使う。
theorem evalWith_updateValuation (v : Valuation) (q : Nat) (b : Bool)
    (boundEnv : Nat → Bool) (A : Formula) (h : q ∉ A.freeVars) :
    evalWith (updateValuation v q b) boundEnv A = evalWith v boundEnv A := by
  induction A generalizing boundEnv with
  | atom n =>
      have hn : n ≠ q := by
        intro hEq
        apply h
        simp [Formula.freeVars, hEq]
      simp [evalWith, updateValuation, hn]
  | bound n => rfl
  | top => rfl
  | bot => rfl
  | conj A B ihA ihB =>
      simp only [Formula.freeVars, Finset.mem_union, not_or] at h
      simp [evalWith, ihA boundEnv h.1, ihB boundEnv h.2]
  | neg A ih =>
      simp only [Formula.freeVars] at h
      simp [evalWith, ih boundEnv h]
  | ex A ih =>
      simp only [Formula.freeVars] at h
      simp [evalWith, ih _ h]
  | all A ih =>
      simp only [Formula.freeVars] at h
      simp [evalWith, ih _ h]

-- 付値vで置換式B,Cの真偽値が一致すれば、量化子本体に代入した後の意味も一致する。
theorem meaningTotal_openBinder_congr (v : Valuation) (A B C : Formula)
    (h : meaningTotal v B = meaningTotal v C) :
    meaningTotal v (Formula.openBinder A B) =
      meaningTotal v (Formula.openBinder A C) := by
  simp only [meaningTotal, evalWith_openBinder]
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [openEvalEnv, hn]
    have hdrop : dropBoundEnv (fun _ => false) 0 = (fun _ => false) := by
      funext k
      simp [dropBoundEnv]
    rw [hdrop]
    exact h
  · simp [openEvalEnv, hn]

-- Bool値の存在量化を、⊤または⊥の代入に分解する。
-- exLeftの証明では、どちらが真かに応じて固有変数qの値を選ぶ。
theorem meaningTotal_ex (v : Valuation) (A : Formula) :
    meaningTotal v (.ex A) =
      (meaningTotal v (Formula.openBinder A .top) ||
        meaningTotal v (Formula.openBinder A .bot)) := by
  simp only [meaningTotal, evalWith, evalWith_openBinder]
  congr 1

theorem meaningTotal_all (v : Valuation) (A : Formula) :
    meaningTotal v (.all A) =
      (meaningTotal v (Formula.openBinder A .top) &&
        meaningTotal v (Formula.openBinder A .bot)) := by
  simp only [meaningTotal, evalWith, evalWith_openBinder]
  congr 1

theorem meaningTotal_all_cases (v : Valuation) (A : Formula)
    (h : meaningTotal v (.all A) = true) :
    meaningTotal v (Formula.openBinder A .top) = true ∧
      meaningTotal v (Formula.openBinder A .bot) = true := by
  rw [meaningTotal_all] at h
  simpa only [Bool.and_eq_true] using h

-- ⊤を代入して開いた式の自由変数は、元の式Aの自由変数に含まれる。
-- qが元のシークエントにないなら、開いた式にも現れないことを導く。
theorem freeVars_openAux_top_subset (depth : Nat) (A : Formula) :
    (Formula.openAux depth .top A).freeVars ⊆ A.freeVars := by
  induction A generalizing depth with
  | atom n => simp [Formula.openAux, Formula.freeVars]
  | bound n =>
      by_cases hEq : n = depth
      · simp [Formula.openAux, Formula.shiftBound, Formula.freeVars, hEq]
      · by_cases hLt : depth < n
        · simp [Formula.openAux, Formula.freeVars, hEq, hLt]
        · simp [Formula.openAux, Formula.freeVars, hEq, hLt]
  | top => simp [Formula.openAux, Formula.freeVars]
  | bot => simp [Formula.openAux, Formula.freeVars]
  | conj A B ihA ihB =>
      simpa [Formula.openAux, Formula.freeVars] using
        Finset.union_subset_union (ihA depth) (ihB depth)
  | neg A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih depth
  | ex A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih (depth + 1)
  | all A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih (depth + 1)

-- ⊤を代入して量化子を開いても、Aの自由変数集合の外には出ない。
theorem freeVars_openBinder_top_subset (A : Formula) :
    (Formula.openBinder A .top).freeVars ⊆ A.freeVars := by
  simpa [Formula.openBinder] using freeVars_openAux_top_subset 0 A

-- ⊥を代入して開いた式の自由変数も、元の式Aの自由変数に含まれる。
theorem freeVars_openAux_bot_subset (depth : Nat) (A : Formula) :
    (Formula.openAux depth .bot A).freeVars ⊆ A.freeVars := by
  induction A generalizing depth with
  | atom n => simp [Formula.openAux, Formula.freeVars]
  | bound n =>
      by_cases hEq : n = depth
      · simp [Formula.openAux, Formula.shiftBound, Formula.freeVars, hEq]
      · by_cases hLt : depth < n
        · simp [Formula.openAux, Formula.freeVars, hEq, hLt]
        · simp [Formula.openAux, Formula.freeVars, hEq, hLt]
  | top => simp [Formula.openAux, Formula.freeVars]
  | bot => simp [Formula.openAux, Formula.freeVars]
  | conj A B ihA ihB =>
      simpa [Formula.openAux, Formula.freeVars] using
        Finset.union_subset_union (ihA depth) (ihB depth)
  | neg A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih depth
  | ex A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih (depth + 1)
  | all A ih =>
      simpa [Formula.openAux, Formula.freeVars] using ih (depth + 1)

-- ⊥を代入して量化子を開いても、Aの自由変数集合の外には出ない。
theorem freeVars_openBinder_bot_subset (A : Formula) :
    (Formula.openBinder A .bot).freeVars ⊆ A.freeVars := by
  simpa [Formula.openBinder] using freeVars_openAux_bot_subset 0 A

-- Lemma 3の方法を全称量化子にも拡張したLK健全性。
-- 導出の最後の規則について帰納し、各規則で前提の妥当性から結論の妥当性を導く。
theorem LK_soundness {Γ Δ : Multiset Formula}
    (derivation : PaperLK.Section3.LK Γ Δ) :
    ∀ v, sequentMeaningTotal v Γ Δ := by
  induction derivation with
  | identity A =>
      -- 共通する式Aが左で真なら、そのAを右辺の証人に選ぶ。
      intro v hLeft
      refine ⟨A, by simp, ?_⟩
      exact hLeft A (by simp)
  | topRight =>
      -- 右辺に⊤があるので、付値によらずそれを真な式として選べる。
      intro v _
      exact ⟨.top, by simp, by simp [meaningTotal, evalWith]⟩
  | botLeft =>
      -- 左辺の⊥が真であるという仮定から矛盾する。
      intro v hLeft
      have hBot := hLeft .bot (by simp)
      simp [meaningTotal, evalWith] at hBot
  | conjLeft1 h ih =>
      -- Aを含む文脈からA∧Bを含む文脈へ移る規則。
      -- A∧Bが真なら、その第一成分Aも真である。
      rename_i A₁ B₁ Γ₁ Δ₁
      intro v hLeft
      apply ih v
      intro C hC
      simp only [Multiset.mem_cons] at hC
      rcases hC with rfl | hC
      · have hConj := hLeft (.conj C B₁) (by simp)
        have hParts : meaningTotal v C = true ∧ meaningTotal v B₁ = true := by
          simpa [meaningTotal, evalWith] using hConj
        exact hParts.1
      · exact hLeft C (by simp [hC])
  | conjLeft2 h ih =>
      -- B∧Aが真なら第二成分Aも真である。
      rename_i A₁ B₁ Γ₁ Δ₁
      intro v hLeft
      apply ih v
      intro C hC
      simp only [Multiset.mem_cons] at hC
      rcases hC with rfl | hC
      · have hConj := hLeft (.conj B₁ C) (by simp)
        have hParts : meaningTotal v B₁ = true ∧ meaningTotal v C = true := by
          simpa [meaningTotal, evalWith] using hConj
        exact hParts.2
      · exact hLeft C (by simp [hC])
  | conjRight hA hB ihA ihB =>
      -- 両方の前提から右辺の証人を得る。
      -- どちらも主式A/BならA∧Bを証人にし、片方が文脈式ならその証人を引き継ぐ。
      rename_i A₁ B₁ Γ₁ Δ₁
      intro v hLeft
      have hLeftΓ : ∀ C, C ∈ Γ₁ → meaningTotal v C = true := by
        intro C hC
        exact hLeft C hC
      rcases ihA v hLeftΓ with ⟨C, hC, hCtrue⟩
      simp only [Multiset.mem_cons] at hC
      rcases hC with hEq | hC
      · subst C
        rcases ihB v hLeftΓ with ⟨D, hD, hDtrue⟩
        simp only [Multiset.mem_cons] at hD
        rcases hD with hEq | hD
        · subst D
          refine ⟨.conj A₁ B₁, by simp, ?_⟩
          change (meaningTotal v A₁ && meaningTotal v B₁) = true
          simp [hCtrue, hDtrue]
        · exact ⟨D, by simp [hD], hDtrue⟩
      · exact ⟨C, by simp [hC], hCtrue⟩
  | negLeft h ih =>
      -- 左の¬Aを真にするにはAが偽でなければならない。
      -- 帰納法で得た右辺の証人がAなら矛盾し、それ以外ならそのまま使う。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      have hPremise : ∀ C, C ∈ Γ₁ → meaningTotal v C = true := by
        intro C hC
        exact hLeft C (by simp [hC])
      rcases ih v hPremise with ⟨C, hC, hCtrue⟩
      simp only [Multiset.mem_cons] at hC
      rcases hC with hEq | hC
      · subst C
        have hNeg := hLeft (.neg A₁) (by simp)
        have hAFalse : meaningTotal v A₁ = false := by
          cases hA : meaningTotal v A₁ with
          | false => rfl
          | true =>
              have hAEval : evalWith v (fun _ => false) A₁ = true := by
                simpa [meaningTotal] using hA
              have hNegFalse : meaningTotal v (.neg A₁) = false := by
                simp [meaningTotal, evalWith, hAEval]
              rw [hNegFalse] at hNeg
              contradiction
        simp [hAFalse] at hCtrue
      · exact ⟨C, by simp [hC], hCtrue⟩
  | negRight h ih =>
      -- Aが真ならAを左辺に加えて前提へ進む。
      -- Aが偽なら¬A自身が右辺の真な証人になる。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      by_cases hATrue : meaningTotal v A₁ = true
      · have hPremise : ∀ C, C ∈ A₁ ::ₘ Γ₁ → meaningTotal v C = true := by
          intro C hC
          simp only [Multiset.mem_cons] at hC
          rcases hC with rfl | hC
          · exact hATrue
          · exact hLeft C hC
        rcases ih v hPremise with ⟨C, hC, hCtrue⟩
        exact ⟨C, by simp [hC], hCtrue⟩
      · have hAFalse : meaningTotal v A₁ = false := by
          cases hValue : meaningTotal v A₁ with
          | false => rfl
          | true => exact False.elim (hATrue hValue)
        have hAFalseEval : evalWith v (fun _ => false) A₁ = false := by
          simpa [meaningTotal] using hAFalse
        have hNeg : meaningTotal v (.neg A₁) = true := by
          change !(evalWith v (fun _ => false) A₁) = true
          simp [hAFalseEval]
        exact ⟨.neg A₁, by simp, hNeg⟩
  | exLeft h hq hΓq hΔq ih =>
      -- 左の∃Aが真なら、Aの本体は真または偽のどちらかの値で真になる。
      -- その値をfreshな固有変数qに割り当て、前提の健全性を使う。
      rename_i A₁ Γ₁ Δ₁ q₁
      intro v hLeft
      have hEx := hLeft (.ex A₁) (by simp)
      have hCases :
          meaningTotal v (Formula.openBinder A₁ .top) = true ∨
            meaningTotal v (Formula.openBinder A₁ .bot) = true := by
        rw [meaningTotal_ex] at hEx
        cases hTopValue : meaningTotal v (Formula.openBinder A₁ .top) <;>
          cases hBotValue : meaningTotal v (Formula.openBinder A₁ .bot) <;>
          simp_all
      have hOpenTopFree : q₁ ∉ (Formula.openBinder A₁ .top).freeVars := by
        intro hMem
        exact hq (freeVars_openBinder_top_subset A₁ hMem)
      rcases hCases with hTop | hBot
      · let v' := updateValuation v q₁ true
        -- ⊤の場合はqをtrueにし、元の式を変えずに開いた本体を真にする。
        have hTop' : meaningTotal v' (Formula.openBinder A₁ .top) = true := by
          change evalWith (updateValuation v q₁ true) (fun _ => false)
            (Formula.openBinder A₁ .top) = true
          rw [evalWith_updateValuation v q₁ true (fun _ => false)
            (Formula.openBinder A₁ .top) hOpenTopFree]
          exact hTop
        have hReplacement :
            meaningTotal v' (.atom q₁) = meaningTotal v' .top := by
          simp [meaningTotal, evalWith, updateValuation, v']
        have hInstance : meaningTotal v' (Formula.openBinder A₁ (.atom q₁)) = true := by
          rw [meaningTotal_openBinder_congr v' A₁ (.atom q₁) .top hReplacement]
          exact hTop'
        have hPremise : ∀ C, C ∈ Formula.openBinder A₁ (.atom q₁) ::ₘ Γ₁ →
            meaningTotal v' C = true := by
          intro C hC
          simp only [Multiset.mem_cons] at hC
          rcases hC with rfl | hC
          · exact hInstance
          · have hOld := hLeft C (by simp [hC])
            have hFresh := hΓq C hC
            change evalWith (updateValuation v q₁ true) (fun _ => false) C = true
            rw [evalWith_updateValuation v q₁ true (fun _ => false) C hFresh]
            exact hOld
        rcases ih v' hPremise with ⟨D, hD, hDtrue⟩
        have hFresh := hΔq D hD
        have hDold : meaningTotal v D = true := by
          have hDnew : evalWith (updateValuation v q₁ true) (fun _ => false) D = true := by
            simpa [meaningTotal, v'] using hDtrue
          change evalWith v (fun _ => false) D = true
          rw [← evalWith_updateValuation v q₁ true (fun _ => false) D hFresh]
          exact hDnew
        exact ⟨D, hD, hDold⟩
      · let v' := updateValuation v q₁ false
        -- ⊥の場合も同様にqをfalseにする。fresh性により文脈と結論の評価は不変。
        have hBotFree : q₁ ∉ (Formula.openBinder A₁ .bot).freeVars := by
          intro hMem
          exact hq (freeVars_openBinder_bot_subset A₁ hMem)
        have hBot' : meaningTotal v' (Formula.openBinder A₁ .bot) = true := by
          change evalWith (updateValuation v q₁ false) (fun _ => false)
            (Formula.openBinder A₁ .bot) = true
          rw [evalWith_updateValuation v q₁ false (fun _ => false)
            (Formula.openBinder A₁ .bot) hBotFree]
          exact hBot
        have hReplacement :
            meaningTotal v' (.atom q₁) = meaningTotal v' .bot := by
          simp [meaningTotal, evalWith, updateValuation, v']
        have hInstance : meaningTotal v' (Formula.openBinder A₁ (.atom q₁)) = true := by
          rw [meaningTotal_openBinder_congr v' A₁ (.atom q₁) .bot hReplacement]
          exact hBot'
        have hPremise : ∀ C, C ∈ Formula.openBinder A₁ (.atom q₁) ::ₘ Γ₁ →
            meaningTotal v' C = true := by
          intro C hC
          simp only [Multiset.mem_cons] at hC
          rcases hC with rfl | hC
          · exact hInstance
          · have hOld := hLeft C (by simp [hC])
            have hFresh := hΓq C hC
            change evalWith (updateValuation v q₁ false) (fun _ => false) C = true
            rw [evalWith_updateValuation v q₁ false (fun _ => false) C hFresh]
            exact hOld
        rcases ih v' hPremise with ⟨D, hD, hDtrue⟩
        have hFresh := hΔq D hD
        have hDold : meaningTotal v D = true := by
          have hDnew : evalWith (updateValuation v q₁ false) (fun _ => false) D = true := by
            simpa [meaningTotal, v'] using hDtrue
          change evalWith v (fun _ => false) D = true
          rw [← evalWith_updateValuation v q₁ false (fun _ => false) D hFresh]
          exact hDnew
        exact ⟨D, hD, hDold⟩
  | exRight h ih =>
      -- 右の∃Aの導入では、前提の証人がAの本体Bならば、
      -- Bの真偽値に合わせた⊤または⊥の代入で∃Aを直接真にする。
      rename_i A₁ B₁ Γ₁ Δ₁
      intro v hLeft
      have hLeftΓ : ∀ C, C ∈ Γ₁ → meaningTotal v C = true := by
        intro C hC
        exact hLeft C hC
      rcases ih v hLeftΓ with ⟨C, hC, hCtrue⟩
      simp only [Multiset.mem_cons] at hC
      rcases hC with hEq | hC
      · subst C
        cases hB : meaningTotal v B₁ with
        | false =>
            have hReplacement : meaningTotal v B₁ = meaningTotal v .bot := by
              simpa [meaningTotal, evalWith] using hB
            have hBot : meaningTotal v (Formula.openBinder A₁ .bot) = true := by
              rw [← meaningTotal_openBinder_congr v A₁ B₁ .bot hReplacement]
              exact hCtrue
            have hEx : meaningTotal v (.ex A₁) = true := by
              rw [meaningTotal_ex]
              simp [hBot]
            exact ⟨.ex A₁, by simp, hEx⟩
        | true =>
            have hReplacement : meaningTotal v B₁ = meaningTotal v .top := by
              simpa [meaningTotal, evalWith] using hB
            have hTop : meaningTotal v (Formula.openBinder A₁ .top) = true := by
              rw [← meaningTotal_openBinder_congr v A₁ B₁ .top hReplacement]
              exact hCtrue
            have hEx : meaningTotal v (.ex A₁) = true := by
              rw [meaningTotal_ex]
              simp [hTop]
            exact ⟨.ex A₁, by simp, hEx⟩
      · exact ⟨C, by simp [hC], hCtrue⟩
  | allLeft h ih =>
      -- 全称式が真なら、その本体は任意の式への代入でも真である。
      rename_i A₁ B₁ Γ₁ Δ₁
      intro v hLeft
      have hAll := hLeft (.all A₁) (by simp)
      have ⟨hTop, hBot⟩ := meaningTotal_all_cases v A₁ hAll
      have hInstance : meaningTotal v (Formula.openBinder A₁ B₁) = true := by
        cases hB : meaningTotal v B₁ with
        | false =>
            have hReplacement : meaningTotal v B₁ = meaningTotal v .bot := by
              simpa [meaningTotal, evalWith] using hB
            rw [meaningTotal_openBinder_congr v A₁ B₁ .bot hReplacement]
            exact hBot
        | true =>
            have hReplacement : meaningTotal v B₁ = meaningTotal v .top := by
              simpa [meaningTotal, evalWith] using hB
            rw [meaningTotal_openBinder_congr v A₁ B₁ .top hReplacement]
            exact hTop
      have hPremise :
          ∀ C, C ∈ Formula.openBinder A₁ B₁ ::ₘ Γ₁ → meaningTotal v C = true := by
        intro C hC
        simp only [Multiset.mem_cons] at hC
        rcases hC with hEq | hC
        · simpa [hEq] using hInstance
        · exact hLeft C (by simp [hC])
      rcases ih v hPremise with ⟨D, hD, hDtrue⟩
      exact ⟨D, by simp [hD], hDtrue⟩
  | allRight h hq hΓq hΔq ih =>
      -- qを真・偽に変更して前提を使い、全称量化の両方の値を示す。
      rename_i A₁ Γ₁ Δ₁ q₁
      intro v hLeft
      have hPremise (b : Bool) :
          ∀ C, C ∈ Γ₁ → meaningTotal (updateValuation v q₁ b) C = true := by
        intro C hC
        have hOld := hLeft C hC
        change evalWith (updateValuation v q₁ b) (fun _ => false) C = true
        rw [evalWith_updateValuation v q₁ b (fun _ => false) C (hΓq C hC)]
        exact hOld
      have hStep (b : Bool) :
          (∃ D, D ∈ Δ₁ ∧ meaningTotal v D = true) ∨
            (if b then
              meaningTotal v (Formula.openBinder A₁ .top) = true
            else
              meaningTotal v (Formula.openBinder A₁ .bot) = true) := by
        let v' := updateValuation v q₁ b
        rcases ih v' (hPremise b) with ⟨D, hD, hDtrue⟩
        simp only [Multiset.mem_cons] at hD
        rcases hD with hMain | hD
        · subst D
          right
          cases b with
          | false =>
              have hReplacement : meaningTotal v' (.atom q₁) = meaningTotal v' .bot := by
                simp [meaningTotal, evalWith, updateValuation, v']
              have hBot' :
                  meaningTotal v' (Formula.openBinder A₁ .bot) = true := by
                rw [meaningTotal_openBinder_congr v' A₁ (.atom q₁) .bot hReplacement] at hDtrue
                exact hDtrue
              have hFree : q₁ ∉ (Formula.openBinder A₁ .bot).freeVars := by
                intro hMem
                exact hq (freeVars_openBinder_bot_subset A₁ hMem)
              change evalWith v (fun _ => false) (Formula.openBinder A₁ .bot) = true
              have hBotNew :
                  evalWith (updateValuation v q₁ false) (fun _ => false)
                    (Formula.openBinder A₁ .bot) = true := by
                simpa [meaningTotal, v'] using hBot'
              rw [← evalWith_updateValuation v q₁ false (fun _ => false)
                (Formula.openBinder A₁ .bot) hFree]
              exact hBotNew
          | true =>
              have hReplacement : meaningTotal v' (.atom q₁) = meaningTotal v' .top := by
                simp [meaningTotal, evalWith, updateValuation, v']
              have hTop' :
                  meaningTotal v' (Formula.openBinder A₁ .top) = true := by
                rw [meaningTotal_openBinder_congr v' A₁ (.atom q₁) .top hReplacement] at hDtrue
                exact hDtrue
              have hFree : q₁ ∉ (Formula.openBinder A₁ .top).freeVars := by
                intro hMem
                exact hq (freeVars_openBinder_top_subset A₁ hMem)
              change evalWith v (fun _ => false) (Formula.openBinder A₁ .top) = true
              have hTopNew :
                  evalWith (updateValuation v q₁ true) (fun _ => false)
                    (Formula.openBinder A₁ .top) = true := by
                simpa [meaningTotal, v'] using hTop'
              rw [← evalWith_updateValuation v q₁ true (fun _ => false)
                (Formula.openBinder A₁ .top) hFree]
              exact hTopNew
        · left
          refine ⟨D, hD, ?_⟩
          have hFresh := hΔq D hD
          have hDnew : evalWith (updateValuation v q₁ b) (fun _ => false) D = true := by
            simpa [meaningTotal, v'] using hDtrue
          change evalWith v (fun _ => false) D = true
          rw [← evalWith_updateValuation v q₁ b (fun _ => false) D hFresh]
          exact hDnew
      rcases hStep true with hRight | hTop
      · rcases hRight with ⟨D, hD, hDtrue⟩
        exact ⟨D, by simp [hD], hDtrue⟩
      · rcases hStep false with hRight | hBot
        · rcases hRight with ⟨D, hD, hDtrue⟩
          exact ⟨D, by simp [hD], hDtrue⟩
        · have hTop' : meaningTotal v (Formula.openBinder A₁ .top) = true := by
            simpa using hTop
          have hBot' : meaningTotal v (Formula.openBinder A₁ .bot) = true := by
            simpa using hBot
          have hAll : meaningTotal v (.all A₁) = true := by
            rw [meaningTotal_all]
            simp [hTop', hBot']
          exact ⟨.all A₁, by simp, hAll⟩
  | weakeningLeft h ih =>
      -- 左文脈を拡張しても、元の文脈がすべて真なら前提の条件を満たす。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      apply ih v
      intro C hC
      exact hLeft C (by simp [hC])
  | weakeningRight h ih =>
      -- 右文脈を拡張した場合、既存の真な証人をそのまま残せる。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      rcases ih v hLeft with ⟨C, hC, hCtrue⟩
      exact ⟨C, by simp [hC], hCtrue⟩
  | contractionLeft h ih =>
      -- 左に同じ式が重複しても、仮定からその式の真理値を一度取り出せばよい。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      apply ih v
      intro C hC
      simp only [Multiset.mem_cons] at hC
      rcases hC with hEq | hEq | hC
      · subst C
        exact hLeft A₁ (by simp)
      · subst C
        exact hLeft A₁ (by simp)
      · exact hLeft C (by simp [hC])
  | contractionRight h ih =>
      -- 右の重複を縮約しても、帰納法で得た証人は縮約後にも残る。
      rename_i A₁ Γ₁ Δ₁
      intro v hLeft
      rcases ih v hLeft with ⟨D, hD, hDtrue⟩
      simp only [Multiset.mem_cons] at hD
      rcases hD with hEq | hEq | hD
      · subst D
        exact ⟨A₁, by simp, hDtrue⟩
      · subst D
        exact ⟨A₁, by simp, hDtrue⟩
      · exact ⟨D, by simp [hD], hDtrue⟩
  | cut h₁ h₂ ih₁ ih₂ =>
      -- cut式Aが第一前提の右側に現れた場合、Aを左に加えた第二前提へ渡す。
      -- 第一前提の証人がAでなければ、その証人を結論に引き継ぐ。
      rename_i A₁ Γ₁ Δ₁ Γ₂ Δ₂
      intro v hLeft
      have hLeftΓ₁ : ∀ C, C ∈ Γ₁ → meaningTotal v C = true := by
        intro C hC
        exact hLeft C (by simp [hC])
      rcases ih₁ v hLeftΓ₁ with ⟨C, hC, hCtrue⟩
      simp only [Multiset.mem_cons] at hC
      rcases hC with hEq | hC
      · subst C
        have hLeftSecond : ∀ D, D ∈ A₁ ::ₘ Γ₂ → meaningTotal v D = true := by
          intro D hD
          simp only [Multiset.mem_cons] at hD
          rcases hD with rfl | hD
          · exact hCtrue
          · exact hLeft D (by simp [hD])
        rcases ih₂ v hLeftSecond with ⟨D, hD, hDtrue⟩
        exact ⟨D, by simp [hD], hDtrue⟩
      · exact ⟨C, by simp [hC], hCtrue⟩

-- 式がwell-scopedなら、total評価による健全性から論文の意味論へ移せる。
-- 左辺・右辺の式をwell-scoped条件で評価し直し、LK_soundnessの結論を変換する。
theorem LK_soundness_sequent {Γ Δ : Multiset Formula}
    (derivation : PaperLK.Section3.LK Γ Δ)
    (hΓ : WellScopedContext Γ) (hΔ : WellScopedContext Δ) :
    ∀ v, sequentMeaning v Γ Δ hΓ hΔ := by
  intro v hLeft
  have hTotal : sequentMeaningTotal v Γ Δ := LK_soundness derivation v
  rcases hTotal (by
    intro A hA
    simpa [meaning, meaningTotal] using hLeft A hA) with
    ⟨B, hB, hBtrue⟩
  exact ⟨B, hB, by simpa [meaning, meaningTotal] using hBtrue⟩

-- Lemma 12: every LK-provable theorem is true under every valuation.
theorem lemma12 {A : Formula} (hA : WellScoped 0 A)
    (derivation : PaperLK.Section3.LK 0 (A ::ₘ 0)) :
    ∀ v, meaning v A hA = true := by
  intro v
  have hValid := LK_soundness derivation v
  have hEmpty : ∀ C, C ∈ (0 : Multiset Formula) → meaningTotal v C = true := by
    intro C hC
    simp at hC
  rcases hValid hEmpty with ⟨B, hB, hBtrue⟩
  have hEq : B = A := by simpa using hB
  subst B
  simpa [meaning, meaningTotal] using hBtrue

end PaperSemantics.Section3.LK
