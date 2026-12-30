import QG.Scalar.BlackHoles.Evaporation.Observations.ReturnArray
import QG.Witness.Split
import QG.Canonical.BlackHoles.IncidentCalibration
import QG.Boson.Removal.Bounded
import QG.Boson.Removal.Normal

/-! The ordered return test on the reached terminal array. Its coherent
and ordinary outgoing comparisons use the same unnormalized setting columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Act Arm correlation annihilates wave mass)
open QG.Canonical.BH.IdleLaw
open QG.Canonical.BH.Page (z)
open QG.Recognition
open QG.Witness

namespace QG.Scalar.Evaporation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {cal : Body.Calibration b} {Y : Body.Assignment f cal}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}

private theorem split_left_mul {H K W : Hilbert} (P : Split H K W) (U V : Op H) :
    P.left.pull (U * V) = P.left.pull U * P.left.pull V := by
  apply onTotal (pairTotal P)
  rintro ⟨u, v⟩
  simp only [P.first, mul_apply_eq_comp]

private def returnKraus (s : Live B) :=
  Classical.choice (hasKraus (T.atKey s).join.joint.right.toOperation)

private abbrev ReturnFibre (s : Live B) :=
  Idle (T.atKey s).axes.tensorSpace (returnKraus (T := T) s).index

/-- The actual return-column space retains the full clock, setting frame,
sign and spectator degrees of freedom. -/
abbrev ReturnColumns (s : Live B) :=
  Lp (ReturnFibre (T := T) s) 2 (terminalMeasure (T.atKey s).frame.μ)

private def returnInsert (s : Live B) (U : Op x.H) :
    (T.atKey s).join.total.E →L[ℂ] ReturnFibre (T := T) s :=
  let P := T.atKey s
  let K := returnKraus (T := T) s
  (amplify K.index ((P.axes.tensor.left.pull U).comp P.axes.split.toContinuousLinearMap)).comp
    (stack K.V K.sum K.bound)

private theorem returnInsert_apply (s : Live B) (U : Op x.H) (v : (T.atKey s).join.total.E)
    (j : (returnKraus (T := T) s).index) :
    returnInsert (T := T) s U v j =
      (T.atKey s).axes.tensor.left.pull U ((T.atKey s).axes.split ((returnKraus (T := T) s).V j v)) :=
  rfl

private theorem returnInsert_inner (s : Live B) (U V : Op x.H)
    (u v : (T.atKey s).join.total.E) :
    ⟪returnInsert (T := T) s U u, returnInsert (T := T) s V v⟫_ℂ =
      ⟪u, (T.atKey s).join.joint.right.pull ((T.atKey s).axes.pull (U.adjoint * V)) v⟫_ℂ := by
  let P := T.atKey s
  let K := returnKraus (T := T) s
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  apply (K.pair (P.axes.pull (U.adjoint * V)) u v).congr_fun
  intro j
  simp only [returnInsert_apply, QG.Canonical.PartnerSplit.Data.pull,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [split_left_mul, pullAdjoint, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem view_inner (Z : Sorted N A i h) (s : Live B) (u v : Z.K.E) :
    ⟪Z.view s u, Z.view s v⟫_ℂ = ⟪Z.seen s u, Z.seen s v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four (Z.seen s u) (Z.seen s v)]
  simp only [← map_add, ← map_sub, ← map_smul, ← Z.norm]

private theorem seen_branch (Z : Sorted N A i h) (s : Live B) (v : Letters.E) :
    Z.seen s (Z.branch s v) = Z.branch s v := by
  exact DFunLike.congr_fun (Z.setting.1 s).2 (Z.state v)

/-- Insert a single ordinary operator on the right return leg of the actual
ordered branch, before discarding the spectator coordinates. -/
def sortedReturnColumn (Z : Sorted N A i h) (s : Live B) (U : Op x.H) (v : Letters.E) :
    ReturnColumns (T := T) s :=
  (returnInsert (T := T) s U).compLp (Z.view s (Z.branch s v))

/-- The ordered read pulls back the product once. The two separately
applied columns give precisely that bilinear matrix element. -/
theorem sortedReturnColumn_inner (Z : Sorted N A i h) (s : Live B)
    (U V : Op x.H) (u v : Letters.E) :
    ⟪sortedReturnColumn Z s U u, sortedReturnColumn Z s V v⟫_ℂ =
      ⟪Z.branch s u, (Z.leg s true).pull ((T.atKey s).axes.pull (U.adjoint * V))
        (Z.branch s v)⟫_ℂ := by
  let M := (T.atKey s).axes.pull (U.adjoint * V)
  let v' := (Z.leg s true).pull M (Z.branch s v)
  have hcomm := (Z.onLeg s true M).1.eq
  have hseen : Z.seen s v' = v' := by
    change (Z.seen s * (Z.leg s true).pull M) (Z.branch s v) = _
    rw [hcomm, mul_apply_eq_comp, seen_branch]
  have he : ⟪Z.view s (Z.branch s u), Z.view s v'⟫_ℂ = ⟪Z.branch s u, v'⟫_ℂ := by
    rw [view_inner, seen_branch, hseen]
  change ⟪sortedReturnColumn Z s U u, sortedReturnColumn Z s V v⟫_ℂ = ⟪Z.branch s u, v'⟫_ℂ
  rw [← he, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(returnInsert (T := T) s U).coeFn_compLp (Z.view s (Z.branch s u)),
    (returnInsert (T := T) s V).coeFn_compLp (Z.view s (Z.branch s v)),
    (Z.onLeg s true M).2 (Z.branch s v)] with a hu hv ha
  change ⟪sortedReturnColumn Z s U u a, sortedReturnColumn Z s V v a⟫_ℂ =
    ⟪Z.view s (Z.branch s u) a, Z.view s v' a⟫_ℂ
  rw [show sortedReturnColumn Z s U u a = _ from hu,
    show sortedReturnColumn Z s V v a = _ from hv, returnInsert_inner]
  simpa only [v', M, ite_true] using congrArg (fun z => ⟪Z.view s (Z.branch s u) a, z⟫_ℂ) ha.symm

theorem sortedReturnColumn_sub (Z : Sorted N A i h) (s : Live B)
    (U V : Op x.H) (v : Letters.E) :
    sortedReturnColumn Z s (U - V) v = sortedReturnColumn Z s U v - sortedReturnColumn Z s V v := by
  let u := Z.view s (Z.branch s v)
  apply Lp.ext
  filter_upwards [(returnInsert (T := T) s (U - V)).coeFn_compLp u,
    (returnInsert (T := T) s U).coeFn_compLp u, (returnInsert (T := T) s V).coeFn_compLp u,
    Lp.coeFn_sub (sortedReturnColumn Z s U v) (sortedReturnColumn Z s V v)] with a hUV hU hV hsub
  rw [hsub]
  change sortedReturnColumn Z s (U - V) v a =
    sortedReturnColumn Z s U v a - sortedReturnColumn Z s V v a
  rw [show sortedReturnColumn Z s (U - V) v a = _ from hUV,
    show sortedReturnColumn Z s U v a = _ from hU, show sortedReturnColumn Z s V v a = _ from hV]
  apply lp.ext
  funext j
  simp only [lp.coeFn_sub, Pi.sub_apply, returnInsert_apply, map_sub, sub_apply]

theorem sortedReturnColumn_norm_sq (Z : Sorted N A i h) (s : Live B)
    (U : Op x.H) (v : Letters.E) :
    ‖sortedReturnColumn Z s U v‖^2 = Z.mean s v true ((T.atKey s).axes.pull (U.adjoint * U)) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sortedReturnColumn_inner]
  rfl

/-- The accepted-array inversion at every opening of the same sorted table. -/
def sortedReturnInversions (C : Live B → ℕ)
    (hC : ∀ s, 3 * (T.atKey s).initial < C s ∧ (C s : ℝ) ≤ r s.val.1^4) :
    ∀ s : Live B, Inversion (T.atKey s) :=
  fun s => returnInversion (T.atKey s) (C s) (hC s)

theorem sortedReturnInversions_interference (Z : Sorted N A i h)
    (C : Live B → ℕ) (hC : ∀ s, 3 * (T.atKey s).initial < C s ∧ (C s : ℝ) ≤ r s.val.1^4)
    (s : Live B) (q q' : QG.ScalarModel.BH.IdleLaw.Site) (a a' : Act) (u v : Letters.E) :
    interference Z s (sortedReturnInversions (T := T) C hC s) q q' a a' u v =
      ⟪sortedReturnColumn Z s (back (sortedReturnInversions (T := T) C hC s) q a) u,
        sortedReturnColumn Z s (back (sortedReturnInversions (T := T) C hC s) q' a') v⟫_ℂ :=
  (sortedReturnColumn_inner Z s _ _ _ _).symm

/-- The loss trial compares the ordinary outgoing test and the returned
annihilation on one full branch, independently of the interference choices. -/
theorem sortedReturnColumn_loss (Z : Sorted N A i h) (s : Live B)
    (G : Inversion (T.atKey s)) (q : QG.ScalarModel.BH.IdleLaw.Site) (U : Op x.H) (v : Letters.E) :
    let M := back G q (some (.D, false)) - U
    Z.mean s v true ((T.atKey s).axes.pull (M.adjoint * M)) =
      ‖sortedReturnColumn Z s (back G q (some (.D, false))) v - sortedReturnColumn Z s U v‖^2 := by
  rw [← sortedReturnColumn_sub, sortedReturnColumn_norm_sq]

private theorem returnInsert_norm_le (s : Live B) (U : Op x.H) :
    ‖returnInsert (T := T) s U‖ ≤ ‖U‖ := by
  let P := T.atKey s
  let K := returnKraus (T := T) s
  let M := P.axes.tensor.left.pull U
  have h₁ : ‖M.comp P.axes.split.toContinuousLinearMap‖ ≤ ‖U‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) P.axes.split.norm_toContinuousLinearMap_le).trans
        (pullNorm P.axes.tensor.left.toOperation U))
  change ‖(amplify K.index (M.comp P.axes.split.toContinuousLinearMap)).comp
    (stack K.V K.sum K.bound)‖ ≤ ‖U‖
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (stackBound K.V K.sum K.bound)).trans
      ((amplifyBound K.index _).trans h₁))

/-- The ordinary operator norm bounds the inserted column with its actual
setting weight. The branch is never normalized after sorting. -/
theorem sortedReturnColumn_norm_le (Z : Sorted N A i h) (s : Live B)
    (U : Op x.H) (v : Letters.E) :
    ‖sortedReturnColumn Z s U v‖ ≤ ‖U‖ * ‖Z.branch s v‖ := by
  have hn : ‖Z.view s (Z.branch s v)‖ = ‖Z.branch s v‖ := by
    rw [← Z.norm s, seen_branch]
  unfold sortedReturnColumn
  exact (ContinuousLinearMap.norm_compLp_le _ _).trans
    (by rw [hn]; exact mul_le_mul_of_nonneg_right (returnInsert_norm_le s U) (norm_nonneg _))

private theorem rewound_norm_le (s : Live B) (q : ℕ) :
    ‖rewound (P := T.atKey s) q‖ ≤ 1 := by
  let P := T.atKey s
  have hU : ‖unitaryOp P.walk.U‖ ≤ 1 := P.walk.U.toLinearIsometry.norm_toContinuousLinearMap_le
  have hp : ‖unitaryOp P.walk.U ^ (q + 1)‖ ≤ 1 :=
    (norm_pow_le' _ (Nat.succ_pos q)).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) hU (q + 1))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) P.walk.out.symm.toLinearIsometry.norm_toContinuousLinearMap_le).trans hp)

private theorem back_some_norm_le (s : Live B) (G : Inversion (T.atKey s))
    (q : QG.ScalarModel.BH.IdleLaw.Site) (a : Arm) (up : Bool) :
    ‖back G q (some (a, up))‖ ≤ ‖axisOp G q.2 a‖ := by
  let P := T.atKey s
  let W := rewound (P := P) q.1
  let M := axisOp G q.2 a
  have hw : ‖W‖ ≤ 1 := rewound_norm_le s q.1
  have ha : ‖W.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hm : ‖(if up then M.adjoint else M)‖ = ‖M‖ := by
    split_ifs
    · exact ContinuousLinearMap.adjoint.norm_map M
    · rfl
  change ‖W.adjoint.comp ((if up then M.adjoint else M).comp W)‖ ≤ ‖M‖
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  apply (mul_le_of_le_one_left (norm_nonneg _) ha).trans
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans_eq hm)

/-- The ordinary outgoing insertion, including its adjoint, has the
square-root ceiling bound supplied by the accepted array. -/
theorem sortedReturnColumn_outgoing_norm_le (Z : Sorted N A i h)
    (C : Live B → ℕ) (hC : ∀ s, 3 * (T.atKey s).initial < C s ∧ (C s : ℝ) ≤ r s.val.1^4)
    (s : Live B) (q : QG.ScalarModel.BH.IdleLaw.Site) (up : Bool) (v : Letters.E) :
    ‖sortedReturnColumn Z s (back (sortedReturnInversions (T := T) C hC s) q
      (some (.D, up))) v‖ ≤ Real.sqrt (C s) * ‖Z.branch s v‖ := by
  refine (sortedReturnColumn_norm_le Z s _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (back_some_norm_le s _ q .D up).trans
    (returnInversion_lower_norm_le (T.atKey s) (C s) (hC s) true q.2)

private theorem inner_error_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v u' v' : E) (z : ℂ) {du dv : ℝ} (hu : ‖u - u'‖ ≤ du) (hv : ‖v - v'‖ ≤ dv) :
    ‖⟪u,v⟫_ℂ - z‖ ≤ ‖⟪u',v'⟫_ℂ - z‖ + (du * ‖v‖ + ‖u'‖ * dv) := by
  have he : ⟪u,v⟫_ℂ - z = (⟪u',v'⟫_ℂ - z) +
      (⟪u - u',v⟫_ℂ + ⟪u',v - v'⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))))

private abbrev ReturnSite := QG.ScalarModel.BH.IdleLaw.Site

/-- The canonical stationary entry, with the same setting frequency and
the same distinct-site and identity conventions as the measured test. -/
def returnTarget (F : Barrier) (R m : ℝ) (s : QG.ScalarModel.BH.IdleLaw.Setting) (q q' : ReturnSite) (a a' : Act) : ℂ :=
  if q = q' ∨ a = none ∨ a' = none then correlation F q.2.1 (m * (R * mass s q.2.2)) a a' else 0

/-- Applied-column comparisons to the empirical array. The empirical
Gram error and the two physical column transfers are separate inputs. -/
structure ReturnInterferenceComparison (Z : Sorted N A i h) (G : ∀ s : Live B, Inversion (T.atKey s))
    (S : Finset (Live B)) (q q' : Live B → ReturnSite) (a a' : Act)
    (u v : Letters.E) (m budget : ℝ) where
  left : ∀ s : Live B, ReturnColumns (T := T) s
  right : ∀ s : Live B, ReturnColumns (T := T) s
  leftError : Live B → ℝ
  rightError : Live B → ℝ
  empiricalError : ℝ
  leftComparison : ∀ s ∈ S, ‖sortedReturnColumn Z s (back (G s) (q s) a) u - left s‖ ≤ leftError s
  rightComparison : ∀ s ∈ S, ‖sortedReturnColumn Z s (back (G s) (q' s) a') v - right s‖ ≤ rightError s
  empirical : (∑ s ∈ S, ‖⟪left s, right s⟫_ℂ -
    returnTarget F R m s.val (q s) (q' s) a a' * ⟪Z.branch s u, Z.branch s v⟫_ℂ‖) ≤ empiricalError
  allowance : empiricalError + (∑ s ∈ S,
    (leftError s * ‖back (G s) (q' s) a'‖ * ‖Z.branch s v‖ + ‖left s‖ * rightError s)) ≤ budget

theorem ReturnInterferenceComparison.read {Z : Sorted N A i h}
    {G : ∀ s : Live B, Inversion (T.atKey s)} {S : Finset (Live B)} {q q' : Live B → ReturnSite}
    {a a' : Act} {u v : Letters.E} {m budget : ℝ}
    (E : ReturnInterferenceComparison Z G S q q' a a' u v m budget) :
    (∑ s ∈ S, ‖interference Z s (G s) (q s) (q' s) a a' u v -
      returnTarget F R m s.val (q s) (q' s) a a' * ⟪Z.branch s u, Z.branch s v⟫_ℂ‖) ≤ budget := by
  calc
    _ ≤ ∑ s ∈ S, (‖⟪E.left s, E.right s⟫_ℂ -
         returnTarget F R m s.val (q s) (q' s) a a' * ⟪Z.branch s u, Z.branch s v⟫_ℂ‖ +
        (E.leftError s * ‖back (G s) (q' s) a'‖ * ‖Z.branch s v‖ +
         ‖E.left s‖ * E.rightError s)) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [interference, ← sortedReturnColumn_inner]
      refine (inner_error_le _ _ _ _ _ (E.leftComparison s hs) (E.rightComparison s hs)).trans ?_
      refine add_le_add le_rfl (add_le_add ?_ le_rfl)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sortedReturnColumn_norm_le Z s _ v)
        ((norm_nonneg _).trans (E.leftComparison s hs))
    _ ≤ budget := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add E.empirical le_rfl).trans E.allowance

/-- Separate root-mean-square cutoff and mode errors suffice for the
quadratic loss budget, without a bound on the size of the settings list. -/
theorem returnLoss_allowance_of_rms {ι : Type*} (S : Finset ι) (cut mode : ι → ℝ)
    {bCut bMode δ : ℝ} (hCut : 0 ≤ bCut) (hMode : 0 ≤ bMode) (hδ : bCut + bMode ≤ δ)
    (hCutSq : (∑ s ∈ S, (cut s)^2) ≤ bCut^2) (hModeSq : (∑ s ∈ S, (mode s)^2) ≤ bMode^2) :
    (∑ s ∈ S, (cut s + mode s)^2) ≤ δ^2 := by
  have hprod := mul_le_mul hCutSq hModeSq (Finset.sum_nonneg fun s _ => sq_nonneg (mode s)) (sq_nonneg bCut)
  have hcross : (∑ s ∈ S, cut s * mode s) ≤ bCut * bMode :=
    le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq S cut mode).trans
      (by rw [mul_pow]; exact hprod)) (mul_nonneg hCut hMode)
  calc
    _ = (∑ s ∈ S, (cut s)^2) + 2 * (∑ s ∈ S, cut s * mode s) + (∑ s ∈ S, (mode s)^2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ (bCut + bMode)^2 := by linarith only [hCutSq, hModeSq, hcross,
      show (bCut + bMode)^2 = bCut^2 + 2 * (bCut * bMode) + bMode^2 by ring]
    _ ≤ δ^2 := pow_le_pow_left₀ (add_nonneg hCut hMode) hδ 2

/-- Applied-norm loss data for the separate outgoing-mode trial. The
middle column retains the accepted cutoff and the physical outgoing
operator has the prescribed coherent-vector annihilation law. -/
structure ReturnLossComparison (Z : Sorted N A i h) (G : ∀ s : Live B, Inversion (T.atKey s))
    (S : Finset (Live B)) (q : Live B → ReturnSite) (v : Letters.E) (δ : ℝ) where
  ordinary : Live B → Op x.H
  comparison : ∀ s : Live B, ReturnColumns (T := T) s
  cutoffError : Live B → ℝ
  modeError : Live B → ℝ
  ordinaryLaw : ∀ s ∈ S,
    annihilates x (wave c B.H (T.atKey s).d (q s).2 (-((q s).1 : ℤ))) ⌈R^5⌉₊ (ordinary s)
  cutoffComparison : ∀ s ∈ S,
    ‖sortedReturnColumn Z s (back (G s) (q s) (some (.D, false))) v - comparison s‖ ≤ cutoffError s
  modeComparison : ∀ s ∈ S,
    ‖comparison s - sortedReturnColumn Z s (ordinary s) v‖ ≤ modeError s
  allowance : (∑ s ∈ S, (cutoffError s + modeError s)^2) ≤ δ^2

theorem ReturnLossComparison.read {Z : Sorted N A i h}
    {G : ∀ s : Live B, Inversion (T.atKey s)} {S : Finset (Live B)} {q : Live B → ReturnSite}
    {v : Letters.E} {δ : ℝ} (E : ReturnLossComparison Z G S q v δ) :
    (∀ s ∈ S, annihilates x (wave c B.H (T.atKey s).d (q s).2 (-((q s).1 : ℤ))) ⌈R^5⌉₊
      (E.ordinary s)) ∧
    (∑ s ∈ S, let M := back (G s) (q s) (some (.D, false)) - E.ordinary s
      Z.mean s v true ((T.atKey s).axes.pull (M.adjoint * M))) ≤ δ^2 := by
  refine ⟨E.ordinaryLaw, (Finset.sum_le_sum fun s hs => ?_).trans E.allowance⟩
  rw [sortedReturnColumn_loss]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le_norm_sub_add_norm_sub _ (E.comparison s) _).trans
      (add_le_add (E.cutoffComparison s hs) (E.modeComparison s hs))) 2

/-- Assemble the canonical reflected predicate for the actual sorted run.
The empirical two-column calibration and the outgoing comparison are
required on their respective tests, using the same opening inversions. -/
theorem reflected_of_return_comparisons (Z : Sorted N A i h) (d ε δ : ℝ) (I : Band)
    (C : Live B → ℕ) (hC : ∀ s, 3 * (T.atKey s).initial < C s ∧ (C s : ℝ) ≤ r s.val.1^4)
    (hCoherent : ∀ v, ‖v‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → ∀ y ∈ interior B.pair F i d, ∀ a a',
      ∀ q q' : Live B → ReturnSite, ∀ S ⊆ Z.settings,
      (∀ s ∈ S, window Z s y I (q s) ∧ window Z s y I (q' s)) →
      Nonempty (ReturnInterferenceComparison Z (sortedReturnInversions (T := T) C hC) S q q'
        a a' u v (z B.pair F i y)
        (if (a = none) ≠ (a' = none) ∨ (∀ s ∈ S, q s ≠ q' s) then δ else ε)))
    (hLoss : ∀ v, ‖v‖ ≤ 1 → ∀ y ∈ interior B.pair F i d,
      ∀ q : Live B → ReturnSite, ∀ S ⊆ Z.settings, (∀ s ∈ S, window Z s y I (q s)) →
      Nonempty (ReturnLossComparison Z (sortedReturnInversions (T := T) C hC) S q v δ)) :
    reflected Z d ε δ I := by
  refine ⟨sortedReturnInversions (T := T) C hC, ?_⟩
  intro v hv u hu y hy a a' q q' S hS hwindow
  obtain ⟨E⟩ := hCoherent v hv u hu y hy a a' q q' S hS hwindow
  obtain ⟨W⟩ := hLoss v hv y hy q S hS (fun s hs => (hwindow s hs).1)
  exact ⟨E.read, W.ordinary, W.read⟩

open QG.Canonical.IncidentCalibration (TerminalDecoder)

/-- A recovered barrier return chart gives an applied-column error once its decoded and
working columns are identified on the same actual setting by a bounded map. -/
theorem sortedReturnColumn_error_of_returnChart (Z : Sorted N A i h) (s : Live B)
    (U : Op x.H) (v : Letters.E) {a : QG.Canonical.BH.Inputs B}
    {X : TerminalDecoder a} {t : ℝ} (H : X.ReturnChart R t) (hR : 0 < R)
    (v₀ : x.H.E) (m : ℕ) (hRecovery : H.recovers hR v₀ m)
    (Q : Lp x.H.E 2 (TerminalDecoder.sectionMeasure a R) →L[ℂ] ReturnColumns (T := T) s)
    (ideal : ReturnColumns (T := T) s) (M : ℝ) (hQ : ‖Q‖ ≤ M)
    (hReached : sortedReturnColumn Z s U v = Q (H.pre (X.decode R t v₀)))
    (hIdeal :
      let P := a.released.placement R
      let stopped := f.stopped.symm v₀
      let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
      ideal = Q ((a.released.whole R hR t true).toContinuousLinearMap.adjoint out)) :
    ‖sortedReturnColumn Z s U v - ideal‖ ≤ M * (R^m)⁻¹ := by
  let P := a.released.placement R
  let stopped := f.stopped.symm v₀
  let out := (P.output.square (P.working stopped)).toLp (P.output.read (P.working stopped))
  let V := a.released.whole R hR t true
  let u := H.pre (X.decode R t v₀)
  have hu : ‖u - V.toContinuousLinearMap.adjoint out‖ ≤ (R^m)⁻¹ := by
    change ‖u - V.toContinuousLinearMap.adjoint out‖ + ‖V u - out‖ +
      ‖X.decode R t v₀ - X.live (X.decode R t v₀)‖ + ‖stopped - P.working stopped‖ ≤ _ at hRecovery
    linarith only [hRecovery, norm_nonneg (V u - out),
      norm_nonneg (X.decode R t v₀ - X.live (X.decode R t v₀)),
      norm_nonneg (stopped - P.working stopped)]
  have hM : 0 ≤ M := (norm_nonneg Q).trans hQ
  rw [hReached, show ideal = Q (V.toContinuousLinearMap.adjoint out) from hIdeal, ← map_sub]
  exact (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hu hM))

section FiniteAnnihilator

open QG.Boson QG.Boson.Removal
open scoped ComplexConjugate

open private entry_coherent_integral from QG.Boson.Removal.Normal

private theorem return_dm_zero_probability : IsProbabilityMeasure (dm 0) := by
  constructor
  have hcount : (Measure.count : Measure (Spins 0)) Set.univ = 1 := by
    simp [Measure.count_univ]
  rw [dm, ← Set.univ_prod_univ, Measure.prod_prod, hcount, mul_one]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure Space3)) Set.univ = 1
  simp

private theorem return_one_mode_pair {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) :
    (∫ p : Modes 1, conj (modeProd g p) * modeProd h p ∂dm 1) = pairAmp g h := by
  have hi := ((modeProd_memLp (d := 1) hg).star).integrable_mul (modeProd_memLp hh)
  change Integrable (fun p : Modes 1 => conj (modeProd g p) * modeProd h p) (dm 1) at hi
  rw [dm, integral_prod _ hi]
  simp only [integral_count, modeProd, Fin.prod_univ_one, pairAmp]
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).integral_comp'
    (fun k => ∑ i, conj (g k i) * h k i)]
  apply integral_congr_ae
  exact ae_of_all _ fun k =>
    Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Component)) _ _ (fun _ => rfl)

private def returnSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem returnSectors_expVec (x : Realized c) {g : Amp} (hg : Amplitude g) :
    x.F.expVec g = (returnSectors x).expVec g := by
  apply (returnSectors x).ext
  intro j
  exact (x.F.exponential g hg j).trans ((returnSectors x).exponential hg j).symm

set_option maxHeartbeats 800000 in
/-- A genuine Fock amplitude has a bounded annihilator with the exact
finite spectator cutoff used by the separate canonical loss test. -/
theorem return_finite_annihilator_with_bound (x : Realized c) {g : Amp}
    (hg : Amplitude g) (n : ℕ) :
    ∃ U : Op x.H, annihilates x g n U ∧ ‖U‖ ≤ 9 * Real.sqrt (n + 1) * normAmp g := by
  let S := returnSectors x
  let _ := return_dm_zero_probability
  let K (p : Modes 0 × Modes 1) : ℂ := conj (modeProd g p.2)
  let M : QG.Boson.Removal.Kernel 0 1 := fun j p => if j < n then K p.1 else 0
  let D (p : Modes 0 × Modes 1) : ℂ := (Real.sqrt (n + 1) : ℂ) * K p
  have hK : MemLp K 2 ((dm 0).prod (dm 1)) :=
    (modeProd_memLp (d := 1) hg).star.comp_measurePreserving measurePreserving_snd
  have hD : MemLp D 2 ((dm 0).prod (dm 1)) := hK.const_mul _
  have hM (j : ℕ) : AEStronglyMeasurable (M j) (((dm 0).prod (dm 1)).prod (dm j)) := by
    by_cases hj : j < n
    · simpa only [M, ite_eq_left hj] using hK.aestronglyMeasurable.comp_fst (ν := dm j)
    · simpa only [M, ite_eq_right hj] using
        (aestronglyMeasurable_const (b := (0 : ℂ))
          (μ := ((dm 0).prod (dm 1)).prod (dm j)))
  have hBound (j : ℕ) : ∀ᵐ p ∂((dm 0).prod (dm 1)).prod (dm j),
      ‖M j p‖ ≤ ‖D p.1‖ * Removal.weight (fun _ => 1) p.1.1 p.2 *
        Removal.weight (fun _ => 1) p.1.2 p.2 := by
    apply Eventually.of_forall
    intro p
    have hl : Removal.weight (fun _ => 1) p.1.1 p.2 = 1 := by simp [Removal.weight]
    have hr : Removal.weight (fun _ => 1) p.1.2 p.2 = (Real.sqrt (j + 1))⁻¹ := by
      simp [Removal.weight, Removal.J, one_div, Real.sqrt_inv, add_comm]
    rw [hl, hr, mul_one]
    by_cases hj : j < n
    · have hpos : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hle : Real.sqrt (j + 1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.succ_le_succ hj.le
      simp only [M, ite_eq_left hj, D, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ = Real.sqrt (j + 1 : ℝ) * ‖K p.1‖ * (Real.sqrt (j + 1))⁻¹ := by
          rw [mul_right_comm, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ _ := by gcongr
    · simp only [M, ite_eq_right hj, norm_zero]
      positivity
  have hMode : (∫ p : Modes 1, ‖modeProd g p‖^2 ∂dm 1) = (pairAmp g g).re := by
    have hPair := congrArg Complex.re (return_one_mode_pair hg hg)
    have hi := ((modeProd_memLp (d := 1) hg).star).integrable_mul (modeProd_memLp (d := 1) hg)
    change Integrable (fun p : Modes 1 => conj (modeProd g p) * modeProd g p) (dm 1) at hi
    calc
      _ = ∫ p : Modes 1, RCLike.re (conj (modeProd g p) * modeProd g p) ∂dm 1 := by
        apply integral_congr_ae (ae_of_all _ fun p => ?_)
        change ‖modeProd g p‖^2 = (conj (modeProd g p) * modeProd g p).re
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = _ := (integral_re hi).trans hPair
  let C := Real.sqrt (n + 1 : ℝ)
  have hSize :
      (∫ p : Modes 0 × Modes 1, ‖D p‖^2 ∂(dm 0).prod (dm 1)) = C^2 * (pairAmp g g).re := by
    have he (p : Modes 0 × Modes 1) : ‖D p‖^2 = C^2 * ‖modeProd g p.2‖^2 := by
      simp only [D, K, C, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_conj, mul_pow]
    simp_rw [he, integral_const_mul]
    rw [integral_fun_snd (fun p : Modes 1 => ‖modeProd g p‖^2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, hMode]
  obtain ⟨U, hUNorm, hU⟩ := bounded_form S (by decide : 0 ≤ 2) (by decide : 1 ≤ 2)
    (fun _ => zero_le_one) measurable_const hD hM hBound
  rw [hSize, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq (Real.sqrt_nonneg _), ← mul_assoc] at hUNorm
  refine ⟨U, fun a b ha hb => ?_, hUNorm⟩
  rw [returnSectors_expVec x ha, returnSectors_expVec x hb, hU]
  unfold Removal.form
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    simp only [M, ite_eq_left hjn]
    change (∫ p, entry K (S.wave (0 + j) (S.expVec a)) (S.wave (1 + j) (S.expVec b)) p
      ∂((dm 0).prod (dm 1)).prod (dm j)) = _
    rw [entry_coherent_integral S hK ha hb, exponential_inner]
    congr 1
    calc
      _ = ∫ p : Modes 0 × Modes 1, conj (modeProd g p.2) * modeProd b p.2
          ∂(dm 0).prod (dm 1) := by simp [K, modeProd]
      _ = _ := by
        rw [integral_fun_snd (fun p : Modes 1 => conj (modeProd g p) * modeProd b p),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact return_one_mode_pair hg hb
  · intro j hj
    simp [M, show ¬j < n from fun hlt => hj (Finset.mem_range.mpr hlt)]

/-- The finite-cutoff physical annihilator used by the reflected loss test. -/
theorem return_finite_annihilator (x : Realized c) {g : Amp} (hg : Amplitude g) (n : ℕ) :
    ∃ U : Op x.H, annihilates x g n U :=
  let ⟨U, h, _⟩ := return_finite_annihilator_with_bound x hg n
  ⟨U, h⟩

end FiniteAnnihilator

end QG.Scalar.Evaporation
