import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilSpatialCut
import Mathlib.MeasureTheory.Measure.Count

/-! The native translating precut survives the original continuation on every slot. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening RecoilSpace moving seed)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalRecoilPrecutSupport

open QG.Witness (pairWith pairNorm)
open PhysicalPackedCoefficientSynthesis (JointContinuation recoilKey)
open PhysicalPackedContinuationL2 (moving_le)
open PhysicalOrderedLowResidual (TotalMomentum recoilKey_fixed recoilKey_residual_of_keyMomentum)
open PhysicalRecoilMomentum (continuedInput continuedInput_ae ContinuedInputMomentum
  precut_fourier_momentum transform_totalMomentum)
open PhysicalRecoilSpatialCut (timeFibre timeFibre_ae timeFibre_fourier_support)
open private momentumEvent totalMomentum_iff_fixed from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedLowResidual
open private op_le_apply free_le forward_continuous lifted_action
  moving_aestronglyMeasurable pair_aestronglyMeasurable
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {radius : Radius} {p : Body.Calibration radius}

variable (G : Feed p P)

private abbrev JoinMeasurable (P : Opening B s) : Prop :=
  ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u)

private def fibreTerm (z : Slot) (g : Mat3) (a : PartnerFrame.Signs)
    (l : Option P.partnerFrame.Index) (j : Fin P.orient) (t : ℝ) : Op x.H :=
  let b := t - opens s
  let new := P.axes.rotate g a (moving P G.E z b l (seed G g a j))
  (G.place z l).comp ((P.join.mix b).comp
    ((pairWith P.join.joint new).comp (x.F.free (c.length*t))))

private theorem fibreTerm_norm (z : Slot) (g : Mat3) (a : PartnerFrame.Signs)
    (l : Option P.partnerFrame.Index) (j : Fin P.orient) (t : ℝ) :
    ‖fibreTerm G z g a l j t‖ ≤ ‖G.place z l‖ * (2 * ‖seed G g a j‖) := by
  let b := t - opens s
  let new := P.axes.rotate g a (moving P G.E z b l (seed G g a j))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let input := P.join.joint.pair (x.F.free (c.length*t) u) new
  change ‖G.place z l (P.join.mix b input)‖ ≤ _
  have hNew : ‖new‖ ≤ 2 * ‖seed G g a j‖ := by
    unfold new
    rw [LinearIsometryEquiv.norm_map]
    exact moving_le P G.E z b l _
  have hInput : ‖P.join.mix b input‖ ≤ (2 * ‖seed G g a j‖) * ‖u‖ := by
    calc
      _ ≤ ‖input‖ := op_le_apply _ (P.join.Γ b).1 _
      _ ≤ _ := by
        unfold input
        rw [pairNorm, mul_comm]
        exact mul_le_mul hNew (free_le _ _) (norm_nonneg _) (by positivity)
  exact ((G.place z l).le_opNorm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hInput (norm_nonneg _))

private theorem fibreTerm_measurable (hJoin : JoinMeasurable P) (z : Slot) (g : Mat3)
    (a : PartnerFrame.Signs) (l : Option P.partnerFrame.Index) (j : Fin P.orient) (u : x.H.E) :
    StronglyMeasurable (fun t => fibreTerm G z g a l j t u) := by
  let age (t : ℝ) := t - opens s
  have ha : Measurable age := measurable_id.sub measurable_const
  let new (t : ℝ) := P.axes.rotate g a (moving P G.E z (age t) l (seed G g a j))
  let old (t : ℝ) := x.F.free (c.length*t) u
  have hOld : AEStronglyMeasurable old Measure.count :=
    ((forward_continuous x.F.energy c.hbar u).comp
      (continuous_const.mul continuous_id)).stronglyMeasurable.aestronglyMeasurable
  have hNew : AEStronglyMeasurable new Measure.count :=
    (P.axes.rotate g a).continuous.comp_aestronglyMeasurable
      (moving_aestronglyMeasurable P G.E z l ha aestronglyMeasurable_const)
  have hMixed := lifted_action (T := fun y t => P.join.mix t y)
    (fun _ => ContinuousLinearMap.continuous _) hJoin ha
    (pair_aestronglyMeasurable P.join.joint hOld hNew)
  have hA : AEStronglyMeasurable (fun t => fibreTerm G z g a l j t u) Measure.count :=
    (G.place z l).continuous.comp_aestronglyMeasurable hMixed
  have he := funext (Measure.ae_count_iff.mp hA.ae_eq_mk)
  rw [he]
  exact hA.stronglyMeasurable_mk

private def placeTerm (hJoin : JoinMeasurable P) (v : x.H.E) (z : Slot) (g : Mat3)
    (a : PartnerFrame.Signs) (i : Option P.partnerFrame.Index × Fin P.orient) : RecoilSpace x.H :=
  timeFibre (‖G.place z i.1‖ * (2 * ‖seed G g a i.2‖)) (fibreTerm G z g a i.1 i.2)
    (fibreTerm_norm G z g a i.1 i.2) (fibreTerm_measurable G hJoin z g a i.1 i.2)
    (G.precut.apply (G.old i.2 v))

private theorem placeTerm_ae (hJoin : JoinMeasurable P) (v : x.H.E) (z : Slot) (g : Mat3)
    (a : PartnerFrame.Signs) (i : Option P.partnerFrame.Index × Fin P.orient) :
    placeTerm G hJoin v z g a i =ᵐ[volume] fun q : Four =>
      fibreTerm G z g a i.1 i.2 q.1 (G.precut.apply (G.old i.2 v) q) :=
  timeFibre_ae _ _ _ _ _

private theorem placeTerm_support (hJoin : JoinMeasurable P) (v : x.H.E) (z : Slot) (g : Mat3)
    (a : PartnerFrame.Signs) (i : Option P.partnerFrame.Index × Fin P.orient) :
    ∀ᵐ q ∂(volume : Measure Four),
      r s.1 ^ (1 / 4 : ℝ) < ‖q.2‖ → G.recoil.fourier (placeTerm G hJoin v z g a i) q = 0 := by
  have h := timeFibre_fourier_support G.recoil (‖G.place z i.1‖ * (2 * ‖seed G g a i.2‖))
    (fibreTerm G z g a i.1 i.2) (fibreTerm_norm G z g a i.1 i.2)
    (fibreTerm_measurable G hJoin z g a i.1 i.2) (G.precut.apply (G.old i.2 v))
    (S := {p : Space3 | ‖p‖ ≤ r s.1 ^ (1 / 4 : ℝ)})
    (measurableSet_le continuous_norm.measurable measurable_const)
    ((precut_fourier_momentum G (G.old i.2 v)).mono fun _ hp hN => hp (lt_of_not_ge hN))
  exact h.mono fun _ hp hOut => hp (not_le_of_gt hOut)

private theorem continuedInput_eq_terms (hJoin : JoinMeasurable P) {v : x.H.E} {z : Slot}
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) :
    ∀ᵐ g ∂P.frame.μ, continuedInput U g a = ∑ i, placeTerm G hJoin v z g a i := by
  filter_upwards [continuedInput_ae U a] with g hU
  let W := placeTerm G hJoin v z g a
  have hTerms : ∀ᵐ q ∂(volume : Measure Four), ∀ i,
      W i q = fibreTerm G z g a i.1 i.2 q.1 (G.precut.apply (G.old i.2 v) q) :=
    ae_all_iff.mpr (placeTerm_ae G hJoin v z g a)
  apply Lp.ext
  filter_upwards [hU, hTerms, Lp.coeFn_fun_finsetSum Finset.univ W] with q hq hT hSum
  rw [hq, hSum]
  rw [Fintype.sum_prod_type]
  unfold QG.Canonical.BH.IdleLaw.travelling
  simp only [map_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => (hT (l, j)).symm

/-- The exact native old spatial cut holds on the whole
continuation before the final common restoration. -/
theorem continuedInput_precut_support
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    {v : x.H.E} {z : Slot}
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ q ∂(volume : Measure Four),
      r s.1 ^ (1 / 4 : ℝ) < ‖q.2‖ → G.recoil.fourier (continuedInput U g a) q = 0 := by
  filter_upwards [continuedInput_eq_terms G hJoin U a] with g hW
  let W i := G.recoil.fourier (placeTerm G hJoin v z g a i)
  rw [hW, map_sum]
  have hSupport : ∀ᵐ q ∂(volume : Measure Four), ∀ i,
      r s.1 ^ (1 / 4 : ℝ) < ‖q.2‖ → W i q = 0 :=
    ae_all_iff.mpr (placeTerm_support G hJoin v z g a)
  filter_upwards [hSupport, Lp.coeFn_fun_finsetSum Finset.univ W] with q hS hSum hOut
  change (∑ i, W i) q = 0
  rw [hSum]
  exact Finset.sum_eq_zero fun i _ => hS i hOut

/-- The radius comparison for the manuscript total-momentum cut. -/
theorem precut_radius_le (j : ℕ) (h : 8 ≤ j) :
    r j ^ (1 / 4 : ℝ) ≤ 0.02 * r j := by
  have hPos : 0 < r j := by unfold r; positivity
  have h64 : (64 : ℝ) ≤ r j ^ (3 / 4 : ℝ) := by
    have h8 : r 8 ≤ r j := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    have h := Real.rpow_le_rpow (by unfold r; positivity) h8 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hE : r 8 ^ (3 / 4 : ℝ) = 64 := by
      unfold r
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show ((8 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rwa [hE] at h
  have hMul : r j ^ (1 / 4 : ℝ) * r j ^ (3 / 4 : ℝ) = r j := by
    rw [← Real.rpow_add hPos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  have hScaled := mul_le_mul_of_nonneg_left h64 (Real.rpow_nonneg hPos.le (1 / 4 : ℝ))
  rw [hMul] at hScaled
  linarith

/-- The original continuation meets the native input
momentum cut whenever its original precut radius fits inside the
manuscript enclosure. -/
theorem continuedInput_momentum
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    {v : x.H.E} {z : Slot}
    (hRadius : r s.1 ^ (1 / 4 : ℝ) ≤ 0.02 * r s.1)
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) :
    ContinuedInputMomentum U a :=
  (continuedInput_precut_support G hJoin U a).mono fun _ hg =>
    hg.mono fun _ hq hOut => hq (hRadius.trans_lt hOut)

/-- The restored Fourier field meets the literal total momentum cut on every slot. -/
theorem transform_totalMomentum_of_precut
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    {v : x.H.E} {z : Slot} (hRadius : r s.1 ^ (1 / 4 : ℝ) ≤ 0.02 * r s.1)
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Four), TotalMomentum x s q.2.2 (U.transform a q) :=
  transform_totalMomentum U a (continuedInput_momentum G hJoin hRadius U a)

/-- Total momentum has the same fixed carrier coordinate throughout the
guarded radial integral, so every original packed key inherits the cut. -/
theorem recoilKey_totalMomentum_of_precut
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    {v : x.H.E} {z : Slot} (hRadius : r s.1 ^ (1 / 4 : ℝ) ≤ 0.02 * r s.1)
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume) :
    ∀ᵐ q ∂P.frame.μ.prod (volume : Measure Space3),
      TotalMomentum x s q.2 (recoilKey P (U.transform a) j q) := by
  let T (q : Mat3 × Space3) := QG.Scalar.Binding.RowMomentum.cut x (momentumEvent s q.2)
  have hMomentum := transform_totalMomentum_of_precut G hJoin hRadius U a
  have hFixed := recoilKey_fixed T (U.square a)
    (hMomentum.mono fun _ hq => (totalMomentum_iff_fixed _ _).mp hq) j (hk.restrict _)
  exact hFixed.mono fun _ hq => (totalMomentum_iff_fixed _ _).mpr hq

/-- Each low or empty key of the actual feed satisfies the complete
residual enclosure once the native precut radius fits its total-momentum
bound. -/
theorem recoilKey_residual_of_precut
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t : ℝ => P.join.mix t u))
    {v : x.H.E} {z : Slot}
    (hLow : QG.ScalarModel.BH.IdleLaw.mass s z.amount ≤ threshold s)
    (hRadius : r s.1 ^ (1 / 4 : ℝ) ≤ 0.02 * r s.1)
    (U : JointContinuation G v z) (a : PartnerFrame.Signs) (j : Fin P.packed.n)
    (hk : MemLp (P.packed.key j) 2 volume) :
    EmissionSpace.Residual x p s P.frame.μ P.initial P.d.partner G.bodies.τ G.bodies.C
      (recoilKey P (U.transform a) j) :=
  recoilKey_residual_of_keyMomentum G hLow U a j hk
    (recoilKey_totalMomentum_of_precut G hJoin hRadius U a j hk)

end QG.Scalar.Microscopic.PhysicalRecoilPrecutSupport
