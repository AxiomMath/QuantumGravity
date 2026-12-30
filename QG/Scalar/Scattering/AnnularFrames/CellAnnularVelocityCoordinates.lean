import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry
import QG.Scalar.Scattering.Collision.Angular.AngularBoostMeasure
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The Lorentz invariant velocity measure on the future unit hyperboloid. -/

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Boson

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open private det_id_add_smulRight from QG.Scalar.Scattering.Collision.Angular.AngularBoostMeasure
open private lorentz_unit_future residualPairBoost residualPairBoost_fixes_unit
  restSpatialIsometry restFix_apply from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private velocityMeasure_isometry from QG.Scalar.Scattering.AnnularFrames.CellAnnularInjectionSymmetry

private abbrev temporal (u : Space3) : ℝ := (velocityFour u).1

private theorem temporal_pos (u : Space3) : 0 < temporal u :=
  Real.sqrt_pos.2 (by positivity)

private theorem temporal_sq (u : Space3) : temporal u ^ 2 = 1 + ‖u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem velocityFour_future (u : Space3) : velocityFour u ∈ futureCone := by
  change ‖u‖ < temporal u
  exact (sq_lt_sq₀ (norm_nonneg _) (temporal_pos u).le).mp (by rw [temporal_sq]; linarith)

private theorem velocityFour_square (u : Space3) :
    minkowski (velocityFour u) (velocityFour u) = -1 := by
  rw [minkowski, real_inner_self_eq_norm_sq]
  change -temporal u * temporal u + ‖u‖^2 = -1
  nlinarith only [temporal_sq u]

/-- The spatial coordinates of the Lorentz action on the future unit hyperboloid. -/
def velocityAction (A : Lorentz) (u : Space3) : Space3 := (A.L (velocityFour u)).2

theorem velocityFour_action (A : Lorentz) (u : Space3) :
    velocityFour (velocityAction A u) = A.L (velocityFour u) := by
  let p := A.L (velocityFour u)
  have hp : ‖p.2‖ < p.1 := lorentz_mem_futureCone A (velocityFour_future u)
  have h := A.metric (velocityFour u) (velocityFour u)
  change minkowski p p = _ at h
  rw [velocityFour_square, minkowski, real_inner_self_eq_norm_sq] at h
  apply Prod.ext
  · change temporal p.2 = p.1
    exact (sq_eq_sq₀ (temporal_pos p.2).le ((norm_nonneg _).trans hp.le)).mp
      (by nlinarith only [h, temporal_sq p.2])
  · rfl

private theorem velocityAction_injective (A : Lorentz) : Injective (velocityAction A) := by
  intro u v h
  have hp := congrArg velocityFour h
  rw [velocityFour_action, velocityFour_action] at hp
  exact congrArg Prod.snd (A.L.injective hp)

private theorem velocityAction_surjective (A : Lorentz) : Surjective (velocityAction A) := by
  intro u
  refine ⟨velocityAction (inverseBoost A) u, ?_⟩
  change (A.L (velocityFour (velocityAction (inverseBoost A) u))).2 = u
  rw [velocityFour_action]
  change (A.L (A.L.symm (velocityFour u))).2 = u
  rw [A.L.apply_symm_apply]
  rfl

private theorem temporal_hasFDerivAt (u : Space3) :
    HasFDerivAt temporal ((temporal u)⁻¹ • innerSL ℝ u) u := by
  let f (v : Space3) := 1 + ‖v‖^2
  have h : HasFDerivAt f ((2 : ℝ) • innerSL ℝ u) u := by
    simpa only [two_nsmul, two_smul] using
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add 1
  have hs := h.sqrt (show f u ≠ 0 by dsimp [f]; positivity)
  have hsc : (1 / (2 * temporal u)) • ((2 : ℝ) • innerSL ℝ u) =
      (temporal u)⁻¹ • innerSL ℝ u := by
    rw [smul_smul]
    congr 1
    field_simp [(temporal_pos u).ne']
  change HasFDerivAt (fun v => Real.sqrt (f v)) _ u
  rw [← hsc]
  exact hs

def velocityBoost (P : Four) (u : Space3) : Space3 := (boostTo P (velocityFour u)).2

private def velocityBoostDeriv (P : Four) (u : Space3) : Space3 →L[ℝ] Space3 :=
  let m := invariantMass P
  let a := m⁻¹ • ((temporal u)⁻¹ • innerSL ℝ u + (P.1 + m)⁻¹ • innerSL ℝ P.2)
  ContinuousLinearMap.id ℝ Space3 + a.smulRight P.2

private theorem velocityBoost_hasFDerivAt (P : Four) (u : Space3) :
    HasFDerivAt (velocityBoost P) (velocityBoostDeriv P u) u := by
  let m := invariantMass P
  have hcoef := ((temporal_hasFDerivAt u).add
    (((innerSL ℝ P.2).hasFDerivAt (x := u)).const_smul (P.1 + m)⁻¹)).const_smul m⁻¹
  have h := (hasFDerivAt_id u).add (hcoef.smul_const P.2)
  convert h using 1
  all_goals try rfl
  funext y
  change y + ((temporal y + ⟪P.2, y⟫_ℝ / (P.1 + m)) / m) • P.2 =
    y + (m⁻¹ * (temporal y + (P.1 + m)⁻¹ * ⟪P.2, y⟫_ℝ)) • P.2
  congr 2
  simp only [div_eq_mul_inv]
  ring

/-- The spatial Jacobian of a boost equals outgoing over incoming four-velocity time. -/
theorem velocityBoost_det (P : Four) (hP : ‖P.2‖ < P.1) (u : Space3) :
    (fderiv ℝ (velocityBoost P) u).det = temporal (velocityBoost P u) / temporal u := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hp : 0 < P.1 + m := add_pos ((norm_nonneg _).trans_lt hP) hm
  have hu := temporal_pos u
  have hm₂ : ‖P.2‖ ^ 2 = P.1 ^ 2 - m ^ 2 := by
    linarith [invariantMass_sq_of_future P hP]
  have htime : temporal (velocityBoost P u) = (boostTo P (velocityFour u)).1 :=
    congrArg Prod.fst (velocityFour_action (pairBoost P hP) u)
  rw [(velocityBoost_hasFDerivAt P u).fderiv, velocityBoostDeriv,
    det_id_add_smulRight, htime]
  simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, hm₂]
  change 1 + m⁻¹ * ((temporal u)⁻¹ * ⟪u, P.2⟫_ℝ +
    (P.1 + m)⁻¹ * (P.1 ^ 2 - m ^ 2)) =
    (P.1 * temporal u + ⟪P.2, u⟫_ℝ) / m / temporal u
  rw [real_inner_comm u P.2]
  field_simp [hm.ne', hp.ne', hu.ne']
  ring

private theorem velocityBoost_measurePreserving (P : Four) (hP : ‖P.2‖ < P.1) :
    MeasurePreserving (velocityBoost P) velocityMeasure velocityMeasure := by
  let A := pairBoost P hP
  let b := velocityBoost P
  let d (u : Space3) := ENNReal.ofReal (temporal u)⁻¹
  have hd : Measurable d := by unfold d temporal velocityFour; fun_prop
  have hb : Measurable b := by unfold b velocityBoost boostTo velocityFour; fun_prop
  have hi : b '' univ = univ := image_univ.trans (range_eq_univ.mpr (velocityAction_surjective A))
  refine ⟨hb, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ u, f u ∂Measure.map b (volume.withDensity d)) =
    ∫⁻ u, f u ∂volume.withDensity d
  rw [lintegral_map hf hb]
  change (∫⁻ u, (f ∘ b) u ∂volume.withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp hb),
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f := velocityBoost P) (f' := fderiv ℝ (velocityBoost P)) volume MeasurableSet.univ
    (fun u _ => (velocityBoost_hasFDerivAt P u).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (velocityAction_injective A).injOn (fun u => d u * f u)
  rw [show velocityBoost P '' univ = univ from hi, Measure.restrict_univ] at H
  change (∫⁻ u, d u * f (b u)) = ∫⁻ u, d u * f u
  rw [H]
  apply lintegral_congr
  intro u
  simp only [← mul_assoc, velocityBoost_det P hP u, b]
  rw [abs_of_pos (div_pos (temporal_pos _) (temporal_pos _)),
    ← ENNReal.ofReal_mul (div_nonneg (temporal_pos _).le (temporal_pos _).le)]
  congr 2
  change ENNReal.ofReal (temporal u)⁻¹ = ENNReal.ofReal
    ((temporal (velocityBoost P u) / temporal u) * (temporal (velocityBoost P u))⁻¹)
  congr 1
  field_simp [(temporal_pos u).ne', (temporal_pos (velocityBoost P u)).ne']

/-- Every proper future Lorentz transformation preserves the velocity measure. -/
theorem velocityAction_measurePreserving (A : Lorentz) :
    MeasurePreserving (velocityAction A) velocityMeasure velocityMeasure := by
  let e : Four := (1,0)
  have he : e ∈ futureCone := by change ‖(0 : Space3)‖ < 1; norm_num
  let P := A.L e
  let B := residualPairBoost A e he
  let hB := residualPairBoost_fixes_unit A e he
  let R := restSpatialIsometry B hB
  have hP : ‖P.2‖ < P.1 := lorentz_unit_future A
  have hfun : velocityAction A = velocityBoost P ∘ R := by
    funext u
    have hR : B.L (velocityFour u) = velocityFour (R u) := by
      rw [restFix_apply B hB]
      exact Prod.ext (by change temporal u = temporal (R u); simp [temporal, velocityFour]) rfl
    have hact : B.L (velocityFour u) = rest P (A.L (velocityFour u)) := by
      change rest P (A.L (boostTo e (velocityFour u))) = _
      rw [boostTo_at_rest (show (1 : ℝ) > 0 by norm_num)]
    change (A.L (velocityFour u)).2 = (boostTo P (velocityFour (R u))).2
    rw [← hR, hact, boostTo_rest P hP]
  rw [hfun]
  exact (velocityBoost_measurePreserving P hP).comp (velocityMeasure_isometry R)

end QG.Scalar.Scattering.AnnularFrame
