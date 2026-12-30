import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT

/-! The averaged displacement equation from the matched mixed Gauss identity. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Matrix Topology
open QG.Geometry (kappa_pos)

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 600000

open private matchedSky_smoothAt freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry freeMetricEntry_symm
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private freePositionTT freePositionTT_smooth from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT
open private velocityAngular velocityAngular_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity
open private oddVectorPolynomial_smooth oddVectorPolynomial_eq from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private def rayDisplacement (U : ℝ → Rays) (p : Space3 × ℝ) : Four :=
  deriv (fun a => U a p.1 p.2) 0

private theorem rayDisplacement_contDiffAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (p : Space3 × ℝ) (hn : 0 < ‖p.1‖) (hr : 0 < p.2) :
    ContDiffAt ℝ 1 (rayDisplacement U) p := by
  let V (q : ℝ × Space3 × ℝ) := U q.1 q.2.1 q.2.2
  let R (q : Space3 × ℝ) : ℝ × Space3 × ℝ := (0,q)
  have hV : ContDiffAt ℝ 2 V (R p) := matchedSky_smoothAt hU hn hr
  have hR : ContDiff ℝ 1 R := by unfold R; fun_prop
  have hD := ((hV.fderiv_right (m := 1) (by norm_num)).comp p hR.contDiffAt).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × Space3 × ℝ)))
  apply hD.congr_of_eventuallyEq
  have hNear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 V (R q) :=
    hR.continuous.continuousAt.tendsto.eventually (hV.eventually (by norm_num))
  filter_upwards [hNear] with q hq
  exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))).deriv

private theorem rayDisplacement_affine_hasDerivAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (p : Space3 × ℝ) (hn : 0 < ‖p.1‖) (hr : 0 < p.2) :
    HasDerivAt (fun t => rayDisplacement U (p.1,t))
      (fderiv ℝ (rayDisplacement U) p (0,1)) p.2 := by
  have h := ((rayDisplacement_contDiffAt hU p hn hr).differentiableAt one_ne_zero).hasFDerivAt
  change HasFDerivAt (rayDisplacement U) _ (p.1,p.2) at h
  exact h.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

private theorem oddCurl_quadrupole_continuous (H : Harmonics) (j : Fin 5) :
    Continuous (oddCurl (H.atMode (oddQuadrupoleMode j))) := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  have h := (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    (continuous_pi fun i => (oddVectorPolynomial_smooth C i 0).continuous)
  exact h.congr fun n => by
    apply WithLp.ofLp_injective
    exact oddVectorPolynomial_eq H j n

/-- The tangential displacement moment divided by the physical κ and radius. -/
def oddQuadrupoleDisplacement (c : Constants) (H : Harmonics) (j : Fin 5)
    (U : ℝ → Rays) (r : ℝ) : ℝ :=
  (∫ n : Angle, ⟪oddCurl (H.atMode (oddQuadrupoleMode j)) n.val,
    (rayDisplacement U (n.val,r)).2⟫_ℝ ∂solid) / (c.kappa * r)

private theorem freeVariationTensor_mixed (c : Constants) {z : Amp} (hz : Annular z)
    (p : Four) (n X : Space3) (r : ℝ) :
    metricPair (freeVariationTensor c z p) (-1,n) (r • ((0,X) : Four)) =
      (c.kappa * r) * ∑ a : Axis, ∑ b : Axis, (n b * X a) *
        position (freeFlight p.1 (toEnergy c z)) (tt a b) p.2 := by
  simp only [metricPair, Fin.sum_univ_succ (n := 3), freeVariationTensor, Matrix.of_apply, Fin.cases_zero,
    Fin.cases_succ, at4, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Prod.smul_mk,
    PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [freeMetricEntry_symm c hz p b a]
  unfold freeMetricEntry
  ring

/-- The averaged mixed identity gives v' = -q/r for the actual matched rays. -/
theorem oddQuadrupoleDisplacement_hasDerivAt {c : Constants} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (oddQuadrupoleDisplacement c H j U)
      (-oddQuadrupoleMixedPosition c H j z (2 * I.center - r) r / r) r := by
  let X (n : Angle) := oddCurl (H.atMode (oddQuadrupoleMode j)) n.val
  let J := rayDisplacement U
  let F (p : Angle × ℝ) := ⟪X p.1, (J (p.1.val,p.2)).2⟫_ℝ
  let D (p : Angle × ℝ) := ⟪X p.1, (fderiv ℝ J (p.1.val,p.2) (0,1)).2⟫_ℝ
  let Q (n : Angle) := ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
    position (freeFlight (2 * I.center - r) (toEnergy c z)) (tt a b) (r • n.val)
  let K := {p : Angle × ℝ | 0 < p.2}
  have hX : Continuous X := (oddCurl_quadrupole_continuous H j).comp continuous_subtype_val
  have hn (n : Angle) : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
  have hMap : Continuous (fun p : Angle × ℝ => (p.1.val,p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF : ContinuousOn F K := by
    intro p hp
    have hJ := (rayDisplacement_contDiffAt hU (p.1.val,p.2) (hn p.1) hp).continuousAt
    exact ContinuousAt.continuousWithinAt (ContinuousAt.inner (𝕜 := ℝ)
      (hX.comp continuous_fst).continuousAt
      (ContinuousAt.comp' (f := fun p : Angle × ℝ => (p.1.val,p.2)) hJ hMap.continuousAt).snd)
  have hD : ContinuousOn D K := by
    intro p hp
    have hJ := (rayDisplacement_contDiffAt hU (p.1.val,p.2) (hn p.1) hp).continuousAt_fderiv
      one_ne_zero
    have he := (ContinuousAt.comp' (f := fun p : Angle × ℝ => (p.1.val,p.2)) hJ
      hMap.continuousAt).clm_apply
      (continuousAt_const (y := ((0,1) : Space3 × ℝ)))
    exact ContinuousAt.continuousWithinAt (ContinuousAt.inner (𝕜 := ℝ)
      (hX.comp continuous_fst).continuousAt he.snd)
  have hFd (n : Angle) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => F (n,u)) (D (n,t)) t := by
    have hd := HasDerivAt.inner ℝ (hasDerivAt_const t (X n))
      ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt.comp_hasDerivAt t
        (rayDisplacement_affine_hasDerivAt hU (n.val,t) (hn n) ht))
    change HasDerivAt (fun u => F (n,u)) (D (n,t) + ⟪(0 : Space3),(J (n.val,t)).2⟫_ℝ) t at hd
    simpa only [inner_zero_left,add_zero] using hd
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hAngle : IsCompact (univ : Set Angle) := isCompact_univ
  let b := r + 1
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have hiN : Ioo a b ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self hr) (by dsimp [b]; linarith)
  obtain ⟨B,hB⟩ := (hAngle.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    (hD.mono fun p hp => ha.trans_le hp.2.1)
  have hFu (t : ℝ) (ht : 0 < t) : Continuous (fun n => F (n,t)) :=
    continuousOn_univ.mp (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ht)
  have hDu (t : ℝ) (ht : 0 < t) : Continuous (fun n => D (n,t)) :=
    continuousOn_univ.mp (hD.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ht)
  have hFi : Integrable (fun n => F (n,r)) solid :=
    (hFu r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDi : Integrable (fun n => D (n,r)) solid :=
    (hDu r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ : Continuous Q := by
    have hP : Continuous (fun n : Angle => r • n.val) :=
      (continuous_const_smul r).comp continuous_subtype_val
    have hTerm (a b : Axis) : Continuous (fun n : Angle => velocityAngular H j a b n.val *
        freePositionTT c z (2 * I.center - r) a b (r • n.val)) :=
      ((velocityAngular_continuous H j a b).comp continuous_subtype_val).mul
        ((freePositionTT_smooth c hz (2 * I.center-r) a b).continuous.comp hP)
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => hTerm a b
  have hQi : Integrable Q solid := hQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAvg := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := solid)
    (F := fun t n => F (n,t)) (F' := fun t n => D (n,t)) (bound := fun _ => B) hiN
    (mem_of_superset hiN fun t ht => (hFu t (ha.trans ht.1)).aestronglyMeasurable)
    hFi (hDu r hr).aestronglyMeasurable
    (ae_of_all _ fun n t ht => hB (x := (n,t)) ⟨mem_univ _, Ioo_subset_Icc_self ht⟩)
    (integrable_const B) (ae_of_all _ fun n t ht => hFd n t (ha.trans ht.1))).2
  have hRewrite (n : Angle) :
      metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
        (r • ((0,X n) : Four)) + minkowski (deriv (fun t => J (n.val,t)) r) (r • ((0,X n) : Four)) -
        ⟪X n,(J (n.val,r)).2⟫_ℝ =
      (c.kappa*r) * Q n + r * D (n,r) - F (n,r) := by
    rw [freeVariationTensor_mixed c hz, (rayDisplacement_affine_hasDerivAt hU
      (n.val,r) (hn n) hr).deriv]
    simp only [minkowski, Prod.smul_mk, smul_zero, mul_zero, real_inner_smul_right, Q,
      D,F,X,velocityAngular]
    rw [real_inner_comm, zero_add]
  have hMixed := oddQuadrupole_mixed_solid_integral hz hU H j hr
  change (∫ n : Angle, metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
        (r • ((0,X n) : Four)) + minkowski (deriv (fun t => J (n.val,t)) r) (r • ((0,X n) : Four)) -
        ⟪X n,(J (n.val,r)).2⟫_ℝ ∂solid) = 0 at hMixed
  have hQκ : Integrable (fun n => (c.kappa*r) * Q n) solid := hQi.const_mul _
  have hDr : Integrable (fun n => r * D (n,r)) solid := hDi.const_mul _
  have hA : Integrable (fun n => (c.kappa*r) * Q n + r * D (n,r)) solid := hQκ.add hDr
  rw [integral_congr_ae (ae_of_all _ hRewrite), integral_sub hA hFi,
    integral_add hQκ hDr, integral_const_mul, integral_const_mul] at hMixed
  have hκ : c.kappa ≠ 0 := (kappa_pos c).ne'
  have hd := hAvg.div ((hasDerivAt_id' r).const_mul c.kappa) (mul_ne_zero hκ hr.ne')
  change HasDerivAt (oddQuadrupoleDisplacement c H j U) _ r at hd
  apply hd.congr_deriv
  change (((∫ n : Angle, D (n,r) ∂solid) * (c.kappa*r)) -
      (∫ n : Angle, F (n,r) ∂solid) * (c.kappa * 1)) / (c.kappa*r)^2 =
    -(∫ n : Angle, Q n ∂solid) / r
  field_simp [hκ,hr.ne']
  linear_combination hMixed

end QG.Scalar.Laboratory
