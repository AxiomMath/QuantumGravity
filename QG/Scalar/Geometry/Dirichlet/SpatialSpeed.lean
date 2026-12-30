import QG.Scalar.Geometry.Dirichlet.FluxLaw
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Spatial differentiation of the physical gradient and control of the
Hamiltonian speed in the order-two norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- The spatial multiplier costs at most one order in the energy norms. -/
theorem spatialAxis_bound (m : ℕ) (j : Axis) {y : Amp} (hy : X (m + 1) y) :
    X m (spatialAxis j y) ∧ xNorm m (spatialAxis j y) ≤ xNorm (m + 1) y := by
  let w := fun k : Space3 => k j * bracket k ^ m
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hb (k : Space3) : |w k| ≤ 1 * bracket k ^ (m + 1) := by
    have hn : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
    have hk : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
    have hb₀ : 0 ≤ bracket k ^ m := pow_nonneg (Real.sqrt_nonneg _ : 0 ≤ bracket k) _
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg hb₀, one_mul, pow_succ, mul_comm (bracket k ^ m)]
    exact mul_le_mul_of_nonneg_right (hn.trans hk) hb₀
  obtain ⟨hamp, hnorm⟩ := weighted_amplitude_of_X hy hw hb
  have he : xWeight m (spatialAxis j y) = (-Complex.I) • weightedAmp y w := by
    funext k a
    simp only [w, spatialAxis, xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have ha : Amplitude (xWeight m (spatialAxis j y)) := he ▸ amplitude_smul _ hamp
  refine ⟨ha, ?_⟩
  rw [xNorm, ← ampLp_norm ha, he, ampLp_smul _ hamp, norm_smul, norm_neg, Complex.norm_I,
    one_mul, ampLp_norm hamp]
  exact hnorm.trans_eq (one_mul _)

private theorem sum_fluxWeight_axis (k : Space3) :
    (∑ j : Axis, fluxWeight j k * k j) = ‖k‖ := by
  by_cases hk : ‖k‖ = 0
  · have hzero : k = 0 := norm_eq_zero.mp hk
    simp [hzero, fluxWeight]
  · have hsq : ‖k‖ ^ 2 = ∑ j : Axis, (k j) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ) k
    calc
      _ = (∑ j : Axis, (k j) ^ 2) / ‖k‖ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by simp only [fluxWeight]; ring)
      _ = ‖k‖ := by rw [← hsq, pow_two, mul_div_cancel_right₀ _ hk]

/-- The Hamiltonian multiplier is recovered from the three spatial derivatives
using bounded multipliers, including at zero frequency. -/
theorem vectorField_eq_spatial (y : Amp) :
    vectorField y = ∑ j : Axis, fluxAmp j (spatialAxis j y) := by
  funext k a
  calc
    _ = -Complex.I * (↑(∑ j : Axis, fluxWeight j k * k j) : ℂ) * y k a := by
      rw [sum_fluxWeight_axis]
      rfl
    _ = _ := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_apply, fluxAmp, weightedAmp, spatialAxis, Pi.smul_apply, Complex.real_smul]
      exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Control of the Hamiltonian multiplier from the three directional
derivatives in the same weighted norm. -/
theorem vectorField_bound_of_spatial (m : ℕ) {y : Amp} (hy : ∀ j, X m (spatialAxis j y)) :
    X m (vectorField y) ∧ xNorm m (vectorField y) ≤ ∑ j : Axis, xNorm m (spatialAxis j y) := by
  classical
  rw [vectorField_eq_spatial]
  suffices h : ∀ s : Finset Axis,
      X m (∑ j ∈ s, fluxAmp j (spatialAxis j y)) ∧
        xNorm m (∑ j ∈ s, fluxAmp j (spatialAxis j y)) ≤ ∑ j ∈ s, xNorm m (spatialAxis j y) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [x_zero]
  | @insert j s hj ih =>
    have ha := fluxAmp_bound j (hy j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨x_add ha.1 ih.1, (xNorm_add_le ha.1 ih.1).trans (add_le_add ha.2 ih.2)⟩

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Differentiating translation covariance in the weighted phase gives the
physical Hessian applied to the spatial derivative of the input. -/
theorem grad_spatialAxis {y : Amp} (hy : inBall G.radius y) (hyS : SmoothEnergy y) (j : Axis) :
    X 2 (spatialAxis j (G.grad y)) ∧
      coordinates 2 (spatialAxis j (G.grad y)) = coordinates 2 (G.linearization y (spatialAxis j y)) := by
  let orbit := fun t : ℝ => DS.translate (t • axis j) y
  let P := physicalRiesz ∘ G.load
  have hzero : orbit 0 = y := by
    funext k
    simp [orbit, DS.translate, cis]
  have hP : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hder := hP.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (spatialAxis_smooth 2 j hyS).2 (congrArg (coordinates 2) hzero).symm
  rw [← G.coordinates_linearization hy (spatialAxis j y)] at hder
  have he (t : ℝ) : P (coordinates 2 (orbit t)) =
      coordinates 2 (DS.translate (t • axis j) (G.grad y)) := by
    rw [show P (coordinates 2 (orbit t)) = coordinates 2 (G.grad (orbit t)) from
      (coordinates_loadAmplitude _).symm]
    apply SmallBranch.coordinates_congr (G.grad_X _) (X_translate (G.grad_X _) _)
    simpa only [orbit, neg_neg] using G.grad_translate hy (-(t • axis j))
  obtain ⟨hx, hd⟩ := spatialAxis_of_hasDerivAt 2 j (G.grad_X y)
    (hder.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  exact ⟨hx, hd.symm⟩

/-- The gradient's spatial derivative as an equality of physical Fourier
amplitudes up to Lebesgue null sets. -/
theorem grad_spatialAxis_ae {y : Amp} (hy : inBall G.radius y) (hyS : SmoothEnergy y) (j : Axis) :
    spatialAxis j (G.grad y) =ᵐ[volume] G.linearization y (spatialAxis j y) :=
  SmallBranch.ae_eq_of_coordinates_eq (G.grad_spatialAxis hy hyS j).1 (G.linearization_X _ _)
    (G.grad_spatialAxis hy hyS j).2

/-- The physical Hamiltonian speed on a uniform small ball costs at most
one weighted order beyond order two. -/
theorem hamiltonian_speed : ∃ r > 0, r ≤ G.radius ∧ ∃ C > 0, ∀ y, inBall r y → SmoothEnergy y →
    X 2 (vectorField (G.grad y)) ∧ xNorm 2 (vectorField (G.grad y)) ≤ C * xNorm 3 y := by
  let D := fderiv ℝ (physicalRiesz ∘ G.load)
  have hP : AnalyticAt ℝ (physicalRiesz ∘ G.load) (0 : Phase) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (Metric.mem_ball_self G.positive))
  have hcont : ContinuousAt D (0 : Phase) := hP.fderiv.continuousAt
  have hnear : ∀ᶠ p in 𝓝 (0 : Phase), ‖D p‖ < ‖D 0‖ + 1 :=
    hcont.norm.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp hnear
  let C := Real.sqrt (Fintype.card Component) * (‖D 0‖ + 1)
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  refine ⟨min G.radius r, lt_min G.positive hr, min_le_left _ _, 3 * C + 1, by linarith, ?_⟩
  intro y hy hyS
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hpoint : coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le (min_le_right _ _))
  have hlt : ‖D (coordinates 2 y)‖ < ‖D 0‖ + 1 := hrD hpoint
  have hd := hlt.le
  have hsp (j : Axis) := G.grad_spatialAxis hyG hyS j
  have hbound (j : Axis) : xNorm 2 (spatialAxis j (G.grad y)) ≤ C * xNorm 3 y := by
    have hz := spatialAxis_bound 2 j (hyS 3)
    have hzcoord : ‖coordinates 2 (spatialAxis j y)‖ ≤ xNorm 3 y :=
      (coordinates_norm_le_xNorm hz.1).trans hz.2
    calc
      _ ≤ Real.sqrt (Fintype.card Component) * ‖coordinates 2 (spatialAxis j (G.grad y))‖ :=
        xNorm_le_coordinates (hsp j).1
      _ = Real.sqrt (Fintype.card Component) * ‖D (coordinates 2 y) (coordinates 2 (spatialAxis j y))‖ := by
        rw [(hsp j).2, G.coordinates_linearization hyG]
      _ ≤ C * xNorm 3 y := by
        dsimp only [C]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (((D (coordinates 2 y)).le_opNorm _).trans ?_) (Real.sqrt_nonneg _)
        exact mul_le_mul hd hzcoord (norm_nonneg _) (by positivity)
  obtain ⟨hx, hb⟩ := vectorField_bound_of_spatial 2 (fun j => (hsp j).1)
  refine ⟨hx, hb.trans ?_⟩
  calc
    _ ≤ ∑ _ : Axis, C * xNorm 3 y := Finset.sum_le_sum (fun j _ => hbound j)
    _ = 3 * C * xNorm 3 y := by simp [Axis, mul_assoc]
    _ ≤ (3 * C + 1) * xNorm 3 y :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (xNorm_nonneg _ _)

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
