import QG.Scalar.Geometry.Dirichlet.PhaseGradient
import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Geometry.Normalization.SymmetricEstimate

/-! The vacuum slope and the physical L² estimate for its variation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem x_neg {m : ℕ} {v : Amp} (hv : X m v) : X m (-v) := by
  simpa only [neg_one_smul] using x_smul (-1 : ℝ) hv

theorem x_sub {m : ℕ} {u v : Amp} (hu : X m u) (hv : X m v) : X m (u - v) := by
  rw [sub_eq_add_neg]
  exact x_add hu (x_neg hv)

theorem coordinates_sub {m : ℕ} {u v : Amp} (hu : X m u) (hv : X m v) :
    coordinates m (u - v) = coordinates m u - coordinates m v := by
  rw [sub_eq_add_neg, coordinates_add hu (x_neg hv), sub_eq_add_neg]
  congr 1
  simpa only [neg_one_smul] using coordinates_smul (-1 : ℝ) hv

theorem amplitude_norm_of_X {v : Amp} (hv : X 2 v) :
    Amplitude v ∧ normAmp v ≤ xNorm 2 v := by
  have h := lower_X (n := 0) (by decide) hv
  have hz : xWeight 0 v = v := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, xNorm, hz] using h

/-- Convergence of the weighted phase coordinates implies physical amplitude convergence. -/
theorem L2Limit_of_coordinates {ι : Type} {l : Filter ι} {f : ι → Amp} {v : Amp}
    (hv : X 2 v) (hf : ∀ᶠ t in l, X 2 (f t))
    (h : Tendsto (fun t => coordinates 2 (f t)) l (𝓝 (coordinates 2 v))) : L2Limit l f v := by
  let C := Real.sqrt (Fintype.card Component)
  have hupper : Tendsto (fun t => C * ‖coordinates 2 (f t) - coordinates 2 v‖) l (𝓝 0) := by
    simpa only [dist_eq_norm, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp h).const_mul C
  refine ⟨(amplitude_norm_of_X hv).1, hf.mono (fun _ ht => (amplitude_norm_of_X ht).1), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
  filter_upwards [hf] with t ht
  have hsub := x_sub ht hv
  exact (amplitude_norm_of_X hsub).2.trans (by simpa only [coordinates_sub ht hv] using xNorm_le_coordinates hsub)

theorem pair_sub_left {f g u : Amp} (hf : Amplitude f) (hg : Amplitude g) (hu : Amplitude u) :
    pairAmp (f - g) u = pairAmp f u - pairAmp g u := by
  rw [← ampLp_inner (amplitude_sub hf hg) hu, ampLp_sub hf hg, inner_sub_left,
    ampLp_inner hf hu, ampLp_inner hg hu]

theorem pair_re_swap (v w : Amp) : (pairAmp v w).re = (pairAmp w v).re := by
  rw [← pair_conj w v, Complex.conj_re]

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- The vacuum linearization is the identity on every physical amplitude of order two. -/
theorem linearization_zero (v : Amp) (hv : X 2 v) : G.linearization 0 v =ᵐ[volume] v := by
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have hlabel (z : Label) : G.linearization 0 (energyData c z) =ᵐ[volume] energyData c z := by
    let u := energyData c z
    have hu : X 2 u := Canonical.CarrierLabels.smoothLabels c z 2
    have hgu := G.linearization_X 0 u
    have hd := energyData_separates c (x_sub hgu hu) (fun w => by
      have hw : X 2 (energyData c w) := Canonical.CarrierLabels.smoothLabels c w 2
      have h := G.hessian_eq h0 hu hw
      rw [coordinates_zero, labelHessian_pair B z w] at h
      rw [pair_sub_left (amplitude_norm_of_X hgu).1 (amplitude_norm_of_X hu).1
        (amplitude_norm_of_X hw).1, Complex.sub_re]
      linarith only [h])
    exact hd.mono fun k hk => sub_eq_zero.mp hk
  have hgv := G.linearization_X 0 v
  have hd := energyData_separates c (x_sub hgv hv) (fun z => by
    have hz : X 2 (energyData c z) := Canonical.CarrierLabels.smoothLabels c z 2
    rw [pair_sub_left (amplitude_norm_of_X hgv).1 (amplitude_norm_of_X hv).1
      (amplitude_norm_of_X hz).1, Complex.sub_re, G.symmetric h0 hv hz,
      realFrame_pair_congr (hlabel z) EventuallyEq.rfl, pair_re_swap (energyData c z) v, sub_self])
  exact hd.mono fun k hk => sub_eq_zero.mp hk

/-- The weighted coordinates of the physical linearization are the derivative of the represented load. -/
theorem coordinates_linearization {y : Amp} (hy : inBall G.radius y) (v : Amp) :
    coordinates 2 (G.linearization y v) =
      fderiv ℝ (physicalRiesz ∘ G.load) (coordinates 2 y) (coordinates 2 v) := by
  rw [linearization, coordinates_loadAmplitude,
    fderiv_comp _ physicalRiesz.differentiableAt (G.analytic _ (G.coordinates_mem hy)).differentiableAt,
    physicalRiesz.fderiv, ContinuousLinearMap.comp_apply]

/-- The physical difference quotients tend to the represented linearization in L². -/
theorem linearization_limit {y v : Amp} (hy : inBall G.radius y) (hv : X 2 v) :
    L2Limit (𝓝[≠] (0 : ℝ)) (fun h => h⁻¹ • (G.grad (y + h • v) - G.grad y))
      (G.linearization y v) := by
  let P := physicalRiesz ∘ G.load
  let p := coordinates 2 y
  let q := coordinates 2 v
  have hP : AnalyticAt ℝ P p := (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hline : HasDerivAt (fun h : ℝ => p + h • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have hder : HasDerivAt (fun h : ℝ => P (p + h • q)) (fderiv ℝ P p q) 0 :=
    hP.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hsub (h : ℝ) := x_sub (G.grad_X (y + h • v)) (G.grad_X y)
  apply L2Limit_of_coordinates (G.linearization_X y v) (Eventually.of_forall fun h => x_smul h⁻¹ (hsub h))
  rw [G.coordinates_linearization hy v]
  have he (h : ℝ) :
      coordinates 2 (h⁻¹ • (G.grad (y + h • v) - G.grad y)) = h⁻¹ • (P (p + h • q) - P p) := by
    rw [coordinates_smul h⁻¹ (hsub h), coordinates_sub (G.grad_X _) (G.grad_X _)]
    simp only [grad, coordinates_loadAmplitude, coordinates_add hy.1 (x_smul h hv),
      coordinates_smul h hv, P, p, q, Function.comp_apply]
  simpa only [he, zero_smul, zero_add, add_zero, P, p, q] using hder.tendsto_slope_zero

/-- The difference from the vacuum linearization is small on the entire physical L² input norm. -/
theorem weak_bound : ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0, ∀ y, inBall r y → ∀ v, X 2 v →
    normAmp (G.linearization y v - v) ≤ K * xNorm 2 y * normAmp v := by
  let D := fderiv ℝ (physicalRiesz ∘ G.load)
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have hP : AnalyticAt ℝ (physicalRiesz ∘ G.load) 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic 0 (by simpa using G.positive))
  have hd : DifferentiableAt ℝ D 0 := hP.fderiv.differentiableAt
  obtain ⟨K, hK, hbound⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  refine ⟨min G.radius r, lt_min G.positive hr, min_le_left .., K, hK, ?_⟩
  intro y hy v hv
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le (min_le_left ..)⟩
  have hyn := coordinates_norm_le_xNorm hy.1
  have hyclos : ‖coordinates 2 y‖ < r := hyn.trans_lt (hy.2.trans_le (min_le_right ..))
  have hop : ‖D (coordinates 2 y) - D 0‖ ≤ K * xNorm 2 y := by
    have h := hnear (show dist (coordinates 2 y) 0 < r by simpa only [dist_zero_right] using hyclos)
    simp only [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hyn hK.le)
  refine symmetric_X2_bound (fun w => G.linearization y w - w)
    (mul_nonneg hK.le (xNorm_nonneg _ _)) ?_ ?_ v hv
  · intro w hw
    have ht := x_sub (G.linearization_X y w) hw
    have hD₀ : D 0 (coordinates 2 w) = coordinates 2 w := by
      have h := G.coordinates_linearization h0 w
      rw [coordinates_zero] at h
      exact h.symm.trans (QG.Canonical.SmallBranch.coordinates_congr (G.linearization_X 0 w) hw
        (G.linearization_zero w hw))
    have he : coordinates 2 (G.linearization y w - w) = (D (coordinates 2 y) - D 0) (coordinates 2 w) := by
      rw [coordinates_sub (G.linearization_X y w) hw, G.coordinates_linearization hyG w]
      change D (coordinates 2 y) (coordinates 2 w) - coordinates 2 w =
        D (coordinates 2 y) (coordinates 2 w) - D 0 (coordinates 2 w)
      rw [hD₀]
    refine ⟨ht, ?_⟩
    rw [he]
    exact ((D (coordinates 2 y) - D 0).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  · intro f g hf hg
    rw [pair_sub_left (amplitude_norm_of_X (G.linearization_X y f)).1 (amplitude_norm_of_X hf).1
      (amplitude_norm_of_X hg).1,
      pair_sub_left (amplitude_norm_of_X (G.linearization_X y g)).1 (amplitude_norm_of_X hg).1
        (amplitude_norm_of_X hf).1, Complex.sub_re, Complex.sub_re, G.symmetric hyG hf hg, pair_re_swap f g]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
