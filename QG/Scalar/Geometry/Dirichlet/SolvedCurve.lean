import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiation of solved trajectories in the energy coordinates and
conservation of the reduced energy. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The prescribed weighted amplitude limit gives the full time derivative
of the phase coordinates, including at either closed-interval endpoint. -/
theorem solves_coordinates_hasDerivAt {r T : ℝ} {grad : Amp → Amp} {y : Amp}
    {f : ℝ → Amp} (hf : solves r grad y f T)
    (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    HasDerivAt (fun s => coordinates m (f s)) (coordinates m (vectorField (grad (f t)))) t := by
  let g := vectorField (grad (f t))
  let q := fun h : ℝ => h⁻¹ • (f (t + h) - f t)
  have hlim : L2Limit (𝓝[≠] (0 : ℝ)) (fun h => xWeight m (q h)) (xWeight m g) :=
    (hf.2 t ht).2.2 m
  have hq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X m (q h) := hlim.2.1
  have hg : X m g := hlim.1
  have htX : X m (f t) := (hf.2 t ht).2.1 m
  have hnz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  have hnear : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X m (f (t + h)) := by
    filter_upwards [hq, hnz] with h hh hn
    have hn' : h ≠ 0 := hn
    have hscale := x_smul h hh
    change X m (h • (h⁻¹ • (f (t + h) - f t))) at hscale
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul] at hscale
    simpa only [sub_add_cancel] using x_add hscale htX
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim.2.2
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hq, hnear] with h hh hn
  rw [← coordinates_sub hn htX, ← coordinates_smul h⁻¹ (x_sub hn htX), dist_eq_norm]
  change ‖coordinates m (q h) - coordinates m g‖ ≤ normAmp (xWeight m (q h) - xWeight m g)
  rw [← coordinates_sub hh hg]
  have hw : xWeight m (q h - g) = xWeight m (q h) - xWeight m g := by
    funext k
    simp only [xWeight, weightedAmp, Pi.sub_apply, smul_sub]
  simpa only [xNorm, hw] using coordinates_norm_le_xNorm (x_sub hh hg)

/-- The Hamiltonian multiplier sends order-two data into physical L². -/
theorem vectorField_X0 {u : Amp} (hu : X 2 u) : X 0 (vectorField u) := by
  have hbound (k : Space3) : |‖k‖| ≤ 1 * bracket k ^ 1 := by
    rw [abs_of_nonneg (norm_nonneg _), one_mul, pow_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hw := (weighted_amplitude_of_X (lower_X (n := 1) (by decide) hu).1
    measurable_norm hbound).1
  have he : vectorField u = (-Complex.I) • weightedAmp u (fun k => ‖k‖) := by
    funext k a
    simp only [vectorField, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hz : xWeight 0 (vectorField u) = vectorField u := by
    funext k
    simp [xWeight, weightedAmp]
  show Amplitude (xWeight 0 (vectorField u))
  rw [hz, he]
  exact Boson.amplitude_smul _ hw

/-- The Hamiltonian multiplier is skew with respect to the real part of
the unweighted physical pairing. -/
theorem vectorField_pair_skew (u v : Amp) :
    (pairAmp u (vectorField v)).re = -(pairAmp v (vectorField u)).re := by
  have h : pairAmp u (vectorField v) = -conj (pairAmp v (vectorField u)) := by
    simp only [pairAmp, ← integral_conj, ← integral_neg]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change (∑ a, conj (u k a) * vectorField v k a) =
      -conj (∑ a, conj (v k a) * vectorField u k a)
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [vectorField, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring
  rw [h, Complex.neg_re, Complex.conj_re]

theorem x_of_ae {m : ℕ} {y z : Amp} (hy : X m y) (h : y =ᵐ[volume] z) : X m z := by
  have hw : xWeight m y =ᵐ[volume] xWeight m z :=
    h.mono fun k hk => by simp only [xWeight, weightedAmp, hk]
  refine ⟨fun a => (memLp_congr_ae (hw.fun_comp fun v : Fibre => v a)).mp (hy.1 a), ?_⟩
  filter_upwards [hw, hy.2] with k hk hscreen
  rwa [← hk]

/-- A solved trajectory for the represented canonical gradient conserves
the reduced energy for every time in its advertised interval. -/
theorem solves_energy_conserved {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {r T : ℝ} {y : Amp} {f : ℝ → Amp} (hr : r ≤ G.radius)
    (hf : solves r G.grad y f T) {t : ℝ} (ht : |t| ≤ T) : B.E (f t) = B.E y := by
  have ht' : t ∈ Set.Icc (-T) T := abs_le.mp ht
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  let E := fun s : ℝ => B.E (f s)
  have hzero (s : ℝ) (hs : s ∈ Set.Icc (-T) T) : HasDerivAt E 0 s := by
    have hb : inBall G.radius (f s) :=
      ⟨(hf.2 s hs).1.1, (hf.2 s hs).1.2.trans_le hr⟩
    have hv : X 2 (vectorField (G.grad (f s))) := ((hf.2 s hs).2.2 2).1
    have hdiff : HasFDerivAt B.e (fderiv ℝ B.e (coordinates 2 (f s))) (coordinates 2 (f s)) :=
      (G.energy_analytic hb).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (B.e ∘ fun z : ℝ => coordinates 2 (f z))
        (fderiv ℝ B.e (coordinates 2 (f s)) (coordinates 2 (vectorField (G.grad (f s))))) s :=
      hdiff.comp_hasDerivAt s (solves_coordinates_hasDerivAt hf 2 s hs)
    have he : fderiv ℝ B.e (coordinates 2 (f s)) (coordinates 2 (vectorField (G.grad (f s)))) = 0 := by
      rw [G.slope_eq hb hv]
      have hk := vectorField_pair_skew (G.grad (f s)) (G.grad (f s))
      linarith
    rw [he] at hd
    exact hd
  have hn :=
    (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f' := fun _ => 0) (fun s hs => (hzero s hs).hasDerivWithinAt)
      (fun _ _ => by simp) h0 ht'
  have he : E t = E 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _)))
  have hy0 : X 2 (f 0) := (hf.2 0 h0).1.1
  have hy : X 2 y := x_of_ae hy0 hf.1
  exact he.trans (congrArg B.e (SmallBranch.coordinates_congr hy0 hy hf.1))

end QG.Scalar.Geometry.Dirichlet
