import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The generator of the actual spatial translation orbit in the weighted
energy coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- The Fourier multiplier for translations in the (j)-th direction. -/
def spatialAxis (j : Axis) (y : Amp) : Amp :=
  fun k a => -Complex.I * (k j : ℂ) * y k a

private theorem coordinate_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  simp only [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp

private theorem translate_at_zero (y : Amp) : DS.translate (0 : Space3) y = y := by
  funext k
  simp [DS.translate, cis]

private theorem scalar_axis_hasDerivAt (m : ℕ) (j : Axis) (y : Amp) (k : Space3)
    (i : Component) :
    HasDerivAt (fun t : ℝ => xWeight m (DS.translate (t • axis j) y) k i)
      (xWeight m (spatialAxis j y) k i) 0 := by
  let C : ℂ := -Complex.I * (k j : ℂ)
  have hk : ⟪k, axis j⟫_ℝ = k j := by simp [axis, EuclideanSpace.inner_single_right]
  have hfun (t : ℝ) :
      xWeight m (DS.translate (t • axis j) y) k i =
        Complex.exp (C * (t : ℂ)) * xWeight m y k i := by
    simp only [xWeight, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      inner_smul_right, hk, cis, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [show Complex.I * -(↑t * ↑(k j)) = C * ↑t by dsimp [C]; ring]
    ring
  have hs : xWeight m (spatialAxis j y) k i = C * xWeight m y k i := by
    simp only [C, xWeight, weightedAmp, spatialAxis, Pi.smul_apply, Complex.real_smul]
    ring
  have h : HasDerivAt (fun t : ℂ => Complex.exp (C * t) * xWeight m y k i)
      (C * xWeight m y k i) (0 : ℂ) := by
    simpa only [mul_one, mul_zero, Complex.exp_zero, one_mul] using
      (((hasDerivAt_id' (0 : ℂ)).const_mul C).cexp.mul_const (xWeight m y k i))
  rw [funext hfun, hs]
  exact h.comp_ofReal (z := 0)

/-- Whenever the translation orbit has a derivative, its multiplier is in
the same energy space and gives exactly those weighted coordinates. -/
theorem spatialAxis_of_hasDerivAt (m : ℕ) (j : Axis) {y : Amp} (hy : X m y)
    {p : Phase} (h : HasDerivAt (fun t : ℝ => coordinates m (DS.translate (t • axis j) y)) p 0) :
    X m (spatialAxis j y) ∧ p = coordinates m (spatialAxis j y) := by
  let orbit := fun t : ℝ => DS.translate (t • axis j) y
  let q := fun t : ℝ => t⁻¹ • (orbit t - y)
  have ho (t : ℝ) : X m (orbit t) := X_translate hy _
  have hq (t : ℝ) : X m (q t) := x_smul _ (x_sub (ho t) hy)
  have hzero : orbit 0 = y := by simp only [orbit, zero_smul, translate_at_zero]
  have hcoord : Tendsto (fun t => coordinates m (q t)) (𝓝[≠] (0 : ℝ)) (𝓝 p) := by
    have ht : Tendsto (fun t : ℝ => t⁻¹ • (coordinates m (orbit t) - coordinates m (orbit 0)))
        (𝓝[≠] (0 : ℝ)) (𝓝 p) := by
      simpa only [zero_add, orbit] using h.tendsto_slope_zero
    rw [hzero] at ht
    refine ht.congr fun t => ?_
    simp only [q, coordinates_smul _ (x_sub (ho t) hy), coordinates_sub (ho t) hy]
  have hlim (i : Component) : ⇑(p i) =ᵐ[volume] fun k => xWeight m (spatialAxis j y) k i := by
    have ht : Tendsto (fun t => coordinates m (q t) i) (𝓝[≠] (0 : ℝ)) (𝓝 (p i)) :=
      ((continuous_apply i).tendsto p).comp hcoord
    obtain ⟨n, hn, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
    have hrep := ae_all_iff.mpr (fun l => coordinate_ae (hq (n l)) i)
    filter_upwards [hseq, hrep] with k hk hr
    have hpw : Tendsto (fun t : ℝ => t⁻¹ • (xWeight m (orbit t) k i - xWeight m (orbit 0) k i))
        (𝓝[≠] (0 : ℝ)) (𝓝 (xWeight m (spatialAxis j y) k i)) := by
      simpa only [zero_add, orbit] using (scalar_axis_hasDerivAt m j y k i).tendsto_slope_zero
    rw [hzero] at hpw
    have hpoint : Tendsto (fun l => xWeight m (q (n l)) k i) atTop
        (𝓝 (xWeight m (spatialAxis j y) k i)) := by
      refine (hpw.comp hn).congr fun l => ?_
      simp only [Function.comp_apply, q, xWeight, weightedAmp, Pi.smul_apply, Pi.sub_apply, ← smul_sub]
      exact smul_comm _ _ _
    exact tendsto_nhds_unique (hk.congr hr) hpoint
  have hs : X m (spatialAxis j y) := by
    refine ⟨fun i => (memLp_congr_ae (hlim i)).mp (Lp.memLp (p i)), ?_⟩
    filter_upwards [hy.2] with k hk
    have he : xWeight m (spatialAxis j y) k =
        (-Complex.I * (k j : ℂ)) • xWeight m y k := by
      funext i
      simp only [xWeight, weightedAmp, spatialAxis, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [he]
    exact QG.Boson.screen_smul _ hk
  refine ⟨hs, ?_⟩
  funext i
  exact Lp.ext ((hlim i).trans (coordinate_ae hs i).symm)

/-- A smooth energy amplitude has its spatial translation derivative in
every weighted energy space. -/
theorem spatialAxis_smooth (m : ℕ) (j : Axis) {y : Amp} (hy : SmoothEnergy y) :
    X m (spatialAxis j y) ∧
      HasDerivAt (fun t : ℝ => coordinates m (DS.translate (t • axis j) y))
        (coordinates m (spatialAxis j y)) 0 := by
  have hline : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fun t : ℝ => -(t • axis j)) :=
    (contDiff_id.smul contDiff_const).neg
  have h := (contDiff_coordinates_translate_neg hy m 1).comp hline
  have he : ((fun x : Space3 => coordinates m (DS.translate (-x) y)) ∘
      (fun t : ℝ => -(t • axis j))) = fun t : ℝ => coordinates m (DS.translate (t • axis j) y) := by
    funext t
    simp only [Function.comp_apply, neg_neg]
  rw [he] at h
  have hd := (h.differentiable (by simp) 0).hasDerivAt
  obtain ⟨hs, hp⟩ := spatialAxis_of_hasDerivAt m j (hy m) hd
  exact ⟨hs, hp ▸ hd⟩

end QG.Scalar.Geometry.Dirichlet
