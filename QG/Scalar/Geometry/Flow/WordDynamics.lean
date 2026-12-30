import QG.Scalar.Geometry.Flow.WordEnergy
import QG.Scalar.Geometry.Flow.CutFlowMultiplier

/-! Time differentiation of the ordered spatial multipliers along a solved
trajectory, including at the signed interval endpoints. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000

private def spatialWordSymbol {n : ℕ} (a : Fin n → Axis) (k : Space3) : ℂ :=
  ∏ j : Fin n, (-Complex.I * (k (a j) : ℂ))

private theorem spatialWord_apply {n : ℕ} (a : Fin n → Axis) (y : Amp) (k : Space3) (i : Component) :
    spatialWord a y k i = spatialWordSymbol a k * y k i := by
  induction n with
  | zero => simp [spatialWordSymbol]
  | succ n ih =>
    rw [spatialWord, spatialAxis, ih]
    simp only [spatialWordSymbol, Fin.prod_univ_succ, Fin.tail, mul_assoc]

theorem spatialWord_sub {n : ℕ} (a : Fin n → Axis) (u v : Amp) :
    spatialWord a (u - v) = spatialWord a u - spatialWord a v := by
  funext k i
  simp only [spatialWord_apply, Pi.sub_apply, mul_sub]

theorem spatialWord_smul {n : ℕ} (a : Fin n → Axis) (t : ℝ) (u : Amp) :
    spatialWord a (t • u) = t • spatialWord a u := by
  funext k i
  simp only [spatialWord_apply, Pi.smul_apply, Complex.real_smul]
  ring

theorem spatialWord_cutoff {n : ℕ} (a : Fin n → Axis) (N : ℕ) (u : Amp) :
    spatialWord a (energyCutoff N u) = energyCutoff N (spatialWord a u) := by
  classical
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;>
    simp [spatialWord_apply, energyCutoff, hk]

theorem spatialWord_vectorField {n : ℕ} (a : Fin n → Axis) (u : Amp) :
    spatialWord a (vectorField u) = vectorField (spatialWord a u) := by
  funext k i
  simp only [spatialWord_apply, vectorField]
  ring

theorem xNorm_cutoff_le (N : ℕ) {y : Amp} (hy : X 2 y) :
    xNorm 2 (energyCutoff N y) ≤ xNorm 2 y := by
  apply le_of_not_gt
  intro h
  exact (lt_irrefl _) (cutoff_inBall ⟨hy, h⟩ N).2

/-- Differentiating a solution after a spatial word uses precisely the
corresponding number of additional weighted orders in the given solution. -/
theorem solves_spatialWord_hasDerivAt {r T : ℝ} {z : Amp} {grad : Amp → Amp}
    {f : ℝ → Amp} (hf : solves r grad z f T) {t : ℝ} (ht : t ∈ Icc (-T) T)
    {n : ℕ} (a : Fin n → Axis) (m : ℕ) :
    HasDerivAt (fun s => coordinates m (spatialWord a (f s)))
      (coordinates m (spatialWord a (vectorField (grad (f t))))) t := by
  let d := vectorField (grad (f t))
  let q := fun h : ℝ => h⁻¹ • (f (t + h) - f t)
  have hlim : L2Limit (𝓝[≠] (0 : ℝ)) (fun h => xWeight (m+n) (q h)) (xWeight (m+n) d) :=
    (hf.2 t ht).2.2 (m+n)
  have hq : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X (m+n) (q h) := hlim.2.1
  have hd : X (m+n) d := hlim.1
  have hft : X (m+n) (f t) := (hf.2 t ht).2.1 (m+n)
  have hnear : ∀ᶠ h in 𝓝[≠] (0 : ℝ), X (m+n) (f (t+h)) := by
    filter_upwards [hq, (self_mem_nhdsWithin :
      ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ)] with h hh hn
    have hn' : h ≠ 0 := hn
    have hscale := x_smul h hh
    change X (m+n) (h • (h⁻¹ • (f (t+h) - f t))) at hscale
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul] at hscale
    simpa only [sub_add_cancel] using x_add hscale hft
  have hW {u : Amp} (hu : X (m+n) u) : X m (spatialWord a u) := (spatialWord_bound m a hu).1
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim.2.2
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hq, hnear] with h hh hn
  rw [← coordinates_sub (hW hn) (hW hft), ← coordinates_smul h⁻¹ (x_sub (hW hn) (hW hft)), dist_eq_norm]
  rw [← spatialWord_sub, ← spatialWord_smul]
  change ‖coordinates m (spatialWord a (q h)) - coordinates m (spatialWord a d)‖ ≤
    normAmp (xWeight (m+n) (q h) - xWeight (m+n) d)
  rw [← coordinates_sub (hW hh) (hW hd), ← spatialWord_sub]
  have hsub : xWeight (m+n) (q h - d) = xWeight (m+n) (q h) - xWeight (m+n) d := by
    funext k
    simp only [xWeight, weightedAmp, Pi.sub_apply, smul_sub]
  refine (coordinates_norm_le_xNorm (hW (x_sub hh hd))).trans ?_
  simpa only [xNorm, hsub] using (spatialWord_bound m a (x_sub hh hd)).2

/-- The order-two velocity of each spatial word in the projected equation is
the projected Hamiltonian multiplier applied to the corresponding gradient word. -/
theorem cutSolves_spatialWord_hasDerivAt {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {r T : ℝ} {z : Amp} {N : ℕ} {f : ℝ → Amp}
    (hf : solves r (fun y => energyCutoff N (G.grad y)) z f T) {t : ℝ}
    (ht : t ∈ Icc (-T) T) {n : ℕ} (a : Fin n → Axis) :
    HasDerivAt (fun s => coordinates 2 (spatialWord a (f s)))
      (coordinates 2 (vectorField (energyCutoff N (spatialWord a (G.grad (f t)))))) t := by
  have h := solves_spatialWord_hasDerivAt hf ht a 2
  simpa only [spatialWord_vectorField, spatialWord_cutoff] using h

end QG.Scalar.Geometry.Dirichlet
