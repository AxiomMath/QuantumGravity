import QG.Scalar.Geometry.Dirichlet.SpatialWord

/-! Recovery of weighted energy regularity from ordered spatial multipliers. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem bounded_mul_amplitude {v : Amp} (hv : Amplitude v) {w : Space3 → ℝ}
    (hw : Measurable w) (hb : ∀ k, |w k| ≤ 1) :
    Amplitude (weightedAmp v w) ∧ normAmp (weightedAmp v w) ≤ normAmp v := by
  have he : xWeight 0 v = v := by
    funext k
    simp [xWeight, weightedAmp]
  have hv₀ : X 0 v := by simpa only [X, he] using hv
  have hb₀ (k : Space3) : |w k| ≤ 1 * bracket k ^ 0 := by simpa only [pow_zero, mul_one] using hb k
  simpa only [xNorm, he, one_mul] using weighted_amplitude_of_X hv₀ hw hb₀

/-- The order-one weight is controlled by the amplitude and its radial
Hamiltonian derivative at the preceding order. -/
theorem higher_X_of_vectorField (m : ℕ) {y : Amp} (hy : X m y) (hd : X m (vectorField y)) :
    X (m + 1) y ∧ xNorm (m + 1) y ≤ xNorm m y + xNorm m (vectorField y) := by
  let p := fun k : Space3 => (bracket k)⁻¹
  let q := fun k : Space3 => ‖k‖ / bracket k
  have hp : Measurable p := by dsimp [p, bracket]; fun_prop
  have hq : Measurable q := by dsimp [q, bracket]; fun_prop
  have hbr (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hpos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (hbr k)
  have hpn (k : Space3) : |p k| ≤ 1 := by
    rw [show p k = (bracket k)⁻¹ from rfl, abs_inv, abs_of_pos (hpos k), inv_le_one₀ (hpos k)]
    exact hbr k
  have hqn (k : Space3) : |q k| ≤ 1 := by
    rw [show q k = ‖k‖ / bracket k from rfl, abs_div, abs_of_nonneg (norm_nonneg _),
      abs_of_pos (hpos k), div_le_one (hpos k)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hpq (k : Space3) : p k + q k * ‖k‖ = bracket k := by
    have hs : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
    change (bracket k)⁻¹ + (‖k‖ / bracket k) * ‖k‖ = bracket k
    field_simp [(hpos k).ne']
    nlinarith only [hs]
  let u := weightedAmp (xWeight m y) p
  let v := weightedAmp (xWeight m (vectorField y)) q
  have hu : Amplitude u ∧ normAmp u ≤ xNorm m y := bounded_mul_amplitude hy hp hpn
  have hv : Amplitude v ∧ normAmp v ≤ xNorm m (vectorField y) := bounded_mul_amplitude hd hq hqn
  have he : xWeight (m + 1) y = u + Complex.I • v := by
    funext k i
    have hc : (p k : ℂ) + (q k : ℂ) * (‖k‖ : ℂ) = (bracket k : ℂ) := by exact_mod_cast hpq k
    simp only [u, v, xWeight, weightedAmp, vectorField, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, pow_succ, Complex.ofReal_mul]
    rw [← hc]
    linear_combination ((q k : ℂ) * (bracket k ^ m : ℝ) * (‖k‖ : ℝ) * y k i) *
      (Complex.I_mul_I : Complex.I * Complex.I = -1)
  have hvI : Amplitude (Complex.I • v) := amplitude_smul _ hv.1
  have hx : X (m + 1) y := by rw [X, he]; exact amplitude_add hu.1 hvI
  refine ⟨hx, ?_⟩
  rw [xNorm, ← ampLp_norm hx, he, ampLp_add hu.1 hvI, ampLp_smul _ hv.1]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, Complex.norm_I, one_mul, ampLp_norm hu.1, ampLp_norm hv.1]
    exact add_le_add hu.2 hv.2)

/-- One can recover the next order from the three directional derivatives. -/
theorem higher_X_of_spatial (m : ℕ) {y : Amp} (hy : X m y)
    (hd : ∀ j : Axis, X m (spatialAxis j y)) :
    X (m + 1) y ∧ xNorm (m + 1) y ≤ xNorm m y + ∑ j : Axis, xNorm m (spatialAxis j y) := by
  obtain ⟨hx, hb⟩ := vectorField_bound_of_spatial m hd
  obtain ⟨hx', hb'⟩ := higher_X_of_vectorField m hy hx
  exact ⟨hx', hb'.trans (add_le_add le_rfl hb)⟩

/-- Order-two control of every ordered spatial derivative implies all
weighted energy orders of the representative itself. -/
theorem smoothEnergy_of_spatialWord {y : Amp}
    (h : ∀ n (a : Fin n → Axis), X 2 (spatialWord a y)) : SmoothEnergy y := by
  have hs (p : ℕ) : ∀ n (a : Fin n → Axis), X (2 + p) (spatialWord a y) := by
    induction p with
    | zero => exact h
    | succ p ih =>
      intro n a
      apply (higher_X_of_spatial (2 + p) (ih n a) ?_).1
      intro j
      simpa only [spatialWord_cons] using ih (n + 1) (Fin.cons j a)
  intro m
  exact (lower_X (Nat.le_add_left m 2) (hs m 0 Fin.elim0)).1

/-- The order-two physical gradient preserves the smooth energy class by
translation covariance and analyticity. -/
theorem PhaseGradient.grad_smoothEnergy {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {y : Amp} (hy : inBall G.radius y) (hs : SmoothEnergy y) :
    SmoothEnergy (G.grad y) :=
  smoothEnergy_of_spatialWord (fun _ a => (G.grad_spatialWord hy hs a).1)

end QG.Scalar.Geometry.Dirichlet
