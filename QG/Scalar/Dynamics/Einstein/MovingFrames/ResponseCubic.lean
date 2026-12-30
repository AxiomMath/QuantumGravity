import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion

/-! A cubic error on the full strength window of size 1/L.
The polynomial loss is fixed before taking graph orders. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_smul)

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {u v : ℕ → H.E}

/-- A single rough loss on the normalized energy graphs at every order. -/
def ScalePolynomial (E : Spectrum H) (s : ResponseScale) (u : ℕ → H.E) : Prop :=
  ∃ k : ℕ, ScaleColumn E s (fun n => (s.L n)^k) u

theorem ScaleColumn.polynomial {p : ℕ → ℝ} (h : ScaleColumn E s p u)
    {k : ℕ} (hp : ∀ᶠ n in atTop, p n ≤ (s.L n)^k) : ScalePolynomial E s u :=
  ⟨k,h.mono hp⟩

theorem ScalePolynomial.add (h : ScalePolynomial E s u) (g : ScalePolynomial E s v) :
    ScalePolynomial E s (fun n => u n + v n) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  have hL := s.large.eventually_ge_atTop 1
  refine ⟨max i j,(hi.mono ?_).add (hj.mono ?_)⟩
  · exact hL.mono fun _ hl => pow_le_pow_right₀ hl (le_max_left i j)
  · exact hL.mono fun _ hl => pow_le_pow_right₀ hl (le_max_right i j)

theorem ScalePolynomial.smul (h : ScalePolynomial E s u) {a : ℕ → ℂ} {k : ℕ}
    (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ (s.L n)^k) :
    ScalePolynomial E s (fun n => a n • u n) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨k+i,(s.large.eventually_ge_atTop 0).mono fun _ hn => pow_nonneg hn _,
    fun m ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := hi.2 m ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,ha,s.range] with n hn hA hr j hj
  have hR := zero_le_one.trans hr.1
  have hL := hR.trans hr.2
  apply bound_enlarge (bound_smul (a n) (hn j hj))
  exact (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (by rw [pow_add]; ring)

theorem ScalePolynomial.norm (h : ScalePolynomial E s u) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ‖u n‖ ≤ (s.L n)^k := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1,by simpa only [pow_succ',Real.rpow_one] using hi.norm one_pos⟩

/-- The coefficients are the first derivative and the second derivative,
with the factor one half attached to the time monomial. -/
def ResponseCubic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : ResponseScale) (F : ℕ → ℝ → X) (d e : ℕ → X) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
    ‖F n t - F n 0 - t • d n - (t^2/2 : ℝ) • e n‖ ≤ (s.L n)^k * |t|^3

/-- A unitary product with a uniform cubic remainder on incident columns. -/
structure ScaleCubic (E : Spectrum H) (s : ResponseScale) (U : ℕ → ℝ → Unitary H H) : Prop where
  strong : ∀ᶠ n in atTop, ResponseStrong (fun t => unitaryOp (U n t))
  expand : ∀ {u}, ScalePolynomial E s u → ∃ d e,
    ScalePolynomial E s (fun n => U n 0 (u n)) ∧ ScalePolynomial E s d ∧
    ScalePolynomial E s e ∧ ResponseCubic s (fun n t => U n t (u n)) d e

end QG.Scalar.Fields
