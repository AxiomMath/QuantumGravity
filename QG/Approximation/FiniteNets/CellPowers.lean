import QG.Approximation.FiniteNets.EnergyCells

/-! Comparison of the true energy powers with the powers of the rounded multiplier. The mesh is independent of the eventual finite rank. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {t a : ℝ} {x y : H.E}

def cellPower (E : Spectrum H) (t : ℝ) (p : ℕ) :=
  E.mult (powerSymbol p ∘ lowerTick t)

theorem InCell.power (h : InCell E t a x) (p : ℕ) :
    Graph (cellPower E t p) x (powerSymbol p a • x) := h.graph (powerMeas _)

theorem InCell.coeff_power (h : InCell E t a x) {p : ℕ} {z : H.E}
    (hg : Graph (cellPower E t p) y z) :
    ⟪x,z⟫_ℂ = powerSymbol p a * ⟪x,y⟫_ℂ := by
  have hs := realSymmetric E (f := fun e => (1 + lowerTick t e) ^ (p:ℝ))
    ((measurable_const.add (lowerTick_meas t)).pow_const _)
  rw [← symmetricPair hs (h.power p) hg,inner_smul_left,powerSymbol,Complex.conj_ofReal]

theorem tick_weaker (hp : E.nonnegative) (ht : 0 < t) {p : ℕ}
    (h : Graph (E.power p) x y) :
    ∃ z, Graph (cellPower E t p) x z ∧ ‖z‖ ≤ ‖y‖ := by
  suffices h' : ∃ z, Graph (cellPower E t p) x z ∧ ‖z‖ ≤ 1 * ‖y‖ by simpa using h'
  apply graphOfDomination ((powerMeas _).comp (lowerTick_meas t)) (powerMeas _) h zero_le_one
  filter_upwards [positiveAE hp x] with e he
  obtain ⟨hn,hl,_⟩ := tick_bounds ht he
  simp only [Function.comp_apply,powerSymbol,Real.rpow_natCast,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+lowerTick t e)^p),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+e)^p),one_mul]
  gcongr

theorem tick_stronger (hp : E.nonnegative) (ht : 0 < t) (ht' : t ≤ 1) {p : ℕ}
    (h : Graph (cellPower E t p) x y) :
    ∃ z, Graph (E.power p) x z ∧ ‖z‖ ≤ 2^p * ‖y‖ := by
  apply graphOfDomination (powerMeas _) ((powerMeas _).comp (lowerTick_meas t)) h (by positivity)
  filter_upwards [positiveAE hp x] with e he
  obtain ⟨hn,_,hl⟩ := tick_bounds ht he
  simp only [Function.comp_apply,powerSymbol,Real.rpow_natCast,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+lowerTick t e)^p),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+e)^p)]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

def regularSet (E : Spectrum H) := {x : H.E | ∀ p : ℕ, ∃ y, Graph (E.power p) x y}

theorem InCell.regular (h : InCell E t a x) (hp : E.nonnegative) (ht : 0 < t) (ht' : t ≤ 1) :
    x ∈ regularSet E := by
  intro p
  obtain ⟨z,hz,_⟩ := tick_stronger hp ht ht' (h.power p)
  exact ⟨z,hz⟩

end QG.Approximation
