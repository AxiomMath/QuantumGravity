import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionReach

/-! The outside-energy tail needs forms only at the reached energy scales. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

open private shell_subtraction_weight_on_cap shell_subtraction_weight_tail shell_subtraction_outside_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

theorem shell_subtraction_reached_outside_tail
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ)
    {p q L : ℝ} (hp : 8*B < p) (hL : 0 ≤ L)
    (hForm : let W := (impulseOutsideEnergy completedSectors c hJ).bounded (shellSubtractionWeight b m)
      ∀ i {I : Set ℝ}, ShellSubtractionReachedInterval B (p/8) (8*q) I →
        ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
          ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
            |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2)
    (v : completedHilbert.E) (hv : (impulseOutsideEnergy completedSectors c hJ).P (Iic a) v = v)
    (hTotal : (base c).F.energy.P (Icc p q) v = v) (sign : Bool) :
    let X := impulseOutsideEnergy completedSectors c hJ
    let Z := if sign then V else V.symm
    ‖Z v - X.P (Iic b) (Z v)‖ ≤ (Real.exp (L * |-1 / c.hbar|))^8 * ((1+a)/(1+b))^m * ‖v‖ := by
  intro X Z
  let W := X.bounded (shellSubtractionWeight b m)
  let D := (Real.exp (L * |-1 / c.hbar|))^8
  have hD : 0 ≤ D := by positivity
  have hPos : 0 < (1+b)^m := by positivity
  have hBoth := shell_subtraction_reached_weighted_propagation h hB W
    (shell_subtraction_outside_commutes c hJ b m) hp hL hForm v hTotal
  have hBound : ‖W (Z v)‖ ≤ D * ‖W v‖ := by
    cases sign
    · exact hBoth.2
    · exact hBoth.1
  have hTail := (shell_subtraction_weight_tail X hb m (Z v)).trans
    (hBound.trans (mul_le_mul_of_nonneg_left (shell_subtraction_weight_on_cap X ha b m v hv) hD))
  rw [shell_impulse_projection_error X measurableSet_Iic, compl_Iic, div_pow]
  calc
    _ ≤ (D * ((1+a)^m * ‖v‖)) / (1+b)^m := (le_div_iff₀' hPos).mpr hTail
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv ((1+a)^m)]; ring

/-- Uniform outside-energy form prices on the four original interval
types. The price at a given order precedes every physical scale. -/
def ShellSubtractionReachedOutsideForms
    (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (T : Bool → ℕ → Op completedHilbert) (C B θ : ℝ)
    (p q : ℝ → ℝ) (J : ℝ → Set ℝ) (hJ : ∀ d, MeasurableSet (J d)) : Prop :=
  ∀ m : ℕ, ∃ L ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
    let W := (impulseOutsideEnergy completedSectors c (hJ d)).bounded
      (shellSubtractionWeight (c.mass * d^(1-θ)) m)
    ∀ i {I : Set ℝ}, ShellSubtractionReachedInterval B (p d/8) (8*q d) I →
      ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
        ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
          |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2

theorem shell_subtraction_reached_rapid_outside
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {θ θ' : ℝ} (hGap : θ < θ') (hθ' : θ' < 1)
    {J : ℝ → Set ℝ} (hJ : ∀ d, MeasurableSet (J d))
    (p q : ℝ → ℝ) (hp : ∀ᶠ d : ℝ in atTop, 8*B < p d)
    (hForms : ShellSubtractionReachedOutsideForms c s visible first stage K near T C B θ p q J hJ)
    (N : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ (v : completedHilbert.E) (sign : Bool),
      let X := impulseOutsideEnergy completedSectors c (hJ d)
      let Z := if sign then V else V.symm
      (base c).F.energy.P (Icc (p d) (q d)) v = v →
      X.P (Iic (c.mass*d^(1-θ'))) v = v →
      ‖Z v - X.P (Iic (c.mass*d^(1-θ))) (Z v)‖ ≤ D*d^(-N)*‖v‖ := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hGap' : 0 < θ'-θ := sub_pos.mpr hGap
  obtain ⟨m, hm⟩ := exists_nat_ge (N / (θ'-θ))
  have hm' := (div_le_iff₀ hGap').mp hm
  obtain ⟨L, hL, hLForms⟩ := hForms m
  let F := (Real.exp (L * |-1 / c.hbar|))^8
  have hF : 0 ≤ F := by positivity
  refine ⟨F * 2^m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp, hLForms,
      shell_impulse_eventual_rpow_le (A := 1) (B := c.mass)
        (show (0 : ℝ) < 1-θ' by linarith) hMass] with d hd hp hForm hLarge
  intro v sign X Z hTotal hv
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let a := c.mass*d^(1-θ')
  let b := c.mass*d^(1-θ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hOne : 1 ≤ a := by simpa only [Real.rpow_zero, one_mul] using hLarge
  have hRatio : (1+a)/(1+b) ≤ 2 * d^(θ-θ') := by
    calc
      _ ≤ (2*a)/b := div_le_div₀ (by positivity) (by simpa only [two_mul] using add_le_add_left hOne a) hb (by linarith)
      _ = _ := by
        dsimp only [a, b]
        rw [show 2 * (c.mass*d^(1-θ')) = c.mass * (2*d^(1-θ')) by ring,
          mul_div_mul_left _ _ hMass.ne', mul_div_assoc, ← Real.rpow_sub hd₀,
          show (1-θ')-(1-θ) = θ-θ' by ring]
  have hPower : ((1+a)/(1+b))^m ≤ 2^m * d^(-N) := by
    have hRaise := pow_le_pow_left₀ (show 0 ≤ (1+a)/(1+b) by positivity) hRatio m
    rw [mul_pow, show (d ^ (θ-θ')) ^ m = d^((θ-θ')*(m : ℝ)) by
      rw [Real.rpow_mul hd₀.le, Real.rpow_natCast]] at hRaise
    exact hRaise.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd (by linarith)) (by positivity))
  have hTail := shell_subtraction_reached_outside_tail h hB (hJ d) ha hb.le m hp hL hForm v hv hTotal sign
  exact hTail.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hF)
    (norm_nonneg _)).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
