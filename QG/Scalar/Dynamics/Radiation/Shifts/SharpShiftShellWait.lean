import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRadial
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Integration.Registered

/-! Actual signed waits and the enclosing spectral projection of the propagated shells. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private shell_radial_free_supported from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- Every polynomially bounded signed wait has free flight as its
comparison column. Both shell tests and the maximum-TT events hold on
that same comparison column. -/
theorem sharp_shift_shell_wait (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F plan o)} {collision : CollisionData}
    (R : RadialProduct.Data pack collision (registeredFactors F plan o))
    {C C₀ ρ θ H p N : ℝ} (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hρ : 0 ≤ ρ)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) (hp : 0 ≤ p) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ t : ℝ, |t| ≤ d^p →
      (∀ α β, α ≤ 247/1000 → 143/1000 ≤ β →
        let P := ShiftOuterFilling c C C d ρ θ α β
        ShiftOuterStep c H (pulseRadialWait (registeredFactors F plan o) t) (d^(-N)) P P) ∧
      (let P := ShiftOuterHard c C C₀ d θ
       ShiftOuterStep c H (pulseRadialWait (registeredFactors F plan o) t) (d^(-N)) P P) := by
  let x := finalCut F plan o
  let f := registeredFactors F plan o
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shifted_shell_radial_flight R hC hC₀ hρ hρθ hθ hθ' hN hp] with d hd hFlight
  intro t ht
  have hStep (test : ∀ n, Shell n → Spins n → Prop)
      (hCarrier : ∀ v, Supported (base c) v test → ShiftShellColumn c C C₀ d ρ θ v) :
      ShiftOuterStep c H (pulseRadialWait f t) (d^(-N))
        (fun v => Supported (base c) v test) (fun v => Supported (base c) v test) := by
    intro v hv
    refine ⟨x.F.free t v, (free_norm (x := x) t v).le, ?_, ?_, ?_⟩
    · exact hFlight v (hCarrier v hv) t ht
    · exact shell_radial_free_supported (x := x) hv t
    · intro I _ _ q hq
      exact shell_radial_free_supported (x := x) hq t
  exact ⟨fun α β hα hβ =>
    hStep _ (fun _ hv => shiftOuterFilling_carrier hd (zero_lt_one.trans_le hC) hα hβ hv),
    hStep _ (fun _ hv => shiftOuterHard_carrier hv)⟩

private theorem shell_wait_energy_projection {x : Realized c} {I : Set ℝ} (hI : MeasurableSet I)
    {v : x.H.E} (hv : Supported x v (fun _ k _ => (freeTotal c.hbar k).1 ∈ I)) :
    x.F.energy.P I v = v := by
  rw [x.F.totalEnergy I hI]
  apply wave_extensionality x.F
  intro n
  filter_upwards [hv n, x.F.particles (Prod.fst ⁻¹' I) (measurable_fst hI) n v] with k hk hWave
  rw [hWave]
  split_ifs with he
  · rfl
  · funext σ
    exact (not_ne_iff.mp (fun hNZ => he (hk σ hNZ))).symm

/-- One tail of the two shell bounds excludes every sharp guard and yields
an exact physical energy projection of each column. -/
theorem sharp_shift_shell_guards (c : Constants) {C C₀ ρ θ : ℝ}
    (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hρ : 0 ≤ ρ)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ v : completedHilbert.E, ShiftShellColumn c C C₀ d ρ θ v →
      (∀ (s : Schedule) (floor J : ℝ), Supported (base c) v (fun _ k _ => ¬ Guard.sharp c s floor J k)) ∧
      (base c).F.energy.P (Icc (c.mass*d^(1-ρ)/C) (c.mass*(2*C)*d^(1+ρ))) v = v := by
  have hSubpower : subpower atTop id (fun _ : ℝ => (0 : ℝ)) 0 := by
    intro ε hε
    simpa only [id_eq, zero_add, abs_zero] using (tendsto_rpow_atTop hε).eventually_ge_atTop (0 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    shifted_filling_guard_exclusions c hC hρ hρθ hθ hθ' zero_lt_one hSubpower,
    shifted_hard_guard_exclusions c hC (zero_lt_one.trans_le hC₀) hρθ hθ hθ'] with d hd hFill hHard
  intro v hv
  have hLow : d^(1-ρ)/C ≤ d/C := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (show 1-ρ ≤ 1 by linarith)
  have hHigh : (C+1)*d ≤ (2*C)*d^(1+ρ) := by
    have hExp : d ≤ d^(1+ρ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (show 1 ≤ 1+ρ by linarith)
    calc
      _ ≤ (2*C)*d := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by linarith)
  have hOut : d^(1-θ) ≤ C*d^(1-θ) :=
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hC
  have hTotal {n : ℕ} (k : Shell n) (σ : Spins n)
      (hk : ShiftFillingShell c C d ρ θ k ∨ ShiftHardShell c C C₀ d θ k σ) :
      Body.energy c k ∈ Icc (d^(1-ρ)/C) ((2*C)*d^(1+ρ)) := by
    rcases hk with hf | hh
    · exact ⟨hf.1.1, hf.1.2.trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))⟩
    · have hh' := shell_hard_total hd hθ.le hh
      exact ⟨hLow.trans hh'.1, hh'.2.trans hHigh⟩
  constructor
  · intro s floor J n
    filter_upwards [hv n] with k hk σ hn
    rcases hk σ hn with hf | hh
    · exact (hFill k Subset.rfl hf.1.1 hf.1.2 (hf.2.trans hOut)).1 s floor J
    · exact (hHard k σ (hLow.trans (shell_hard_total hd hθ.le hh).1)
        (hh.2.2.trans hOut) hh.1).2.2.2.1 s floor J
  · apply shell_wait_energy_projection measurableSet_Icc
    intro n
    filter_upwards [hv n] with k hk σ hn
    obtain ⟨hl, hu⟩ := hTotal k σ (hk σ hn)
    have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    rw [shell_impulse_physical_energy]
    exact ⟨(show c.mass*d^(1-ρ)/C = c.mass*(d^(1-ρ)/C) by ring).le.trans
      (mul_le_mul_of_nonneg_left hl hm.le),
      (mul_le_mul_of_nonneg_left hu hm.le).trans_eq (by ring)⟩

end QG.Scalar.Dynamics.Radiation
