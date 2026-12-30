import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftLetters

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private shell_radial_free_supported from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRadial

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem free_shift_outer_step {c : Constants} {H t : ℝ}
    (test : ∀ n, Shell n → Spins n → Prop) {Q : completedHilbert.E → Prop}
    (hQ : ∀ v, Supported (base c) v test → Q v) :
    ShiftOuterStep c H (lowerClock_freeUnitary (base c) t) 0
      (fun v => Supported (base c) v test) Q := by
  intro v hv
  let U : Unitary completedHilbert completedHilbert := lowerClock_freeUnitary (base c) t
  refine ⟨U v, (U.norm_map v).le, ?_, hQ _ (shell_radial_free_supported hv t), ?_⟩
  · change ‖U v - U v‖ ≤ 0 * ‖v‖
    rw [sub_self, norm_zero, zero_mul]
  · intro I _ _ p hp
    exact shell_radial_free_supported hp t

/-- An arbitrary length-dependent free phase preserves the two shell
supports, the exterior marker and the TT events used in the step. -/
theorem free_uniform_shell (c : Constants) (t : ℝ → ℝ) :
    UniformShell c (fun L => lowerClock_freeUnitary (base c) (t L)) := by
  refine ⟨0, ?_, ?_⟩
  · intro C C₀ ρ ρ' θ θ' δ α β η hC _ _ hρ _ _ hθ _ _ _ _ _ _ hη
    refine ⟨C, le_rfl, fun {_} _ => ⟨0, le_rfl, ?_⟩⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd L s _ _ _ _
    rw [zero_mul]
    have hLoss : (if d ≤ L^8 then ρ else 0) ≤ (if d ≤ L^8 then ρ' else 0) := by
      split <;> first | exact hρ.le | exact le_rfl
    exact ⟨free_shift_outer_step _ (fun _ hv => shiftOuterFilling_widen hd (zero_le_one.trans hC)
        (zero_le_one.trans hC) hLoss hθ.le (le_add_of_nonneg_right hη.le) (sub_le_self _ hη.le) hv),
      free_shift_outer_step _ (fun _ hv => shiftOuterHard_weaken hd hθ.le hv)⟩
  · intro C C₀ θ θ' δ N _ _ _ hθ _ _ _
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd L s _ _ _ _ P _ v hv
    let U : Unitary completedHilbert completedHilbert := lowerClock_freeUnitary (base c) (t s⁻¹)
    refine ⟨U v, (U.norm_map v).le, ?_, ⟨?_, ?_⟩, ?_⟩
    · change ‖U v - U v‖ ≤ 0 * d^(-N) * ‖v‖
      rw [sub_self, norm_zero, zero_mul, zero_mul]
    · exact shell_radial_free_supported (shiftOuterHard_weaken hd hθ.le hv.1) (t s⁻¹)
    · exact shell_radial_free_supported hv.2 (t s⁻¹)
    · intro I _ _ p hp
      exact shell_radial_free_supported hp (t s⁻¹)

/-- Free phase retains the original energy and clipped-square caps on
the same comparison column. -/
theorem free_capped_motion (c : Constants) (t : ℝ → ℝ) :
    CappedMotion c (fun a => lowerClock_freeUnitary (base c) (t a.L)) := by
  have hEnergy (A : ℝ) (v : completedHilbert.E) :
      ShiftCap c A v ↔ Supported (base c) v (fun _ k _ => c.mass * Body.energy c k ∈ Iic A) :=
    shell_impulse_mask_fixed (x := base c) completedSectors rfl ((base c).F.energy.P (Iic A))
      _ v (shell_impulse_total_mask (x := base c) measurableSet_Iic v)
  have hSquare (A : ℝ) (v : completedHilbert.E) :
      SquareCap c A v ↔ Supported (base c) v
        (fun n k _ => (clippedSquare c.hbar).value n k ∈ Iic A) :=
    shell_impulse_mask_fixed (x := base c) completedSectors rfl
      ((clippedSquareSpectrum completedSectors c.hbar).P (Iic A)) _ v
      (fun n => (clippedSquare c.hbar).spectral_event completedSectors (Iic A) measurableSet_Iic n v)
  intro K _
  refine ⟨K, le_rfl, ?_⟩
  intro N _
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd a v hvE hvS
  let L := a.L
  let U : Unitary completedHilbert completedHilbert := lowerClock_freeUnitary (base c) (t L)
  refine ⟨U v, (hEnergy _ _).mpr (shell_radial_free_supported ((hEnergy _ _).mp hvE) (t L)),
    (hSquare _ _).mpr (shell_radial_free_supported ((hSquare _ _).mp hvS) (t L)),
    (U.norm_map v).le, ?_⟩
  change ‖U v - U v‖ ≤ d^(-N)*‖v‖
  rw [sub_self, norm_zero]
  exact mul_nonneg (Real.rpow_nonneg hd.le _) (norm_nonneg _)

/-- The signed physical wait differs from its free phase by a rapid
norm error on either original shell, uniformly over polynomial lengths. -/
theorem radial_free_comparison {c : Constants} (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F plan o)} {collision : CollisionData}
    (D : RadialProduct.Data pack collision (registeredFactors F plan o)) (T : ℝ) :
    ShellComparison c
      (fun L => pulseRadialWait (registeredFactors F plan o) (L*T))
      (fun L => lowerClock_freeUnitary (base c) (L*T)) := by
  intro C C₀ θ p N hC hC₀ hθ hθ' hp hN
  have hp' : 0 ≤ p+1 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop |T|,
    shifted_shell_radial_flight D hC hC₀ (show (0 : ℝ) ≤ 0 from le_rfl)
      (show (0 : ℝ) < θ/10 by positivity) hθ hθ' hN hp'] with d hd hT hFlight
  intro L hL hLd v hv
  have hd₀ := zero_lt_one.trans_le hd
  have ht : |L*T| ≤ d^(p+1) := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hL), Real.rpow_add hd₀, Real.rpow_one]
    exact mul_le_mul hLd hT (abs_nonneg _) (Real.rpow_nonneg hd₀.le _)
  exact hFlight v hv (L*T) ht

end QG.Scalar.Dynamics.Radiation
