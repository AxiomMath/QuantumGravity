import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellFree

/-! The registered rotation, annular shear and radial wait satisfy the same step contract. -/

noncomputable section
open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration

namespace QG.Scalar.Dynamics.Radiation
namespace ShiftNormalStep

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : ℝ}

private theorem signed_coe (V : Unitary completedHilbert completedHilbert) (sign : Bool) :
    ((if sign then V else V.symm : Unitary completedHilbert completedHilbert) :
      completedHilbert.E → completedHilbert.E) =
      (if sign then (V : completedHilbert.E → completedHilbert.E)
        else (V.symm : completedHilbert.E → completedHilbert.E)) := by
  cases sign <;> rfl

theorem regular {V : Unitary completedHilbert completedHilbert}
    (hHard : ShiftOuterHardPropagation c H V) (hFill : ShiftRegularFillingPropagation c H V)
    (sign : Bool) : ShiftNormalStep c H (fun _ _ => if sign then V else V.symm) := by
  intro C C₀ ρ ρ' θ θ' δ α β η hC hC₀ hρ hρGap hρθ hθ hGap hθ' _ hα hα' hβ hβ' hη
  have hρs : ρ < θ/10 := by linarith
  have hρz : (0 : ℝ) < θ/10 := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := hFill hC hρ hρs hθ hGap hθ' hα hα' hβ hβ' hη
  obtain ⟨C₂, hC₂, h₂⟩ := hFill hC (show (0 : ℝ) ≤ 0 from le_rfl) hρz hθ hGap hθ' hα hα' hβ hβ' hη
  let D := max C₁ C₂
  refine ⟨D, hC₁.trans (le_max_left ..), ?_⟩
  intro N hN
  obtain ⟨K₁, hK₁, h₁⟩ := h₁ hN
  obtain ⟨K₂, hK₂, h₂⟩ := h₂ hN
  obtain ⟨K₃, hK₃, h₃⟩ := hHard hC hC₀ hθ hGap hθ' hN
  refine ⟨K₁+K₂+K₃, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁, h₂, h₃] with d hd h₁ h₂ h₃
  intro L t _ _ _ _
  have hd₀ := zero_lt_one.trans_le hd
  have hDpos : 0 < D := zero_lt_one.trans_le (hC.trans (hC₁.trans (le_max_left ..)))
  simp only [signed_coe]
  refine ⟨?_, (h₃ sign).error_mono
    (mul_le_mul_of_nonneg_right (show K₃ ≤ K₁+K₂+K₃ by linarith) (Real.rpow_nonneg hd₀.le _))⟩
  by_cases hdL : d ≤ L^8
  · simp only [ite_eq_left hdL]
    refine ((h₁ sign).to_weaker ?_).error_mono (mul_le_mul_of_nonneg_right (show K₁ ≤ K₁+K₂+K₃ by linarith) (Real.rpow_nonneg hd₀.le _))
    intro y hy
    have h := shiftOuterFilling_mono (C' := D) (D' := D) hd₀ (by linarith : 0 < C₁) (by linarith : 0 < C₁)
      (le_max_left _ _) (le_max_left _ _) hy
    exact shiftOuterFilling_widen hd hDpos.le hDpos.le hρGap.le le_rfl le_rfl le_rfl h
  · simp only [ite_eq_right hdL]
    refine ((h₂ sign).to_weaker ?_).error_mono (mul_le_mul_of_nonneg_right (show K₂ ≤ K₁+K₂+K₃ by linarith) (Real.rpow_nonneg hd₀.le _))
    exact fun _ hy => shiftOuterFilling_mono hd₀ (by linarith : 0 < C₂) (by linarith : 0 < C₂)
      (le_max_right _ _) (le_max_right _ _) hy

theorem impulse {A : Shear c} {f : Amp} (h : ShiftPhysicalImpulsePropagation c H A f)
    (B : WhiteBasis) (sign : Bool) :
    ShiftNormalStep c H (fun L t =>
      let U := A.W completedSectors B (dilate L ((L*t) • f))
      if sign then U else U.symm) := by
  intro C C₀ ρ ρ' θ θ' δ α β η hC hC₀ hρ hρGap hρθ hθ hGap _ hδ _ hα' hβ _ hη
  have hαs : α < 1/2 := by linarith
  have hβs : 1/8 < β := by linarith
  have hρp : 0 < ρ' := hρ.trans_lt hρGap
  refine ⟨4*C, by linarith, ?_⟩
  intro N hN
  obtain ⟨K₁,hK₁,h₁⟩ := h.1 hC hρ hρGap hρθ hθ hGap hδ hαs hβs hη hN
  obtain ⟨K₂,hK₂,h₂⟩ := h.1 hC (show (0 : ℝ) ≤ 0 from le_rfl) hρp hρθ hθ hGap hδ hαs hβs hη hN
  obtain ⟨K₃,hK₃,h₃⟩ := h.2 (C := C) hC₀ hθ hGap hδ hN
  refine ⟨K₁+K₂+K₃, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁,h₂,h₃] with d hd h₁ h₂ h₃
  intro L t hL ht hLd hShift
  simp only [signed_coe]
  refine ⟨?_, (h₃ hL ht hLd hShift B sign).error_mono
    (mul_le_mul_of_nonneg_right (show K₃ ≤ K₁+K₂+K₃ by linarith)
      (Real.rpow_nonneg (zero_le_one.trans hd) _))⟩
  by_cases hdL : d ≤ L^8
  · simpa only [ite_eq_left hdL] using (h₁ hL ht hLd hShift B sign).error_mono
      (mul_le_mul_of_nonneg_right (show K₁ ≤ K₁+K₂+K₃ by linarith) (Real.rpow_nonneg (by linarith) (-N)))
  · simpa only [ite_eq_right hdL] using (h₂ hL ht hLd hShift B sign).error_mono
      (mul_le_mul_of_nonneg_right (show K₂ ≤ K₁+K₂+K₃ by linarith) (Real.rpow_nonneg (by linarith) (-N)))

theorem wait (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F plan o)} {collision : CollisionData}
    (R : RadialProduct.Data pack collision (registeredFactors F plan o)) (T : ℝ) :
    ShiftNormalStep c H (fun L _ => pulseRadialWait (registeredFactors F plan o) (L*T)) := by
  intro C C₀ ρ ρ' θ θ' δ α β η hC hC₀ hρ hρGap hρθ hθ hGap hθ' hδ _ hα' hβ _ hη
  have hρs : ρ < θ'/10 := by linarith
  have hρz : (0 : ℝ) < θ'/10 := by linarith
  have hPos := hθ.trans hGap
  let p := 1/δ+1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hα₀ : α ≤ 247/1000 := by linarith
  have hβ₀ : 143/1000 ≤ β := by linarith
  refine ⟨C, le_rfl, ?_⟩
  intro N hN
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop |T|,
    sharp_shift_shell_wait F plan o R (H := H) hC hC₀ hρ hρs hPos hθ' hp hN,
    sharp_shift_shell_wait F plan o R (H := H) hC hC₀ (show (0 : ℝ) ≤ 0 from le_rfl) hρz hPos hθ' hp hN]
    with d hd hT h₁ h₂
  intro L t hL _ hLd _
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hTime : |L*T| ≤ d^p := by
    change |L*T| ≤ d^(1/δ+1)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hL), Real.rpow_add hd₀, Real.rpow_one]
    exact mul_le_mul hLd hT (abs_nonneg _) (Real.rpow_nonneg hd₀.le _)
  obtain ⟨hf₁, hh⟩ := h₁ (L*T) hTime
  have hf₂ := (h₂ (L*T) hTime).1
  have hc : 0 ≤ C := zero_le_one.trans hC
  simp only [one_mul]
  refine ⟨?_, hh.to_weaker (fun _ => shiftOuterHard_weaken hd hGap.le)⟩
  by_cases hdL : d ≤ L^8
  · simp only [ite_eq_left hdL]
    exact (hf₁ α β hα₀ hβ₀).to_weaker fun _ =>
      shiftOuterFilling_widen hd hc hc hρGap.le hGap.le (by linarith) (by linarith)
  · simp only [ite_eq_right hdL]
    exact (hf₂ α β hα₀ hβ₀).to_weaker fun _ =>
      shiftOuterFilling_widen hd hc hc le_rfl hGap.le (by linarith) (by linarith)

end ShiftNormalStep
end QG.Scalar.Dynamics.Radiation
