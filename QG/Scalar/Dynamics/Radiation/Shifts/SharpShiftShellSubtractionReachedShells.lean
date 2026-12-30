import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtraction
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionReachTail

/-! The signed shell estimates with forms restricted to reached dyads. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

open private shell_subtraction_signed_event shell_subtraction_tt from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtraction

private theorem shell_subtraction_total_projection {c : Constants}
    {a b : ℝ} {v : completedHilbert.E}
    (hv : Supported (base c) v (fun _ k _ => Body.energy c k ∈ Icc a b)) :
    (base c).F.energy.P (Icc (c.mass*a) (c.mass*b)) v = v := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  apply (shell_impulse_mask_fixed (x := base c) completedSectors rfl _ _ v
    (shell_impulse_total_mask (x := base c) measurableSet_Icc v)).mpr
  exact fun n => (hv n).mono fun _ hk σ hσ =>
    ⟨mul_le_mul_of_nonneg_left (hk σ hσ).1 hm.le,
      mul_le_mul_of_nonneg_left (hk σ hσ).2 hm.le⟩

private theorem shell_subtraction_eventual_floor {B R e : ℝ} (hR : 0 < R) (he : 0 < e) :
    ∀ᶠ d : ℝ in atTop, 8*B < R*d^e := by
  filter_upwards [shell_impulse_eventual_rpow_le (A := 8*B+1) (B := R) he hR] with d hd
  simp only [Real.rpow_zero, mul_one] at hd
  exact (by linarith : 8*B < 8*B+1).trans_le hd

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- The original filling band is retained, with the same total-energy
exponent and at most nine times the incident annulus constant. -/
theorem sharp_shift_shell_filling_subtraction_reached
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {C₀ ρ θ θ' α β H : ℝ} (hC₀ : 1 ≤ C₀) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hGap : θ < θ') (hθ' : θ' < 1)
    (hForms : ShellSubtractionReachedOutsideForms c s visible first stage K near T C B θ
      (fun d => c.mass*(d^(1-ρ)/C₀)) (fun d => c.mass*(C₀*d^(1+ρ)))
      (fun d => Icc (d^(-α)/C₀) (C₀*d^(-β))) (fun _ => measurableSet_Icc))
    (hTT : ∀ {U : Set ℝ} (hU : MeasurableSet U), U ⊆ Ioi H →
      ShellSubtractionRowEvents c visible first stage K A near (impulseMaxTTObservable c U hU))
    (N : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      let I := Icc (d^(-α)/C₀) (C₀*d^(-β))
      ∀ (v : completedHilbert.E), Supported (base c) v (fun _ k _ =>
        Body.energy c k ∈ Icc (d^(1-ρ)/C₀) (C₀*d^(1+ρ)) ∧
        (responseBandSums c I k).1 ≤ d^(1-θ')) →
      ∀ sign : Bool, ∃ y : completedHilbert.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then V else V.symm) v - y‖ ≤ D*d^(-N)*‖v‖ ∧
        Supported (base c) y (fun _ k _ =>
          Body.energy c k ∈ Icc (d^(1-ρ)/(9*C₀)) ((9*C₀)*d^(1+ρ)) ∧
          (responseBandSums c I k).1 ≤ d^(1-θ)) ∧
        ∀ {U : Set ℝ}, MeasurableSet U → U ⊆ Ioi H → ∀ p : Prop,
          Supported (base c) v (fun _ k σ => ResponseMaxTTIn c U k σ ↔ p) →
            Supported (base c) y (fun _ k σ => ResponseMaxTTIn c U k σ ↔ p) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hs := impulse_housing_eq (base c) completedSectors rfl
  have hFloor : ∀ᶠ d : ℝ in atTop, 8*B < c.mass*(d^(1-ρ)/C₀) := by
    filter_upwards [shell_subtraction_eventual_floor (B := B) (R := c.mass/C₀)
        (by positivity) (show 0 < 1-ρ by linarith)] with d hd
    exact hd.trans_eq (by ring)
  obtain ⟨D, hD, hTail⟩ := shell_subtraction_reached_rapid_outside h hB hGap hθ'
    (fun _ => measurableSet_Icc) _ _ hFloor hForms N
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTail] with d hd hTail
  intro I v hv sign
  have hI : MeasurableSet I := measurableSet_Icc
  let X := impulseOutsideEnergy completedSectors c hI
  let Z := if sign then V else V.symm
  let b := c.mass*d^(1-θ)
  let Q := X.P (Iic b)
  have hvX : X.P (Iic (c.mass*d^(1-θ'))) v = v := by
    have he := (shell_colour_outside_fixed (x := base c) hI measurableSet_Iic v).mpr
      (fun n => (hv n).mono fun _ hk σ hσ => mul_le_mul_of_nonneg_left (hk σ hσ).2 hm.le)
    rwa [hs] at he
  have ha : 0 < d^(1-ρ)/C₀ := by positivity
  have hab : d^(1-ρ)/C₀ ≤ C₀*d^(1+ρ) := by
    calc
      _ ≤ d^(1-ρ) := div_le_self (by positivity) hC₀
      _ ≤ d^(1+ρ) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC₀
  have hvE := shell_subtraction_total_projection (a := d^(1-ρ)/C₀) (b := C₀*d^(1+ρ))
    (fun n => (hv n).mono fun _ hk σ hσ => (hk σ hσ).1)
  have hAnn := shell_subtraction_signed_annulus h ha hab
    (fun n => (hv n).mono fun _ hk σ hσ => (hk σ hσ).1) sign
  have hMask := shell_colour_outside_mask (x := base c) hI (measurableSet_Iic (a := b)) (Z v)
  rw [hs] at hMask
  have hKeep := shell_impulse_mask_support (x := base c) Q _ (Z v) hMask hAnn
  refine ⟨Q (Z v), (impulse_shell_projection_norm X measurableSet_Iic _).trans_eq (Z.norm_map v),
    hTail v sign hvE hvX, ?_, ?_⟩
  · intro n
    refine (hKeep n).mono fun _ hk σ hσ => ⟨?_, le_of_mul_le_mul_left (hk σ hσ).2 hm⟩
    rw [show d^(1-ρ)/(9*C₀) = d^(1-ρ)/C₀/9 by ring,
      show (9*C₀)*d^(1+ρ) = 9*(C₀*d^(1+ρ)) by ring]
    exact (hk σ hσ).1
  · intro U hU hAbove p hp
    exact shell_subtraction_tt h hB hU (hTT hU hAbove) hI b v sign p hp

/-- The same signed subtraction retains the hard group and the literal
hard sum interval, at the enlarged outside-energy cap. -/
theorem sharp_shift_shell_hard_subtraction_reached
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {C₁ C₀ θ θ' H : ℝ} (hC₁ : 1 ≤ C₁) (hθ₀ : 0 ≤ θ') (hGap : θ < θ') (hθ' : θ' < 1)
    (hForms : ShellSubtractionReachedOutsideForms c s visible first stage K near T C B θ
      (fun d => c.mass*(d/C₁)) (fun d => c.mass*((C₁+1)*d))
      (fun d => Ioi (impulseHardThreshold C₀ d)) (fun _ => measurableSet_Ioi))
    (hHard : ∀ᶠ d : ℝ in atTop,
      ShellSubtractionRowEvents c visible first stage K A near (impulseHardGroupObservable c (impulseHardThreshold C₀ d)) ∧
      ShellSubtractionRowEvents c visible first stage K A near (shellHardEnergyObservable c (impulseHardThreshold C₀ d)))
    (hTT : ∀ {U : Set ℝ} (hU : MeasurableSet U), U ⊆ Ioi H →
      ShellSubtractionRowEvents c visible first stage K A near (impulseMaxTTObservable c U hU))
    (N : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ (v : completedHilbert.E), Supported (base c) v (fun _ k σ => ShiftHardShell c C₁ C₀ d θ' k σ) →
      ∀ sign : Bool, ∃ y : completedHilbert.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then V else V.symm) v - y‖ ≤ D*d^(-N)*‖v‖ ∧
        Supported (base c) y (fun _ k σ => ShiftHardShell c C₁ C₀ d θ k σ) ∧
        ∀ {U : Set ℝ}, MeasurableSet U → U ⊆ Ioi H → ∀ p : Prop,
          Supported (base c) v (fun _ k σ => ResponseMaxTTIn c U k σ ↔ p) →
            Supported (base c) y (fun _ k σ => ResponseMaxTTIn c U k σ ↔ p) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hs := impulse_housing_eq (base c) completedSectors rfl
  have hFloor : ∀ᶠ d : ℝ in atTop, 8*B < c.mass*(d/C₁) := by
    filter_upwards [shell_subtraction_eventual_floor (B := B) (R := c.mass/C₁)
        (by positivity) (show 0 < (1 : ℝ) by norm_num)] with d hd
    rw [Real.rpow_one] at hd
    exact hd.trans_eq (by ring)
  obtain ⟨D, hD, hTail⟩ := shell_subtraction_reached_rapid_outside h hB hGap hθ'
    (fun _ => measurableSet_Ioi) _ _ hFloor hForms N
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTail, hHard] with d hd hTail hHard
  intro v hv sign
  let L := impulseHardThreshold C₀ d
  let X := impulseHardOutsideEnergy completedSectors c L
  let Z := if sign then V else V.symm
  let b := c.mass*d^(1-θ)
  let Q := X.P (Iic b)
  have hvX : X.P (Iic (c.mass*d^(1-θ'))) v = v := by
    have he := (shell_colour_outside_fixed (x := base c) (measurableSet_Ioi (a := L)) measurableSet_Iic v).mpr
      (fun n => (hv n).mono fun _ hk σ hσ => mul_le_mul_of_nonneg_left (hk σ hσ).2.2 hm.le)
    rwa [hs] at he
  have hvE := shell_subtraction_total_projection (a := d/C₁) (b := (C₁+1)*d)
    (fun n => (hv n).mono fun _ hk σ hσ => shell_hard_total hd hθ₀ (hk σ hσ))
  have hKeep := shell_hard_projected (x := base c) (T := L) (θ := θ) rfl Z v
    (fun _ hF => shell_subtraction_signed_event h hB hHard.1 sign hF)
    (fun _ hF => shell_subtraction_signed_event h hB hHard.2 sign hF) hv
  rw [hs] at hKeep
  refine ⟨Q (Z v), (impulse_shell_projection_norm X measurableSet_Iic _).trans_eq (Z.norm_map v),
    hTail v sign hvE hvX, hKeep, ?_⟩
  intro U hU hAbove p hp
  exact shell_subtraction_tt h hB hU (hTT hU hAbove) measurableSet_Ioi b v sign p hp

end QG.Scalar.Dynamics.Radiation
