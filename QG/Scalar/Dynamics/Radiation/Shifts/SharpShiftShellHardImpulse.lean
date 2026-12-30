import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport

/-! Signed annular impulses on the second-type shell. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private shell_impulse_cut_inherits from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulse
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

variable {c : Constants} {x : Realized c}

private theorem shell_hard_impulse_frequency {r R L : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (k : Space3) (hk : k ∈ impulseAnnulus r R L) (hR : 0 ≤ R) :
    frequency c k ≤ c.length*(2*(1+R)*(3+2/r)) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 ≤ 1+2/r := by positivity
  have hArg : 0 < 2+(1+2/r)*L := by positivity
  have hSq : Real.log (2+(1+2/r)*L) ≤ ((3+2/r)*L)^2 := by
    have hB : L ≤ (3+2/r)*L := le_mul_of_one_le_left hL₀.le (by linarith)
    have hC : 2+(1+2/r)*L ≤ (3+2/r)*L := by nlinarith
    have hP : 1 ≤ (3+2/r)*L := hL.trans hB
    linarith only [(Real.log_le_sub_one_of_pos hArg), hC,
      mul_nonneg (show 0 ≤ (3+2/r)*L by positivity) (sub_nonneg.mpr hP)]
  have hLog : rareReturn_annularLog r L ≤ (3+2/r)*L :=
    max_le (hL.trans (le_mul_of_one_le_left hL₀.le (by linarith)))
      ((Real.sqrt_le_iff).mpr ⟨by positivity, hSq⟩)
  exact mul_le_mul_of_nonneg_left (hk.2.trans ((div_le_iff₀ hL₀).mpr (by
    calc
      2*(1+R)*rareReturn_annularLog r L ≤ (2*(1+R))*((3+2/r)*L) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by ring))) (Real.sqrt_nonneg _)

/-- The cutoff leaves the exact hard group, energy interval, and each
exterior TT truth value intact on both signed impulse columns. -/
theorem sharp_shift_shell_hard_impulse (a : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {f : Amp} (hf : Annular f) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hBand : ∀ k, ¬ (r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0)
    {C C₀ θ θ' δ N : ℝ} (hC₀ : 1 ≤ C₀)
    (hθ : 0 < θ) (hθGap : θ < θ') (hδ : 0 < δ) (hN : 0 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 →
      L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') → ∀ (B : WhiteBasis),
      let U := a.W S B (dilate L ((L*t) • f))
      ∀ v : x.H.E, Supported x v (fun _ k σ => ShiftHardShell c C C₀ d θ' k σ) →
      ∀ sign : Bool, ∃ y : x.H.E,
        ‖y‖ ≤ ‖v‖ ∧ ‖(if sign then U else U.symm) v - y‖ ≤ K*d^(-N)*‖v‖ ∧
        Supported x y (fun _ k σ => ShiftHardShell c C C₀ d θ k σ) ∧
        ∀ {I : Set ℝ}, MeasurableSet I →
          (∀ k ∈ impulseAnnulus r R L, ∀ e ∈ I, frequency c k < e) →
          ∀ p : Prop, Supported x v (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) →
            Supported x y (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
  have hS := impulse_housing_eq x S hF
  subst S
  let S := housingSectors x
  obtain ⟨K,hK,hTail⟩ := shell_impulse_missed_tail a S hF hf hr hR hBand hθ hθGap hδ hN
  refine ⟨K,hK,?_⟩
  let J := c.length*(2*(1+R)*(3+2/r))
  filter_upwards [hTail, eventually_ge_atTop (40*C₀*J)] with d hTail hd
  intro L t hL ht hLd hShift B U v hv sign
  let T := impulseHardThreshold C₀ d
  let Q := (impulseHardOutsideEnergy S c T).P (Iic (c.mass*d^(1-θ)))
  let V := if sign then U else U.symm
  have hL₀ := zero_lt_one.trans_le hL
  have hJT : J ≤ T := (le_div_iff₀ (by positivity [zero_lt_one.trans_le hC₀])).mpr (by
    calc J*(40*C₀) = 40*C₀*J := by ring
         _ ≤ d := hd)
  have hAnn (k : Space3) (hk : k ∈ impulseAnnulus r R L) : frequency c k ≤ T :=
    (shell_hard_impulse_frequency hr hL k hk hR).trans hJT
  have hG : MeasurableSet {k : Space3 | frequency c k ≤ T} :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hComm {Y : Type} [MeasurableSpace Y] (A : SpinShellObservable Y)
      (hA : A.ignoresActive {k | frequency c k ≤ T}) (F : Set Y) (hF' : MeasurableSet F) :
      Function.Commute ((A.spectral S).P F) V := by
    intro z
    obtain ⟨h₁,h₂⟩ := shifted_impulse_spin_event a S hF B hr hR hL₀ hf.1 hBand t
      hG hAnn A hA hF' z
    cases sign
    · exact h₂
    · exact h₁
  have hOut := hTail hL ht hLd hShift B measurableSet_Ioi (fun k hk => not_lt_of_ge (hAnn k hk))
    v (fun n => (hv n).mono fun _ hk σ hNZ => (hk σ hNZ).2.2) sign
  refine ⟨Q (V v), (impulse_shell_projection_norm _ measurableSet_Iic _).trans_eq (V.norm_map v),
    hOut, shell_hard_projected rfl V v (hComm _ (impulseHardGroup_ignoresLow c T))
      (hComm _ (shell_hard_energy_ignores c T)) hv, ?_⟩
  intro I hI hAbove p hp
  obtain ⟨h₁,h₂⟩ := shifted_impulse_maxTT_support a S hF B hr hR hL₀ hf.1 hBand t hI hAbove p hp
  have hTT : Supported x (V v) (fun _ k σ => ResponseMaxTTIn c I k σ ↔ p) := by
    cases sign
    · exact h₂
    · exact h₁
  exact shell_impulse_cut_inherits Q _ (V v)
    (shell_colour_outside_mask (measurableSet_Ioi (a := T)) measurableSet_Iic (V v)) hTT

end QG.Scalar.Dynamics.Radiation
