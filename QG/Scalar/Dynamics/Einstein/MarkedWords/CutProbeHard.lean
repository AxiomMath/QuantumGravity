import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeLocal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardSupport
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch

/-! The cutoff probe on the hard shell with its exterior patch and TT tests. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private shell_impulse_cut_inherits from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulse
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The outgoing low-frequency projection preserves the exact hard group
and loses at most the prescribed rapid tail. -/
theorem cutProbe_hard {c : Constants} (z : Label) {C C₀ θ θ' N : ℝ}
    (hC : 1 ≤ C) (hC₀ : 1 ≤ C₀) (hθ : 0 < θ) (hGap : θ < θ')
    (hθ' : θ' < 1/10000) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ a : ProbePoint, ∀ P : SpinShellObservable Prop,
      ShiftExterior c (impulseHardThreshold C₀ d) P →
      ShiftOuterStep c (d^(3/20 : ℝ)) (cutProbe c z d a) (d^(-N))
        (fun v => ShiftOuterHard c C C₀ d θ' v ∧ Supported (base c) v (fun _ k σ => P.value k σ))
        (fun v => ShiftOuterHard c C C₀ d θ v ∧ Supported (base c) v (fun _ k σ => P.value k σ)) := by
  let α := 1-(θ+θ')/2
  let β := (α+(1-θ))/2
  have hα : 0 < α := by dsimp only [α]; linarith only [hθ, hGap, hθ']
  have hIn : 1-θ' < α := by dsimp only [α]; linarith
  have hαβ : α < β := by dsimp only [α, β]; linarith
  have hOut : β < 1-θ := by dsimp only [α, β]; linarith
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hScale : 0 < 40*C₀ := by positivity [zero_lt_one.trans_le hC₀]
  filter_upwards [eventually_ge_atTop C, cutProbe_active_tail (c := c) z hα hαβ hN,
    cutProbe_local (c := c) z, cutProbe_exterior (c := c) z, cutProbe_tt (c := c) z,
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hIn zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hOut hMass,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17/20)).eventually_ge_atTop (40*C₀)]
    with d hdC hTail hLocal hExterior hTT hInput hOutput hThreshold
  simp only [one_mul] at hInput hOutput
  intro a P hP v hv
  let T := impulseHardThreshold C₀ d
  let V : Set Space3 := {k | frequency c k ≤ T}
  let X := impulseHardOutsideEnergy completedSectors c T
  let U := cutProbe c z d a
  let Q := X.P (Iic (c.mass*d^(1-θ)))
  have hd : 0 < d := zero_lt_one.trans_le (hC.trans hdC)
  have hT : d^(3/20 : ℝ) ≤ T := (le_div_iff₀ hScale).mpr (by
    calc
      _ ≤ d^(3/20 : ℝ)*d^(17/20 : ℝ) :=
        mul_le_mul_of_nonneg_left hThreshold (Real.rpow_nonneg hd.le _)
      _ = d := by rw [← Real.rpow_add hd, show (3/20 : ℝ)+17/20 = 1 by norm_num, Real.rpow_one])
  have hV : MeasurableSet V :=
    measurableSet_le (measurable_const.mul continuous_norm.measurable) measurable_const
  have hX : impulseActiveEnergy completedSectors c.hbar hV = X := by
    unfold X impulseHardOutsideEnergy impulseOutsideEnergy
    congr 1
    ext k
    change frequency c k ≤ T ↔ ¬ T < frequency c k
    exact not_lt.symm
  have hSub : {k | frequency c k ≤ d^(3/20 : ℝ)} ⊆ V :=
    fun _ hk => (show _ ≤ _ from hk).trans hT
  have hLocalU (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0)
      (u : completedHilbert.E) : U (completedSectors.displacement f u) =
        completedSectors.displacement f (U u) :=
    hLocal a hSub f hf hfV u
  have hHousing : housingSectors (base c) = completedSectors := impulse_housing_eq _ _ rfl
  have hLocalH (f : Amp) (hf : Amplitude f) (hfV : ∀ᵐ k ∂volume, k ∈ V → f k = 0)
      (u : completedHilbert.E) : U ((housingSectors (base c)).displacement f u) =
        (housingSectors (base c)).displacement f (U u) := by
    rw [hHousing]
    exact hLocalU f hf hfV u
  have hComm {Y : Type} [MeasurableSpace Y] (O : SpinShellObservable Y) (hO : O.ignoresActive V)
      (F : Set Y) (hF : MeasurableSet F) :
      Function.Commute ((O.spectral (housingSectors (base c))).P F) U :=
    fun u => (impulse_spin_event_of_local (x := base c) hV U hLocalH O hO hF u).1
  have hCap : X.P (Iic (d^α)) v = v := by
    have h := (shell_colour_outside_fixed (x := base c) (measurableSet_Ioi (a := T))
      (measurableSet_Iic (a := d^α)) v).mpr
        (fun n => (hv.1 n).mono fun _ hk σ hNZ =>
          (mul_le_mul_of_nonneg_left (hk σ hNZ).2.2 hMass.le).trans hInput)
    rw [hHousing] at h
    exact h
  have hLeak := hTail a hV hLocalU v (by rw [hX]; exact hCap)
  rw [hX] at hLeak
  have hError : ‖U v-Q (U v)‖ ≤ d^(-N)*‖v‖ := by
    change ‖U v-X.P (Iic (c.mass*d^(1-θ))) (U v)‖ ≤ _
    rw [shell_impulse_projection_error X measurableSet_Iic, compl_Iic]
    exact (shell_impulse_projection_mono X measurableSet_Ioi measurableSet_Ioi
      (Ioi_subset_Ioi hOutput) (U v)).trans hLeak
  have hKeep := shell_hard_projected (x := base c) (T := T) (θ := θ) rfl U v
    (hComm _ (impulseHardGroup_ignoresLow c T)) (hComm _ (shell_hard_energy_ignores c T)) hv.1
  rw [hHousing] at hKeep
  have hInherit {R : ∀ n, Shell n → Spins n → Prop}
      (h : Supported (base c) (U v) R) : Supported (base c) (Q (U v)) R := by
    have hMask := shell_colour_outside_mask (x := base c) (measurableSet_Ioi (a := T))
      (measurableSet_Iic (a := c.mass*d^(1-θ))) (U v)
    rw [hHousing] at hMask
    exact shell_impulse_cut_inherits (x := base c) Q _ (U v) hMask h
  have hPatch := hExterior a P (hP.2.1 hSub) v hv.2
  refine ⟨Q (U v), (impulse_shell_projection_norm X measurableSet_Iic _).trans_eq (U.norm_map v),
    hError, ⟨hKeep, hInherit hPatch⟩, ?_⟩
  intro I hI hAbove p hp
  exact hInherit (hTT a v hI hAbove p hp)

end QG.Scalar.Dynamics.Radiation
