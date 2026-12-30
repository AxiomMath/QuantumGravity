import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseOutside
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns

/-! Filling-shell propagation by a probe piece local off the main band. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private impulseOutside_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private impulseActiveObservable impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The unchanged main-band energy and a rapid outside-energy cutoff
give the outgoing filling shell for a local cutoff probe. -/
theorem probeOuter_filling {c : Constants} (z : Label) {C θ θ' N : ℝ}
    (hC : 1 ≤ C) (hθ : 0 < θ) (hGap : θ < θ') (hθ' : θ' < 1/10000) (hN : 0 ≤ N) :
    ∀ᶠ d : ℝ in atTop, ∀ (a : ProbePoint) {H : Set Space3}, MeasurableSet H → ∀ α β : ℝ,
      let f := H.indicator (probeLeg c z a)
      let U := (lateShear c).W completedSectors whiteBasis f
      ProbeLocal c f (probeBand c C d α β)ᶜ →
      (∀ v, ShiftOuterTT c (d^(3/20:ℝ)) v (U v)) →
      ShiftOuterStep c (d^(3/20:ℝ)) U (d^(-N))
        (ShiftOuterFilling c C C d 0 θ' α β) (ShiftOuterFilling c (2*C) C d 0 θ α β) := by
  let p := 1-(θ+θ')/2
  let q := (p+(1-θ))/2
  have hp : 0 < p := by dsimp only [p]; linarith only [hθ,hGap,hθ']
  have hpq : p < q := by dsimp only [p,q]; linarith only [hGap]
  have hIn : 1-θ' < p := by dsimp only [p]; linarith only [hGap]
  have hOut : q < 1-θ := by dsimp only [p,q]; linarith only [hGap]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hC₀ := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop (1:ℝ), probePiece_active_tail (c := c) z hp hpq hN,
    shell_impulse_eventual_rpow_le (A := c.mass) (B := 1) hIn zero_lt_one,
    shell_impulse_eventual_rpow_le (A := 1) (B := c.mass) hOut hm,
    shell_impulse_eventual_rpow_le (A := 1) (B := (2*C)⁻¹) (p := 1-θ') (q := 1)
      (by linarith only [hθ,hGap]) (by positivity)]
    with d hd hTail hInput hOutput hSmall
  simp only [one_mul, Real.rpow_one] at hInput hOutput hSmall
  have hLow : d/(2*C)+d^(1-θ') ≤ d/C := by
    have hSplit : d/(2*C)+d/(2*C) = d/C := by
      field_simp
      norm_num
    rw [← hSplit]
    exact add_le_add le_rfl (by simpa only [div_eq_mul_inv,mul_comm] using hSmall)
  have hHigh : C*d+d^(1-θ) ≤ (2*C)*d := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hd (show 1-θ ≤ 1 by linarith only [hθ])
    rw [Real.rpow_one] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hd)
    linarith only [h₁,h₂]
  intro a H hH α β f U hLocal hTT v hv
  let I : Set ℝ := Icc (d^(-α)/C) (C*d^(-β))
  let V := (probeBand c C d α β)ᶜ
  have hI : MeasurableSet I := measurableSet_Icc
  have hV : MeasurableSet V := (probeBand_measurable c C d α β).compl
  let E := impulseOutsideEnergy completedSectors c hI
  let X := impulseOutsideEnergy completedSectors c hI.compl
  let D := Icc (c.mass*(d/(2*C))) (c.mass*(C*d))
  let P := X.P D
  let Q := E.P (Iic (c.mass*d^(1-θ)))
  let w := U v
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  have hLocalU (g : Amp) (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0)
      (u : completedHilbert.E) : U (completedSectors.displacement g u) =
        completedSectors.displacement g (U u) := by
    simpa only [one_smul] using hLocal 1 g hg hgV u
  have hCutIn : E.P (Iic (d^p)) v = v := by
    have hMaskIn := shell_impulse_outside_mask (c := c) (x := base c) completedSectors hF hI
      (measurableSet_Iic (a := d^p)) v
    apply (shell_impulse_mask_fixed (c := c) (x := base c) completedSectors hF (E.P (Iic (d^p))) _ v hMaskIn).mpr
    intro n
    exact (hv n).mono fun _ hk σ hn =>
      (mul_le_mul_of_nonneg_left (hk σ hn).2 hm.le).trans hInput
  have hLeak := hTail a hH hV hLocalU v hCutIn
  have hError : ‖w-Q w‖ ≤ d^(-N)*‖v‖ := by
    change ‖w-E.P (Iic (c.mass*d^(1-θ))) w‖ ≤ _
    rw [shell_impulse_projection_error E measurableSet_Iic, compl_Iic]
    exact (shell_impulse_projection_mono E measurableSet_Ioi measurableSet_Ioi
      (Ioi_subset_Ioi hOutput) w).trans hLeak
  have hD : MeasurableSet D := measurableSet_Icc
  have hInside : Supported (base c) v (fun _ k _ => c.mass*(responseBandSums c Iᶜ k).1 ∈ D) := by
    intro n
    refine (hv n).mono fun k hk σ hn => ?_
    obtain ⟨hTot,hOutside⟩ := hk σ hn
    have hLo : d/C ≤ Body.energy c k := by simpa only [sub_zero, Real.rpow_one] using hTot.1
    have hHi : Body.energy c k ≤ C*d := by simpa only [add_zero, Real.rpow_one] using hTot.2
    have hBalance := shell_impulse_energy_partition c I k
    have hNonneg := shell_impulse_band_nonneg c I k
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hLo,hOutside,hBalance,hLow]) hm.le,
      mul_le_mul_of_nonneg_left (by linarith only [hHi,hBalance,hNonneg]) hm.le⟩
  have hInsideFix : P v = v := (shell_impulse_mask_fixed (c := c) (x := base c) completedSectors hF P _ v
    (shell_impulse_outside_mask (c := c) (x := base c) completedSectors hF hI.compl hD v)).mpr hInside
  have hWeight := impulseActiveWeight_measurable c.hbar (impulseOutside_measurable c hI.compl)
  have hZero : ∀ k ∈ V, impulseActiveWeight c.hbar {k | frequency c k ∉ Iᶜ} k = 0 := by
    intro k hk
    exact indicator_of_notMem (show k ∉ {k | frequency c k ∉ Iᶜ} from fun h => h hk) _
  have hComm : P w = U (P v) := by
    simpa only [P,w,U,X,impulseOutsideEnergy,impulseActiveEnergy,impulseActiveObservable,one_smul]
      using hLocal.project hV hWeight hZero 1 hD v
  have hInsideW := (shell_impulse_mask_fixed (c := c) (x := base c) completedSectors hF P _ w
    (shell_impulse_outside_mask (c := c) (x := base c) completedSectors hF hI.compl hD w)).mp
      (hComm.trans (congrArg U hInsideFix))
  have hMask := shell_impulse_outside_mask (c := c) (x := base c) completedSectors hF hI
    (measurableSet_Iic (a := c.mass*d^(1-θ))) w
  have hKeep := shell_impulse_mask_support (x := base c) Q _ w hMask hInsideW
  refine ⟨Q w, (impulseOutside_projection_contract completedSectors c hI measurableSet_Iic w).trans_eq
    (U.norm_map v), hError, ?_, ?_⟩
  · intro n
    refine (hKeep n).mono fun k hk σ hn => ?_
    obtain ⟨hIn,hOut⟩ := hk σ hn
    have hBalance := shell_impulse_energy_partition c I k
    have hNonneg := shell_impulse_band_nonneg c I k
    have hLo := (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hIn).1
    have hHi := (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hIn).2
    have hCap := (mul_le_mul_iff_right₀ hm).mp (mem_Iic.mp hOut)
    have hLo' : d/(2*C) ≤ Body.energy c k := by linarith only [hLo,hNonneg,hBalance]
    have hHi' : Body.energy c k ≤ (2*C)*d := by linarith only [hHi,hCap,hBalance,hHigh]
    exact ⟨⟨by simpa only [sub_zero,Real.rpow_one] using hLo',
      by simpa only [add_zero,Real.rpow_one] using hHi'⟩,hCap⟩
  · intro J hJ hAbove p hp
    have hBoth := shell_impulse_mask_support (x := base c) Q _ w hMask (hTT v hJ hAbove p hp)
    exact fun n => (hBoth n).mono fun _ hk σ hn => (hk σ hn).1

end QG.Scalar.Dynamics.Radiation
