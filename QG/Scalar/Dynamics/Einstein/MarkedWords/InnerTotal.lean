import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedRotation
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardColour
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows

/-! Total-energy tails of the signed registered inner rotation. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private impulseActiveObservable impulseActiveWeight from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs
open private square_decay from QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem inner_total_event (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    (v : completedHilbert.E) :
    let hAll := (MeasurableSet.univ (α := ℝ)).preimage continuous_norm.measurable
    (impulseActiveEnergy completedSectors c.hbar hAll).P I v = (base c).F.energy.P I v := by
  intro hAll
  apply completedSectors.ext
  intro n
  filter_upwards [(impulseActiveObservable c.hbar hAll).spectral_event completedSectors I hI n v,
    energy_wave (base c) hI n v] with k hActive hTotal
  have hLabel : (impulseActiveObservable c.hbar hAll).value n k = (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    change (∑ j, impulseActiveWeight c.hbar {q : Space3 | ‖q‖ ∈ (univ : Set ℝ)} (k j)) = _
    simp only [impulseActiveWeight, mem_ofPred_eq, mem_univ, indicator_of_mem]
  rw [hLabel] at hActive
  exact hActive.trans hTotal.symm

/-- Both signs of the registered inner rotation have rapid Hilbert tails beyond
a constant multiple of the input's ordinary energy ceiling. -/
theorem inner_total_tail {c : Constants} {n j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily n} (Z : Choice c cube 25 ε j₀ W) (s : Bool) :
    let U := if s then Z.inner.map else Z.inner.map.symm
    ∀ A ≥ (1 : ℝ), ∃ B ≥ A, ∀ N ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ v, ShiftCap c (A*d) v → ‖(base c).F.energy.P (Ioi (B*d)) (U v)‖ ≤ d^(-N)*‖v‖ := by
  intro U
  obtain ⟨X, Y, V, hX, hY, hV, hRot⟩ := Z.rotation
  obtain ⟨θ, hθ, q, hq, hExp⟩ := sharp_colour_whole_band_exp cube (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 Z.window Z.start
    (fun j => (Z.scheduled.cap j).le) completedSectors X Y V hX hY hV
  let E : Spectrum completedHilbert := (base c).F.energy
  have hMove (i : Fin 2) (t : ℝ) (ht : |t| ≤ 1) : SquareMotion E (V i t) := by
    intro A hA
    obtain ⟨B, hB, hDecay⟩ := square_decay (a := A) hθ hq
    refine ⟨B, hB, fun N _ => ?_⟩
    filter_upwards [hDecay N, eventually_gt_atTop (0 : ℝ)] with d hd hd₀ v hv
    have hAll := hExp i t ht univ MeasurableSet.univ (fun _ _ => Or.inl (fun _ _ => mem_univ _))
    have hPos : 0 ≤ B*d^(17/20 : ℝ) :=
      mul_nonneg ((zero_le_one.trans hA).trans hB) (Real.rpow_nonneg hd₀.le _)
    have hvAll := (inner_total_event c measurableSet_Iic v).trans hv
    have hTail := hAll _ _ hPos v hvAll
    rw [inner_total_event c measurableSet_Ioi] at hTail
    exact hTail.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
  have hInv (i : Fin 2) := splitting_timeOne_inverse cube (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 Z.window Z.start
    completedSectors i (X i) (Y i) (V i) (hX i) (hY i) (hV i)
  have hForward : SquareMotion E Z.inner.map := by
    rw [hRot]
    exact (hMove 0 1 (by norm_num)).trans (hMove 1 1 (by norm_num))
  have hBackward : SquareMotion E Z.inner.map.symm := by
    have hReverse : (Z.inner.map : Unitary completedHilbert completedHilbert).symm =
        (V 1 (-1)).trans (V 0 (-1)) := by
      calc
        _ = ((V 0 1).trans (V 1 1)).symm :=
          congrArg (fun M : Unitary completedHilbert completedHilbert => M.symm) hRot
        _ = _ := by rw [LinearIsometryEquiv.symm_trans, hInv, hInv]
    exact hReverse.symm ▸ (hMove 1 (-1) (by norm_num)).trans (hMove 0 (-1) (by norm_num))
  have hMotion : SquareMotion E U := by
    cases s
    · exact hBackward
    · exact hForward
  intro A hA
  obtain ⟨B, hB, hRate⟩ := hMotion A hA
  refine ⟨B, hB, fun N hN => ?_⟩
  have hScale := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20/17)).eventually
    (hRate (N*(17/20)) (mul_nonneg hN (by norm_num)))
  filter_upwards [hScale, eventually_gt_atTop (0 : ℝ)] with d hd hd₀
  have hd' : (d^(20/17 : ℝ))^(17/20 : ℝ) = d := by
    rw [← Real.rpow_mul hd₀.le, show (20/17 : ℝ)*(17/20) = 1 by norm_num, Real.rpow_one]
  have hN' : (d^(20/17 : ℝ))^(-(N*(17/20)) : ℝ) = d^(-N) := by
    rw [← Real.rpow_mul hd₀.le, show (20/17 : ℝ)*(-(N*(17/20))) = -N by ring]
  change (∀ v, E.P (Iic (A*(d^(20/17 : ℝ))^(17/20 : ℝ))) v = v →
    ‖E.P (Ioi (B*(d^(20/17 : ℝ))^(17/20 : ℝ))) (U v)‖ ≤
      (d^(20/17 : ℝ))^(-(N*(17/20)) : ℝ)*‖v‖) at hd
  rwa [hd', hN'] at hd

end QG.Scalar.Dynamics.Radiation
