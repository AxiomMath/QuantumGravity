import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePlane
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! Far dated shells agree with the reference throughout the compressed energy window. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- On the far dyads the compressed energy lies below the occupation
floor, so the actual shell equals the reference without a count mask. -/
theorem broad_far_uncut (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ i, l^(102/100 : ℝ) ≤ r (Z.window.d+i) →
      ∀ {D : ℝ} (hD : 0 ≤ D), D ≤ 2*l^(201/200 : ℝ) →
        Z.window.datedShell completedSectors (Y.U D) i = broadReference cube Z.window hD i := by
  obtain ⟨jmin, hFloor⟩ := eventually_atTop.mp (newton_profile_plane_floor c (A := 1) one_pos)
  obtain ⟨smin, hLog⟩ := eventually_atTop.mp
    (broad_radius_log_power 32 (a := 1) (by norm_num : (0 : ℝ) < 1/100) one_pos)
  have hRadius := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 102/100)
  have hStage : Tendsto (fun l : ℝ => (W₀.stage (l^(102/100 : ℝ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W₀.unbounded.comp hRadius)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hRadius.eventually_ge_atTop smin,
    hStage.eventually_ge_atTop jmin] with l hl hLarge hStageLarge
  intro i hi D hD hDMax
  let w := Z.window
  let s := r (w.d+i)
  let L := l^(201/200 : ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hL : 1 ≤ L := Real.one_le_rpow hl (by norm_num)
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hj : jmin ≤ w.J i := calc
    _ ≤ (W₀.stage (l^(102/100 : ℝ)) : ℝ) := hStageLarge
    _ ≤ (W₀.stage s : ℝ) := Nat.cast_le.mpr (W₀.increasing hi)
    _ = _ := (Z.scheduled.index i).symm
  have hStageBound : w.J i ≤ 1 + Real.log (1+s) := (w.stage i).2
  have hStagePow : (w.J i)^32 ≤ s^(1/100 : ℝ) := calc
    _ ≤ (2 + Real.log (1+s))^32 :=
      pow_le_pow_left₀ (by linarith only [(w.stage i).1]) (hStageBound.trans (by linarith)) _
    _ ≤ _ := by simpa only [one_mul] using hLog s (hLarge.trans hi)
  have hScale : L ≤ s^(99/100 : ℝ) := calc
    _ ≤ l^((102/100)*(99/100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(102/100 : ℝ))^(99/100 : ℝ) := Real.rpow_mul hl₀.le _ _
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hi (by norm_num)
  have hCost : L * (w.J i)^32 ≤ s := calc
    _ ≤ s^(99/100 : ℝ) * s^(1/100 : ℝ) :=
      mul_le_mul hScale hStagePow (pow_nonneg (by linarith only [(w.stage i).1]) _)
        (Real.rpow_nonneg hs.le _)
    _ = s := by rw [← Real.rpow_add hs]; norm_num
  have hBelow : D < idealColourCutEdge w i * ((idealColourCutCount w i : ℝ) + 1) :=
    hDMax.trans_lt (hFloor (w.J i) hj L hL L
      ⟨zero_le_one.trans hL, by rw [one_mul]⟩ s hCost)
  have hOne (n k : ℕ) (hk : (k : ℝ) < idealColourCutCount w n) : w.F n k = 1 := by
    have hk' : k < idealColourCutCount w n := Nat.cast_lt.mp hk
    rw [Z.scheduled.value]
    exact (occupation_spec c ((Nat.zero_le k).trans_lt hk') k).2.1 hk'.le
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P (Iio (idealColourCutEdge w i * ((idealColourCutCount w i : ℝ) + 1)))
  let Q := E.P (Iic D)
  let S := w.datedShell completedSectors (Y.U D) i
  let T := broadReference cube w hD i
  have hDefect : (S - T) * P = 0 :=
    (idealColourCut_shell_floors cube (ramp c) (profile c) w completedSectors hOne
      D i (Y.U D i) (broadReferenceRow cube w hD i)
      (Y.windows D hD i) (broad_reference_row cube w hD i)).1
  have hPQ : P * Q = Q := by
    have hSub : Iic D ⊆ Iio (idealColourCutEdge w i * ((idealColourCutCount w i : ℝ) + 1)) :=
      fun _ hx => (mem_Iic.mp hx).trans_lt hBelow
    change E.P (Iio _) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic, inter_eq_right.mpr hSub]
  have hOnEnergy : (S - T) * Q = 0 := by
    rw [← hPQ, ← mul_assoc, hDefect, zero_mul]
  have hRight : S * Q = T * Q := sub_eq_zero.mp (by simpa only [sub_mul] using hOnEnergy)
  have hShell : Q * S * Q = S := Y.windows.project hD i
  have hRef : Q * T * Q = T := by
    rw [mul_assoc]
    exact idealColourCut_reference_compatibility cube (ramp c) (profile c) w
      completedSectors i le_rfl (broadReferenceRow cube w hD i)
      (broadReferenceRow cube w hD i)
      (broad_reference_row cube w hD i) (broad_reference_row cube w hD i)
  calc
    S = Q * S * Q := hShell.symm
    _ = Q * T * Q := by rw [mul_assoc, hRight, ← mul_assoc]
    _ = T := hRef

end QG.Scalar.Dynamics.Radiation
