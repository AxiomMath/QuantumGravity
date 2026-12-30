import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFactor
import QG.Scalar.Fields.Newton.Profiles.NewtonColourActive

/-! The full masked broad shell agrees with its reference compression. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- The active mask places the input in the count projection killing the defect. -/
theorem broad_mask_uncut (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ i, r j^(2/3 : ℝ) ≤ r (Z.window.d+i) →
      ∀ {D : ℝ} (hD : 0 ≤ D),
        Z.window.datedShell completedSectors (Y.U D) i * Y.mask j i =
          broadReference cube Z.window hD i * Y.mask j i := by
  filter_upwards [Y.profiles.active Z.scheduled hδ ha] with j hActive i hi D hD
  let w := Z.window
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let t := occupation s (w.J i)
  let P := ((relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
    (wickVertexDyadic_annulus_measurable _ _)).spectral completedSectors).P (Iio ((t : ℝ)+1))
  let S := w.datedShell completedSectors (Y.U D) i
  let T := broadReference cube w hD i
  have hMask : P * Y.mask j i = Y.mask j i := hActive i hi
  have hEqual (m : ℕ) (hm : (m : ℝ) < (t : ℝ)) :
      w.F i m = idealColourCutReferenceProfile w D i m := by
    have hm' : m < t := Nat.cast_lt.mp hm
    have hOne : w.F i m = 1 := by
      rw [Z.scheduled.value]
      exact (occupation_spec c ((Nat.zero_le m).trans_lt hm') m).2.1 hm'.le
    have hRef : m ≤ idealColourCutReferenceCap w D i :=
      hm'.le.trans (le_max_right _ _)
    rw [hOne, idealColourCutReferenceProfile, ite_eq_left hRef]
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  have hDefect : (S - T) * P = 0 :=
    (wickVertexDyadic_projectedWindowDefect cube c (ramp c) (profile c) hs hℓ
      (w.I i) (w.meets i) completedSectors (w.cap i) (idealColourCutReferenceCap w D i)
      (w.F i) (idealColourCutReferenceProfile w D i)
      (w.bounded i) (idealColourCut_reference_bounded w D i)
      (w.cutoff i) (idealColourCut_reference_cutoff w D i)
      hEqual D (w.C₁/s) (w.C₂/s^2) (Y.U D i) (broadReferenceRow cube w hD i)
      (Y.windows D hD i) (broad_reference_row cube w hD i)).1
  change S * Y.mask j i = T * Y.mask j i
  apply sub_eq_zero.mp
  rw [← sub_mul, ← hMask, ← mul_assoc, hDefect, zero_mul]

/-- The carrier and the two smooth profiles give the full reference sandwich. -/
theorem broad_factor_uncut (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ i, r j^(2/3 : ℝ) ≤ r (Z.window.d+i) →
      ∀ {D : ℝ} (hD : 0 ≤ D), D ≤ c.mass * (r (Z.window.d+i))^2 →
      ∀ (P : Op completedHilbert),
        (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
          ((newtonColourExclusion c W₀ Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      let H := newtonGlobalSmooth c δ a (r j) (r (Z.window.d+i)) (Z.window.J i)
      let S := Z.window.datedShell completedSectors (Y.U D) i
      Y.mask j i * S * Y.mask j i = P * H * broadReference cube Z.window hD i * H * P := by
  filter_upwards [broad_mask_uncut Y hδ ha] with j hUncut i hi D hD hDs P wave H S
  let T := broadReference cube Z.window hD i
  let B := Y.mask j i
  let E := (base c).F.energy
  let Q : Op completedHilbert := E.P (Iic D)
  have hShell : Q * S * Q = S := Y.windows.project hD i
  have hRef : Q * T * Q = T := by
    rw [mul_assoc]
    exact idealColourCut_reference_compatibility cube (ramp c) (profile c) Z.window
      completedSectors i le_rfl (broadReferenceRow cube Z.window hD i)
      (broadReferenceRow cube Z.window hD i)
      (broad_reference_row cube Z.window hD i) (broad_reference_row cube Z.window hD i)
  have hQ : Q * Q = Q := by
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hB : Commute B Q := (Y.masks j i).energy measurableSet_Iic
  have hH : Commute H Q :=
    (newton_global_smooth_mask c δ a (r j) (r (Z.window.d+i)) (Z.window.J i)).energy
      measurableSet_Iic
  obtain ⟨P₀, hP₀, wave₀⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W₀ Ec (r j)) (newtonColourExclusion_isometry c W₀ Ec (r j))
  have hP_eq : P = P₀ := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [wave n v, wave₀ n v] with k h₁ h₂
    exact h₁.trans h₂.symm
  have hP : Commute P Q := hP_eq.symm ▸ hP₀.energy measurableSet_Iic
  have hOnCut (v : completedHilbert.E) : B (Q v) = P (H (Q v)) ∧ B (Q v) = H (P (Q v)) := by
    have hv : boundedEnergy (base c) D (Q v) := by
      change (Q * Q) v = Q v
      rw [hQ]
    exact broad_factor Y j i P wave (boundedEnergy_mono hDs hv)
  have hLeft : B * Q = P * H * Q :=
    ContinuousLinearMap.ext fun v => (hOnCut v).1
  have hRight : Q * B = Q * (H * P) := calc
    Q * B = B * Q := hB.eq.symm
    _ = H * P * Q := ContinuousLinearMap.ext fun v => (hOnCut v).2
    _ = Q * (H * P) := by
      rw [mul_assoc H P Q, hP.eq, ← mul_assoc H Q P, hH.eq, mul_assoc]
  have hCutUncut : S * (Q * B) = T * (Q * B) := by
    have hEq : S * B = T * B := hUncut i hi hD
    rw [← hB.eq, ← mul_assoc S, ← mul_assoc T, hEq]
  calc
    B * S * B = B * Q * (S * (Q * B)) := by
      conv_lhs => rw [← hShell]
      simp only [mul_assoc]
    _ = B * Q * (T * (Q * B)) := by rw [hCutUncut]
    _ = (P * H) * (Q * T * Q) * (H * P) := by
      rw [hLeft, hRight]
      simp only [mul_assoc]
    _ = P * H * T * H * P := by
      rw [hRef, mul_assoc (P * H * T)]

end QG.Scalar.Dynamics.Radiation
