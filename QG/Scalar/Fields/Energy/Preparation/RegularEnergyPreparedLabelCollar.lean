import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshReference
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
import QG.Scalar.Fields.Energy.Preparation.RegularFractionScheduledCollar

/-! Full Fourier preparation on the same labels as the paid fraction collar. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture NativeAntiWickCoherent
  NativeMeshInputSymbol
open ScalarModel.BH (Schedule units r active)
open QG.Canonical.ClockMargins (referencePath)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private fixedAnnulusRate_nonneg regularEnergyPrepared_native_reference_norm taperedDilatedEnergy_energy_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The original collar coefficient displacement costs only an inverse
bandwidth in full Fourier energy, including all Cartesian tensor slots.
Adding the literal fitted and reference projection errors yields a chart
on the same physical prepared amplitude. -/
theorem regularEnergyPrepared_recentered_of_label_collar
    {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a)
    {j : ℕ} (S : Stage s j) (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hhi : lo ≤ hi)
    {R t : ℝ} (hActive : active R j) (i f : Bool) (x : Space3)
    (p : Coeff S) {σ η M₆ M₇ ε : ℝ}
    (hWidth : s.band j ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) ≤ 1) :
    let A := (a.ref i).evolution
    let τ := A.launch 8 + t
    let L := R / r j
    let u := DS.translate x (native R j (regularHeatScheduledPath (referencePath a) P.z f i R t))
    let w := DS.translate x (native R j (referencePath a i t))
    let q := projectCoefficients S (label S.modes u)
    let v := amplitude S p
    let E := (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) + regularEnergyNativeReferenceRate) /
      s.band j + η
    let N := 2 * 4 ^ (6 : ℕ) * M₆
    dist p q ≤ 6 * σ →
    X 6 (toEnergy units (S.project u - S.project w)) →
    xNorm 6 (toEnergy units (S.project u - S.project w)) ≤ η →
    X 6 (toEnergy units (S.project w - w)) →
    xNorm 6 (toEnergy units (S.project w - w)) ≤ regularEnergyNativeReferenceRate / s.band j →
    xNorm 6 (A.y τ) ≤ M₆ → xNorm 7 (A.y τ) ≤ M₇ →
    (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 * (E + 2 * N)) * E +
      (2 * 4 ^ (6 : ℕ)) * ((2 / s.band j) * (2 * 4 ^ (7 : ℕ) * M₇)) < ε →
    L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 ∧
      xNorm 6 (DS.translate (-(L⁻¹ • x))
        (dilatedEnergy L⁻¹ (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) v)) -
        A.y τ) < ε ∧
      normAmp (toEnergy units (weightedAmp v fun k => S.taper ‖k‖)) ≤ 2 * (E + N) := by
  intro A τ L u w q v E N hp hU hU' hW hW' h₆ h₇ hBudget
  have hq : amplitude S q = S.project u := rfl
  obtain ⟨hP, hP'⟩ := nativeStage_coefficient_energy_le (m := 6) S hModes p q
  rw [hq] at hP hP'
  let b := s.band j
  have hb : 0 < b := (s.slow s.band (by simp)).2.2 j
  let C := 3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSmall : (S.modes.d : ℝ) * dist p q ≤ 1 / b ^ (8 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hb 8)).2
    calc
      ((S.modes.d : ℝ) * dist p q) * b ^ (8 : ℕ) ≤
          ((S.modes.d : ℝ) * (6 * σ)) * b ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (pow_nonneg hb.le _)
      _ = b ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) := by ring
      _ ≤ 1 := hWidth
  have hP'' : xNorm 6 (toEnergy units (v - S.project u)) ≤ C / b := by
    refine hP'.trans ((mul_le_mul_of_nonneg_left hSmall (mul_nonneg hC (pow_nonneg hb.le 7))).trans_eq ?_)
    field_simp
  have hSplit : toEnergy units (v - w) =
      (toEnergy units (v - S.project u) + toEnergy units (S.project u - S.project w)) +
        toEnergy units (S.project w - w) := by
    funext k c
    simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub]
    abel
  have hX : X 6 (toEnergy units (v - w)) := hSplit ▸ x_add (x_add hP hU) hW
  have hE : xNorm 6 (toEnergy units (v - w)) ≤ E := by
    rw [hSplit]
    refine (xNorm_add_le (x_add hP hU) hW).trans ?_
    refine (add_le_add ((xNorm_add_le hP hU).trans (add_le_add hP'' hU')) hW').trans_eq ?_
    dsimp only [C, E, b]
    rw [add_div]
    ring
  have hE₀ := (xNorm_nonneg _ _).trans hE
  have hRate := fixedAnnulusRate_nonneg D 6
  have hReal : L ∈ Icc (1 / 4 : ℝ) 4 := active_ratio R j hActive
  have hInv : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    have hL := (by norm_num : 0 < (1 : ℝ)/4).trans_le hReal.1
    refine ⟨?_, ?_⟩
    · rw [← one_div L]
      apply (le_div_iff₀ hL).2
      linarith only [hReal.2]
    · apply (inv_le_iff_one_le_mul₀ hL).2
      linarith only [hReal.1]
  have hEnergyPrice : normAmp (toEnergy units (weightedAmp v fun k => S.taper ‖k‖)) ≤ 2 * (E + N) := by
    obtain ⟨_, hSmooth, hRef⟩ := regularEnergyPrepared_native_reference_norm A τ R j hActive x
    have hSum : toEnergy units (v - w) + toEnergy units w = toEnergy units v := by
      funext k i
      simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub, sub_add_cancel]
    have hEnergy : X 6 (toEnergy units v) := hSum ▸ x_add hX (hSmooth 6)
    have hNorm : xNorm 6 (toEnergy units v) ≤ E + N := by
      rw [← hSum]
      exact (xNorm_add_le hX (hSmooth 6)).trans
        (add_le_add hE ((hRef 6).trans (mul_le_mul_of_nonneg_left h₆ (by norm_num))))
    have hTaper := (taperedDilatedEnergy_energy_le S (L := 1) (by norm_num)
      (lower_X (show (0 : ℕ) ≤ 6 by decide) hEnergy).1).2
    have hOne : taperedDilatedEnergy S 1 v = toEnergy units (weightedAmp v fun k => S.taper ‖k‖) := by
      funext k i
      simp [taperedDilatedEnergy, dilatedEnergy]
    rw [hOne, xNorm_zero_eq_normAmp, pow_zero, mul_one] at hTaper
    exact hTaper.trans (mul_le_mul_of_nonneg_left
      (((lower_X (show (0 : ℕ) ≤ 6 by decide) hEnergy).2).trans hNorm) (by norm_num))
  refine ⟨hInv, regularEnergyPrepared_native_recentered_energy_margin A τ R hActive S D
    hlo hhi x (amplitude_valid S p) hX hE (?_ : _ < ε), hEnergyPrice⟩
  refine lt_of_le_of_lt ?_ hBudget
  have h₆' : 2 * (2 * 4 ^ (6 : ℕ) * xNorm 6 (A.y τ)) ≤ 2 * N :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ (by norm_num)) (by norm_num)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₆') hRate)) hE₀
  · have hb' : 0 ≤ 2 / s.band j := div_nonneg (by norm_num) hb.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₇ (by norm_num)) hb') (by norm_num)

end QG.Scalar.Fields
