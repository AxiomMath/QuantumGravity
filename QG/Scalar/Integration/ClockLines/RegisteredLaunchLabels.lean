import QG.Scalar.Integration.Placement.RegisteredClockLaunch
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice

/-! The launch occupation bound controls the full translated native label germ. -/

noncomputable section

open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open QG.Scalar.Geometry NativeAntiWickCoherent
open NativeFractionFit (launchCentres nativePlane)
open NativePlaneLocality (amplitude_native)
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

set_option autoImplicit false

variable {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
  {P : FittedPath s a} {V : RegisteredFractionInstallation a s}

/-- The perturbation ball may depend on the directions, centre and dyad.
Its label bound is uniform over all translations and uses the original
centre occupation cap. -/
theorem RegisteredFractionLaunch.labelBound (L : RegisteredFractionLaunch P V) :
    ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) →
      ∀ᶠ R in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
        ∃ b > (0 : ℝ), ∀ p ∈ closedBall (0 : Fin n → ℝ) b, ∀ u : Space3,
          let z := DS.translate u (nativePlane R j y v p)
          ‖label (V.stage j).modes z‖ ≤ L.K j + 2 := by
  intro n v hv
  have hFloor : ∀ᶠ R in atTop, ∀ j, active R j → s.floor ≤ j :=
    eventually_active_stage_of_eventually
      ((eventually_ge_atTop s.floor).mono fun _ hj _ _ => hj)
  filter_upwards [L.caps, hFloor, eventually_gt_atTop (0 : ℝ)] with R hCaps hFloorR hR y hy j hj
  obtain ⟨_, hyA, _, hRooms⟩ := hCaps y hy
  have hCount := (hRooms j (hFloorR j hj) (Or.inl hj)).2
  have hRatio : 0 < R / r j := div_pos hR (by unfold r; positivity)
  have hNative : Amplitude (native R j y) := amplitude_native hR j hyA
  have hNormSq : normAmp (native R j y) ^ 2 ≤ L.K j := by
    rw [native, normAmp_smul_real (dilate_valid hRatio hyA) hRatio.le, normAmp_dilate hRatio,
      mul_pow]
    exact hCount
  have hCentre (u : Space3) : ‖label (V.stage j).modes (DS.translate u (native R j y))‖ ≤ L.K j + 1 :=
    (label_norm_le _ (amplitude_translated hNative u)).trans
      ((normAmp_translate_exact _ u).trans_le (by
        nlinarith only [hNormSq, sq_nonneg (normAmp (native R j y) - 1), L.countNonneg j]))
  let C := (R / r j) * ∑ i, normAmp (v i)
  have hC : 0 ≤ C := mul_nonneg hRatio.le
    (Finset.sum_nonneg fun i _ => by rw [← ampLp_norm (hv i).1]; exact norm_nonneg _)
  have hC' : 0 < 1 + C := add_pos_of_pos_of_nonneg zero_lt_one hC
  refine ⟨1 / (1 + C), div_pos zero_lt_one hC', ?_⟩
  intro p hp u
  obtain ⟨T, hT, hAffine⟩ := native_label_linear_norm_le (V.stage j).modes hR j hyA
    (fun i => (hv i).1) u
  have hShift : ‖T p‖ ≤ 1 := calc
    _ ≤ ‖T‖ * ‖p‖ := T.le_opNorm p
    _ ≤ (1 + C) * (1 / (1 + C)) :=
      mul_le_mul (hT.trans (le_add_of_nonneg_left zero_le_one))
        (mem_closedBall_zero_iff.mp hp) (norm_nonneg _) hC'.le
    _ = 1 := mul_div_cancel₀ _ hC'.ne'
  change ‖label (V.stage j).modes (DS.translate u (NativePlaneLocality.nativePlane R j y v p))‖ ≤ _
  rw [hAffine p]
  exact (norm_add_le _ _).trans ((add_le_add (hCentre u) hShift).trans_eq (by ring))

end QG.Scalar.Integration
