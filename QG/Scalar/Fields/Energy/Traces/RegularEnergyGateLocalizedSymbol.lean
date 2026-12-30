import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledCollar
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLabels

/-! Construction of the compact differentiable extension used for the full gate. -/

noncomputable section

open Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol

private theorem regularEnergyGate_compact_auxiliary_prices {s : Schedule} {j : ℕ}
    (S : Stage s j) {V : Set (Coeff S)} (hV : IsCompact V) (a : ℝ) (k : ℕ) :
    ∃ H ≥ (0 : ℝ), ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧
      (∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ thickening (4 * a) V,
        ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ H ^ n) ∧
      (∀ n ≤ k, ∀ p ∈ thickening (4 * a) V,
        ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) := by
  classical
  let K := cthickening (4 * a) V
  have hK : IsCompact K := hV.cthickening
  have hA (n : ℕ) : ∃ D : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ D := by
    obtain ⟨D, hD⟩ := hK.bddAbove_image
      (((aperture_contDiff S n).1.continuous_iteratedFDeriv le_rfl).norm.continuousOn)
    exact ⟨D, fun p hp => hD (mem_image_of_mem _ hp)⟩
  have hB (n : ℕ) :
      ∃ D : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ D := by
    obtain ⟨D, hD⟩ := hK.bddAbove_image
      (((regularHeatNativeMultiplier_contDiff S n).continuous_iteratedFDeriv le_rfl).norm.continuousOn)
    exact ⟨D, fun p hp => hD (mem_image_of_mem _ hp)⟩
  choose A hA using hA
  choose B hB using hB
  let H := 1 + ∑ n ∈ Finset.range (k+1), max 0 (A n)
  have hH : 1 ≤ H :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => le_max_left _ _)
  refine ⟨H, zero_le_one.trans hH, fun n => max 0 (B n), fun n => le_max_left _ _, ?_, ?_⟩
  · intro n h₁ hk p hp
    have hSum : max 0 (A n) ≤ ∑ m ∈ Finset.range (k+1), max 0 (A m) :=
      Finset.single_le_sum (fun m _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (hA n p (thickening_subset_cthickening _ _ hp)).trans
      ((le_max_right _ _).trans (hSum.trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hH (by omega)))))
  · intro n _ p hp
    exact (hB n p (thickening_subset_cthickening _ _ hp)).trans (le_max_right _ _)

/-- Extend the glued selected action on the closed projected collar with
the literal probe cutoff. Compactness pays the local derivatives needed
for the extension. Its launch value and slope use the separate physical
energy prices, which do not involve the radius of the label set. -/
theorem regularEnergyGate_compact_native_symbol
    {s : Schedule} {j : ℕ} (S : Stage s j) (F : Amp → ℝ)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a d lower : ℝ} (ha : 0 < a) (hd : 0 < d) (hl : 0 < lower)
    (k : ℕ) (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) :
    let V := closure (projectCoefficients S '' {w ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    let E := regularEnergyNativeFree S
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    let I := thickening (4 * a) V
    ContDiffOn ℝ k (fun p : Coeff S => F (amplitude S p) - E (amplitude S p)) I →
    (∀ p ∈ cthickening (4 * a) V, lower ≤ aperture S p) →
    (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n
      (fun p : Coeff S => F (amplitude S p) - E (amplitude S p)) p‖ ≤ P n) →
    ∃ B : MeshSpace S.modes → ℝ, ContDiff ℝ k B ∧ HasCompactSupport B ∧
      (∀ w ∈ cthickening d U, projectCoefficients S w ∈ cthickening a V →
        B w = Q (amplitude S (projectCoefficients S w))) ∧
      (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) := by
  intro V E Q I hG hFloor hPrice
  have hV : IsCompact V := by
    have hImage := hU.image (projectCoefficients_contDiff S 0).continuous
    exact hImage.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono fun _ hw => hw.1) hImage.isClosed)
  obtain ⟨H, hH, M, hM, hAp, hMul⟩ := regularEnergyGate_compact_auxiliary_prices S hV a k
  obtain ⟨B, hB, hSupport, _, _, hZero, _, hAgree⟩ :=
    regularEnergyPreparedScalar_scheduled_symbol S F hU ha hd hl hH k M P hM hP hG
      (fun p hp => hFloor p (thickening_subset_cthickening _ _ hp)) hAp hPrice hMul
  exact ⟨B, hB, hSupport, hAgree, hZero⟩

end QG.Scalar.Fields
