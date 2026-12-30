import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalPair
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage

/-! The regular correction built on the same physical wide pair as the fitted energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeCountPair NativeFractionPairOperator NativeTranslatedPairFit
open PhysicalCorrectionInstallation PhysicalCorrectionSeed PhysicalCorrectionVectorCoherent
open PhysicalCorrectionCappedRemoval PhysicalCorrectionLabelProduct PhysicalEnergyWindow
open NativeAntiWickCoherent (MeshSpace)
open private physical_fit_length_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal
open private native_pair_probe_norm_price_nonneg from
  QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice
open private regularPairing_diagonal_window from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindows
open private nativeCollar_sqrt_subpower from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarGrowth
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

private theorem physicalWidePair_normalized_square_sum {H : Hilbert} (F : Sectors H)
    (c : Constants) {s : Schedule} {j : ℕ} (S : Stage s j) (wide : Plateau)
    {lower : ℝ} (hlower : 0 < lower)
    (hSupp : ∀ i k p, ‖k‖ ∉ Icc lower ((s.band j) ^ 2) → S.probe i k p = 0)
    {A : RegularCutPairAnalysis H (Fin S.count)}
    (hA : RegularCutPairRealizes F c s j wide
      (fun i => dilate (length c (r j)) (S.probe i)) A) :
    ((length c (r j)) ^ 3)⁻¹ * (∑ i, ∑ k, ‖A i k‖ ^ 2) ≤
      (2 * wide.edge j / lower) ^ 2 * native_pair_probe_norm_price S := by
  obtain ⟨A₀, hA₀, _, hNorm⟩ := regularPhysicalEnergyFit_wide_pair F c S wide hlower hSupp
  rw [regularCutPairRealizes_unique F c s j wide _ hA hA₀]
  let L := length c (r j)
  let a (i : Fin S.count) := (lpNorm (fun q => S.probe i q sc) ⊤ volume) ^ 2
  let b (i : Fin S.count) := (lpNorm (fun q => S.probe i q sc) 2 volume) ^ 2
  have hL : 0 < L := physical_fit_length_pos c j
  let K := (2 * Real.pi)^3 * (Fintype.card Component : ℝ) * (2 * wide.edge j / lower)^2
  calc
    _ ≤ (L^3)⁻¹ * (∑ i, ∑ k, L^3 * (K * (a i * b k))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hNorm i k).trans_eq ?_
      dsimp only [K, a, b, L]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, native_pair_probe_norm_price]
      change (L^3)⁻¹ * (L^3 * (K * ((∑ i, a i) * ∑ k, b k))) =
        (2 * wide.edge j / lower)^2 *
          ((2 * Real.pi)^3 * (Fintype.card Component : ℝ) * (∑ i, a i) * ∑ k, b k)
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]
      dsimp only [K]
      ring

/-- On the physical wide pair, the capped removal and the vector coherent
operator give a self-adjoint correction seed with subpower norm. The
physical translation volume cancels the cubic dilation of the pair price.
The remaining quantities are the undilated probe norms, the inverse
annular lower edge, and the scalar and one-label middle norms. -/
theorem regularPhysicalCorrection_seed_family {H : Hilbert} (F : Sectors H)
    (c : Constants) {s : Schedule} (S : ∀ j, Stage s j) (wide : Plateau)
    (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ j i k p, ‖k‖ ∉ Icc (lower j) ((s.band j) ^ 2) → (S j).probe i k p = 0)
    (A : ∀ j, RegularCutPairAnalysis H (Fin (S j).count))
    (hA : ∀ j, RegularCutPairRealizes F c s j wide
      (fun i => dilate (length c (r j)) ((S j).probe i)) (A j))
    (M : ℕ → Op H) (hM : ∀ j, IsSelfAdjoint (M j))
    (P : ℕ → DS.Modes) (g : ∀ j, MeshSpace (P j) → OneParticleLabel)
    (hg : ∀ j, Integrable (g j))
    (hAnnulus : subpower atTop r (fun j => (lower j)⁻¹) 0)
    (hProbe : subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0)
    (hScalar : subpower atTop r (fun j => ‖M j‖) 0)
    (hVector : subpower atTop r (fun j => ‖vectorIntegral F (P j) (g j) (hg j)‖) 0) :
    ∃ B : ℕ → H.E →L[ℂ] RemovalSpace,
      let V (j : ℕ) := vectorIntegral F (P j) (g j) (hg j)
      let D (j : ℕ) := correctionSeed F c.hbar (length c (r j)) (M j) (B j) (V j) (A j)
      (∀ j, IsSelfAdjoint (D j)) ∧ subpower atTop r (fun j => ‖D j‖) 0 ∧
      ∀ j, ‖B j‖ ≤ Real.sqrt (2 * wide.edge j) ∧
        ∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
          (B j (spatialTranslation F c.hbar y (A j i k v y)) n : Modes 1 × Modes n → ℂ)
            =ᵐ[(dm 1).prod (dm n)] weightedWave F (activeWeight c s j)
              (spatialTranslation F c.hbar y (A j i k v y)) n := by
  classical
  choose B hB hWave using fun j => physical_correction_removal_exists F c s j wide (hA j)
  refine ⟨B, ?_⟩
  intro V D
  refine ⟨fun j => correctionSeed_selfAdjoint F c.hbar _ (M j) (hM j) _ _ _,
    ?_, fun j => ⟨hB j, hWave j⟩⟩
  let K (j : ℕ) := (‖M j‖ + 2 * Real.sqrt (2 * wide.edge j) * ‖V j‖) *
    ((2 * wide.edge j / lower j)^2 * native_pair_probe_norm_price (S j))
  have hEdge := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) wide.slow
  have hK : subpower atTop r K 0 := by
    apply tubeRatio_subpower_mul
      (tubeRatio_subpower_add hScalar (tubeRatio_subpower_mul
        (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) (nativeCollar_sqrt_subpower hEdge))
        hVector))
    exact tubeRatio_subpower_mul
      (by simpa only [div_eq_mul_inv] using
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul hEdge hAnnulus) 2)) hProbe
  apply tubeRatio_subpower_of_paid_le hK
  refine Eventually.of_forall fun j => ⟨norm_nonneg _, ?_⟩
  let L := length c (r j)
  have hL : 0 < L := physical_fit_length_pos c j
  have hC := correctionSeed_norm_le F c.hbar L (M j) (B j) (V j) (A j)
  rw [abs_of_nonneg (by positivity : 0 ≤ (L^3)⁻¹)] at hC
  simp only [← Finset.mul_sum] at hC
  calc
    _ ≤ (‖M j‖ + 2 * ‖B j‖ * ‖V j‖) * ((L^3)⁻¹ * ∑ i, ∑ k, ‖A j i k‖ ^ 2) := by
      exact hC.trans_eq (by ring)
    _ ≤ K j := by
      apply mul_le_mul
      · refine add_le_add_right ?_ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB j) (by norm_num)) (norm_nonneg _)
      · exact physicalWidePair_normalized_square_sum F c (S j) wide (hlower j) (hSupp j) (hA j)
      · positivity
      · positivity

/-- The selected regular compression contains the physical capped correction
built from its fitted energy's own wide analysis. Its signed entries use the
same narrow plateau on both sides and the original reciprocal spatial volume. -/
theorem regularPhysicalCorrection_compression {c : Constants} {x : Realized c}
    {s : Schedule} {J : ℝ} (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (hs : 0 < s.floor) (hJ : 0 < J) (baseMin : ℝ) (energy wide counts : Plateau)
    (hNest : ∀ j, 2 * energy.edge j ≤ wide.edge j)
    (S : ∀ j, Stage s j) (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ j i k p, ‖k‖ ∉ Icc (lower j) ((s.band j) ^ 2) → (S j).probe i k p = 0)
    (P : ℕ → DS.Modes) (taper : ℕ → ℝ → ℝ) (htaper : ∀ j, Measurable (taper j))
    (fit : ∀ j, MeshSpace (P j) → ℝ) (hfit : ∀ j, ContDiff ℝ 2 (fit j))
    (hcomp : ∀ j, HasCompactSupport (fit j))
    (M : ℕ → Op x.H) (hM : ∀ j, IsSelfAdjoint (M j))
    (g : ∀ j, MeshSpace (P j) → OneParticleLabel) (hg : ∀ j, Integrable (g j))
    (Z : ℕ → Op x.H) (hZ : ∀ j, IsSelfAdjoint (Z j))
    (hAnnulus : subpower atTop r (fun j => (lower j)⁻¹) 0)
    (hProbe : subpower atTop r (fun j => native_pair_probe_norm_price (S j)) 0)
    (hScalar : subpower atTop r (fun j => ‖M j‖) 0)
    (hVector : subpower atTop r (fun j => ‖vectorIntegral F (P j) (g j) (hg j)‖) 0) :
    ∃ (d : Canonical.BH.Compression x J s)
      (A : ∀ j, RegularCutPairAnalysis x.H (Fin (S j).count))
      (B : ℕ → x.H.E →L[ℂ] RemovalSpace),
      baseMin ≤ d.guard.base ∧ GuardInput F d.guard d.P d.G ∧ regularFormPriceBounds d.P d.C ∧
      d.windows.energy = energy ∧ d.windows.counts = counts ∧
      ∀ j,
        let L := length c (r j)
        let probe := fun i => dilate L ((S j).probe i)
        let T := energy.window ((activeObservable c (s.band j) (r j)).spectral F) j 1
        let U := counts.window x.F.number j ((r j) ^ 2)
        let K := regularTransportedEnergyFitSeed F (P j) c s j c.hbar c.quantum
          (taper j) (htaper j) wide (fit j) (hfit j) (hcomp j) (A j)
        let V := vectorIntegral F (P j) (g j) (hg j)
        let D := correctionSeed F c.hbar L (M j) (B j) V (A j)
        let C (i k : Fin (S j).count) (u : x.H.E) (y : Space3) :=
          spatialTranslation F c.hbar y (A j i k (T u) y)
        RegularCutPairRealizes F c s j wide probe (A j) ∧
        RegularCutPairRealizes F c s j energy probe (fun i k => (A j i k).comp T) ∧
        (d.windows.fit j).operator = everywhere (T * K * T) ∧
        d.windows.correction j = T * D * T ∧ d.Z j = U * Z j * U ∧
        (∀ i k v, ∀ᵐ y : Space3 ∂volume, ∀ n,
          (B j (C i k v y) n : Modes 1 × Modes n → ℂ) =ᵐ[(dm 1).prod (dm n)]
            weightedWave F (activeWeight c s j) (C i k v y) n) ∧
        ∀ u v : x.H.E, ⟪u, d.windows.correction j v⟫_ℂ = ((L^3)⁻¹ : ℝ) •
          ∑ i, ∑ k, ∫ y : Space3,
            ⟪C i k u y, (M j) (C i k v y)⟫_ℂ +
              ⟪(B j) (C i k u y), V (C i k v y)⟫_ℂ +
              ⟪V (C i k u y), (B j) (C i k v y)⟫_ℂ := by
  classical
  choose A hA _ _ using fun j =>
    regularPhysicalEnergyFit_wide_pair F c (S j) wide (hlower j) (hSupp j)
  obtain ⟨B, hD, hsmall, hB⟩ :=
    regularPhysicalCorrection_seed_family F c S wide lower hlower hSupp A hA M hM
      P g hg hAnnulus hProbe hScalar hVector
  let D (j : ℕ) := correctionSeed F c.hbar (length c (r j))
    (M j) (B j) (vectorIntegral F (P j) (g j) (hg j)) (A j)
  let K (j : ℕ) := regularTransportedEnergyFitSeed F (P j) c s j c.hbar c.quantum
    (taper j) (htaper j) wide (fit j) (hfit j) (hcomp j) (A j)
  have hK (j : ℕ) : IsSelfAdjoint (K j) := regularTransportedEnergyFitSeed_selfAdjoint ..
  obtain ⟨d, hbase, _, _, hguard, he, hn, hprice, hInstalled⟩ :=
    regularCompressionWithPrice_exists F hF hs hJ baseMin energy counts K D Z hK hD hZ hsmall
  refine ⟨d, A, B, hbase, hguard, hprice, he, hn, ?_⟩
  intro j L probe T U K' V D' C
  have hSandwich := hInstalled j
  dsimp only at hSandwich
  rw [regularPairing_diagonal_window d.windows F hF j, he, hn] at hSandwich
  obtain ⟨hFit, hD', hZ'⟩ := hSandwich
  refine ⟨hA j, regularCutPairRealizes_narrow F c s j energy wide (hNest j) probe
    (A j) (hA j), hFit, hD', hZ', fun i k v => (hB j).2 i k (T v), ?_⟩
  intro u v
  rw [hD']
  exact correctionSeed_narrow_entry F c.hbar L (M j) (B j) V (A j) T
    (plateauWindow_spec energy _ j 1).1 u v

end QG.Scalar.Fields
