import QG.Scalar.Integration.Calibration.RegisteredTransportedMiddle
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalPair
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPrice

/-! Operator norm of the actual bounded energy fit before clipping. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Boson Recognition
open QG.Canonical.BH.FractionSymbol
open NativeAntiWickCoherent (MeshSpace)
open NativeCountPair NativeTranslatedPairFit NativeFractionPairOperator
open QG.Scalar.Fields QG.Scalar.Integration
open private regularFitFreeObservable regularFitFreeSymbol regularFitFreeSymbol_borel
  from QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
open private physical_fit_length_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal

set_option autoImplicit false

set_option maxHeartbeats 800000 in
/-- The uncut fit norm is bounded by the free cap and the paid orders
zero and two of the interaction symbol. The two physical removal legs
carry exactly the inverse-volume normalization. -/
theorem fittedTransportedSeed_norm_le {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (s : Schedule) (j : ℕ)
    (P : DS.Modes) (wide : Plateau) {ι : Type*} [Fintype ι]
    (A : RegularCutPairAnalysis x.H ι) (t : ℝ → ℝ) (ht : Measurable t)
    (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 3 B) (hCompact : HasCompactSupport B)
    {C₀ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (h₀ : ∀ z, ‖B z‖ ≤ C₀)
    (h₂ : ∀ z, ‖iteratedFDeriv ℝ 2 B z‖ ≤ C₂) :
    let invVol := ((length c (r j))^3)⁻¹
    let Bphys : MeshSpace P → ℝ := fun z => invVol * B z
    let hphys : ContDiff ℝ 3 Bphys := hB.const_smul invVol
    ‖regularTransportedEnergyFitSeed S (registeredAntiWickModes c j P) c s j c.hbar c.quantum
      t ht wide Bphys (hphys.of_le (by norm_num)) (hCompact.mul_left) A‖ ≤
      2 * wide.edge j + (C₀ + (r j)⁻¹^2 * ((P.d : ℝ)/2 * C₂)) *
        (invVol * ∑ i, ∑ k, ‖A i k‖^2) := by
  intro invVol Bphys hphys
  let Q := registeredAntiWickModes c j P
  let b : MeshSpace P → ℝ := fun z => invVol * B z
  have hb : ContDiff ℝ 3 b := hphys
  have hbc : HasCompactSupport b := hCompact.mul_left
  have hinvVol : 0 ≤ invVol := inv_nonneg.mpr (pow_nonneg (physical_fit_length_pos c j).le _)
  let K := C₀ + (r j)⁻¹^2 * ((P.d : ℝ)/2 * C₂)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb₂ : ContDiff ℝ 2 b := hb.of_le (by norm_num)
  let M := regularCoherentIntegral S Q _ (regularFitLocalSymbol_integrable Q
    (by unfold r; positivity : r j ≠ 0) hb₂ hbc)
  have hMid : ‖M‖ ≤ invVol * K := by
    have hMidEq := registeredNativeMiddle_eq_coherentIntegral x S hF j P b hb hbc
    change _ = M at hMidEq
    rw [← hMidEq]
    apply registeredNativeAntiWickMiddle_norm x j P _ _ _ (mul_nonneg hinvVol hK)
    intro z
    have hBound := regularFitLocalSymbol_iteratedFDeriv_le P (r j) (k := 0)
      (hb.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) z
    simp only [norm_iteratedFDeriv_zero] at hBound
    have hVal : ‖b z‖ ≤ invVol * C₀ := by
      change ‖invVol • B z‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hinvVol]
      gcongr
      exact h₀ z
    have hDeriv : ‖iteratedFDeriv ℝ 2 b z‖ ≤ invVol * C₂ := by
      change ‖iteratedFDeriv ℝ 2 (invVol • B) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hB.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt,
        norm_smul, Real.norm_of_nonneg hinvVol]
      gcongr
      exact h₂ z
    change |regularFitLocalSymbol P (r j) b z| ≤ _
    rw [← Real.norm_eq_abs]
    refine hBound.trans ((add_le_add hVal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hDeriv (by positivity : 0 ≤ (P.d : ℝ)/2)) (by positivity))).trans_eq ?_)
    dsimp only [K]
    ring
  let free := regularCoherentFitFree S c (s.band j) (r j) t ht wide j
  have hFree : ‖free‖ ≤ 2 * wide.edge j := by
    unfold free regularCoherentFitFree
    have hEdge : 0 ≤ 2 * wide.edge j := mul_nonneg (by norm_num) (wide.smooth j).1.le
    apply boundedNorm _ (regularFitFreeSymbol_borel wide j) hEdge
    intro z
    have hQ : 0 ≤ min (2 * wide.edge j) (max 0 z.2) := le_min hEdge (le_max_left _ _)
    have hStep := step_bounds (wide.smooth j).2 z.1
    rw [regularFitFreeSymbol, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hQ)]
    exact (mul_le_of_le_one_left hQ (pow_le_one₀ (sub_nonneg.mpr hStep.2)
      (sub_le_self _ hStep.1))).trans (min_le_left _ _)
  change ‖regularTransportedEnergyFitSeed S Q c s j c.hbar c.quantum
    t ht wide b hb₂ hbc A‖ ≤ _
  rw [regularTransportedEnergyFitSeed_eq S Q c s j c.hbar c.quantum t ht wide b hb₂ hbc A,
    regularPhysicalEnergyFit_translated_pairs S c.hbar c.quantum M A]
  change ‖free + fractionPairOperator M (spatialTranslation S c.hbar)
    (spatialTranslation_cont S c.hbar) A‖ ≤ _
  refine (norm_add_le ..).trans (add_le_add hFree ?_)
  refine (fractionPairOperator_norm_le M _ _ A).trans ?_
  calc
    _ ≤ ∑ i, ∑ k, (invVol*K) * ‖A i k‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right hMid (sq_nonneg _)
    _ = (invVol*K) * ∑ i, ∑ k, ‖A i k‖^2 := by simp only [Finset.mul_sum]
    _ = _ := by ring

/-- The original wide physical pair receipt supplies the scaled analysis
norm in the seed estimate using only the native probe norms and cutoff. -/
theorem fittedTransportedPair_price {c : Constants} {x : Realized c} {s : Schedule} {j : ℕ}
    (D : Stage s j) (wide : Plateau) (lower : ℝ)
    (A : RegularCutPairAnalysis x.H (Fin D.count))
    (hA : ∀ i k, ‖A i k‖^2 ≤ (length c (r j))^3 *
      ((2 * Real.pi)^3 * (lpNorm (fun q => D.probe i q sc) ⊤ volume)^2 *
        ((Fintype.card Component : ℝ) * (lpNorm (fun q => D.probe k q sc) 2 volume)^2) *
        (2 * wide.edge j / lower)^2)) :
    ((length c (r j))^3)⁻¹ * (∑ i, ∑ k, ‖A i k‖^2) ≤
      native_pair_probe_norm_price D * (2*wide.edge j/lower)^2 := by
  let L := length c (r j)
  let B (i : Fin D.count) := (lpNorm (fun q => D.probe i q sc) ⊤ volume)^2
  let C (k : Fin D.count) := (lpNorm (fun q => D.probe k q sc) 2 volume)^2
  let κ := (2 * Real.pi)^3 * (Fintype.card Component : ℝ)
  let E := (2*wide.edge j/lower)^2
  have hL : 0 < L := physical_fit_length_pos c j
  change (L^3)⁻¹ * (∑ i, ∑ k, ‖A i k‖^2) ≤ _
  calc
    _ = ∑ i, ∑ k, (L^3)⁻¹ * ‖A i k‖^2 := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, (L^3)⁻¹ * (L^3 * (κ * E * (B i * C k))) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      apply mul_le_mul_of_nonneg_left ((hA i k).trans_eq ?_) (inv_nonneg.mpr (pow_nonneg hL.le _))
      change L^3 * ((2 * Real.pi)^3 * B i * ((Fintype.card Component : ℝ) * C k) * E) =
        L^3 * (κ * E * (B i * C k))
      dsimp [κ]
      ring
    _ = ∑ i, ∑ k, κ * E * (B i * C k) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]
    _ = (κ * ((∑ i, B i) * ∑ k, C k)) * E := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ = native_pair_probe_norm_price D * (2*wide.edge j/lower)^2 := by
      unfold native_pair_probe_norm_price
      change (κ * ((∑ i, B i) * ∑ k, C k)) * E = (κ * (∑ i, B i) * ∑ k, C k) * E
      ring

end QG.Scalar.Geometry
