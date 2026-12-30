import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal
import QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice

/-! The physical two-removal analysis with the actual wide active-energy
window, using the same probe and translated-middle realizations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeCountPair NativeFractionPairOperator NativeTranslatedPairFit

open private physical_fit_length_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal
open private probe_scalar_sup scalar_spin_sum_sq from
  QG.Scalar.Geometry.CalibrationNative.NativeFractionPairNormPrice

/-- The literal dilated probes supply both versions of the two-removal
wave identity for the wide active-energy window. The norm price uses
the original native scalar probe norms. -/
theorem regularPhysicalEnergyFit_wide_pair {H : Hilbert} (F : Sectors H) (c : Constants)
    {s : Schedule} {j : ℕ} (S : Stage s j) (wide : Plateau)
    {lower : ℝ} (hlower : 0 < lower)
    (hSupp : ∀ i k p, ‖k‖ ∉ Icc lower ((s.band j) ^ 2) → S.probe i k p = 0) :
    let L := length c (r j)
    let probe := fun i => dilate L (S.probe i)
    let T := wide.window ((activeObservable c (s.band j) (r j)).spectral F) j 1
    ∃ A : RegularCutPairAnalysis H (Fin S.count),
      RegularCutPairRealizes F c s j wide probe A ∧
      CountPairRealizes F T (r j) probe A ∧
      ∀ i k, ‖A i k‖ ^ 2 ≤ L ^ 3 *
        ((2 * Real.pi) ^ 3 * (lpNorm (fun q => S.probe i q sc) ⊤ volume) ^ 2 *
          ((Fintype.card Component : ℝ) * (lpNorm (fun q => S.probe k q sc) 2 volume) ^ 2) *
          (2 * wide.edge j / lower) ^ 2) := by
  intro L probe T
  have hL : 0 < L := physical_fit_length_pos c j
  let C (i : Fin S.count) := lpNorm (fun q => S.probe i q sc) ⊤ volume
  let B (i : Fin S.count) := L ^ (3 / 2 : ℝ) * C i
  have hB (i : Fin S.count) : 0 ≤ B i := mul_nonneg (Real.rpow_nonneg hL.le _) lpNorm_nonneg
  have hBound (i : Fin S.count) (k : Space3) (p : Component) : ‖probe i k p‖ ≤ B i := by
    simp only [probe, dilate, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), B]
    exact mul_le_mul_of_nonneg_left
      (probe_scalar_sup (S.probes i).1 (S.probes i).2 (L • k) p) (Real.rpow_nonneg hL.le _)
  have hMeas (i : Fin S.count) (p : Component) : Measurable (fun k => probe i k p) :=
    (continuous_const.mul (((S.probes i).1.2.1 p 0).continuous.comp
      (continuous_const_smul L))).measurable
  have hProbe (i : Fin S.count) (p : Component) : MemLp (fun k => probe i k p) 2 volume :=
    (dilate_valid hL (S.probes i).1.1).1 p
  have hSupport (i : Fin S.count) (k : Space3) (p : Component)
      (hk : k ∉ regularRemovalAnnulus c s j lower) : probe i k p = 0 := by
    change dilate L (S.probe i) k p = 0
    have hOutside : ‖L • k‖ ∉ Icc lower ((s.band j) ^ 2) :=
      fun h => hk ((regularPhysicalEnergyFit_removalAnnulus c s j lower k).mpr h)
    rw [dilate, hSupp i (L • k) p hOutside, mul_zero]
  obtain ⟨A, hA, hNorm⟩ :=
    regularCutPairAnalysis_exists F c s j wide hlower probe B hB hBound hMeas hProbe hSupport
  refine ⟨A, hA, ?_, ?_⟩
  · intro i k v
    filter_upwards [hA i k v] with y hy
    intro n
    filter_upwards [hy n] with q hq
    funext p
    simpa only [regularPairProbe, map_mul] using hq p
  · intro i k
    have hSquare := pow_le_pow_left₀ (norm_nonneg (A i k)) (hNorm i k) 2
    have hSpin := scalar_spin_sum_sq (S.probes k).1.1 (S.probes k).2 hL
    have hPow : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
      rw [pow_two, ← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
      exact Real.rpow_natCast L 3
    refine hSquare.trans_eq ?_
    rw [Real.sq_sqrt (by positivity), hSpin]
    simp only [B, C, mul_pow, hPow]
    rw [Real.sq_sqrt (by positivity)]
    ring

/-- On the same pair analyses, the interacting part of the fitted energy uses the
translated two-removal operator. -/
theorem regularPhysicalEnergyFit_translated_pairs {H : Hilbert} {ι : Type*} [Fintype ι]
    (F : Sectors H) (h : ℝ) (hh : 0 < h) (M : Op H) (A : RegularCutPairAnalysis H ι) :
    (∑ i, ∑ k, regularTransportedPairOperator F h hh M (A i k) (A i k)) =
      fractionPairOperator M (spatialTranslation F h) (spatialTranslation_cont F h) A := by
  ext v
  apply ext_inner_left ℂ
  intro u
  simp only [sum_apply, inner_sum, regularTransportedPairOperator_entry, fractionPairOperator_entry]
  rfl

end QG.Scalar.Fields
