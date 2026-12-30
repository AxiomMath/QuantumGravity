import QG.Scalar.Geometry.CalibrationNative.PhysicalAntiWickDisplacement
import QG.Scalar.Geometry.CalibrationNative.NativeCountPairInstalled

/-! Exact recentering on the spatial fibres of the pair operator. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PhysicalTranslatedMiddle
open ScalarModel ScalarModel.BH Boson Recognition QG.Scalar.Fields
open NativeAntiWickCoherent NativeCountPair NativeTranslatedPairFit
open PhysicalAntiWickDisplacement PhysicalNumberOrbitGraph
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private translate_eq_spaceAmp from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

variable {H : Hilbert} {hbar : ℝ}

/-- A spatial translation transports the physical Weyl displacement on
all of Fock space. -/
theorem spatial_displacement (F : Fock H hbar) (hhbar : 0 < hbar)
    {f : Amp} (hf : Amplitude f) (y : Space3) (v : H.E) :
    let U := spatialTranslation (NativeAntiWickOperator.sectors F) hbar y
    U (F.D f v) = F.D (DS.translate y f) (U v) := by
  intro U
  let S := NativeAntiWickOperator.sectors F
  have htf := NativePairCoherent.translate_valid y hf
  rw [physicalWeyl_eq F hf, physicalWeyl_eq F htf]
  have hOp : unitaryOp U * unitaryOp (S.displacement f) =
      unitaryOp (S.displacement (DS.translate y f)) * unitaryOp U := by
    apply onTotal S.total
    rintro ⟨g, hg⟩
    change U (S.displacement f (S.expVec g)) = S.displacement (DS.translate y f) (U (S.expVec g))
    rw [S.ordinary hf hg, map_smul, spatialTranslation_exp S hbar hhbar y (amplitude_add hf hg),
      spatialTranslation_exp S hbar hhbar y hg, S.ordinary htf (NativePairCoherent.translate_valid y hg)]
    have hShift : shiftCoeff (DS.translate y f) (DS.translate y g) = shiftCoeff f g := by
      simp only [shiftCoeff, translate_eq_spaceAmp, space_pair]
    rw [hShift, translate_eq_spaceAmp, space_add, ← translate_eq_spaceAmp, ← translate_eq_spaceAmp]
  exact DFunLike.congr_fun hOp v

/-- Each spatial fibre of the displaced two-leg pairing has exactly the
translated coherent symbol and the recentered input and output legs. -/
theorem displaced_pair_fibre (F : Fock H hbar) (hhbar : 0 < hbar) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) {B : MeshSpace P → ℝ} (hB : Continuous B)
    (hK : HasCompactSupport B) (y : Space3)
    (hShift : HasCompactSupport (fun z => B (z + label P (DS.translate y f))))
    (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar y
    let M := NativeAntiWickOperator.operator (S.fock 1) P B hB hK
    let M' := NativeAntiWickOperator.operator (S.fock 1) P
      (fun z => B (z + label P (DS.translate y f)))
      (hB.comp (continuous_id.add continuous_const)) hShift
    ⟪U u, M (U v)⟫_ℂ = ⟪U ((F.D f).symm u), M' (U ((F.D f).symm v))⟫_ℂ := by
  intro S U M M'
  let g := DS.translate y f
  let D := F.D g
  have htf := NativePairCoherent.translate_valid y hf
  have hMove (q : H.E) : U q = D (U ((F.D f).symm q)) := by
    have h := spatial_displacement F hhbar hf y ((F.D f).symm q)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  have hOp : conjugate D.symm M = M' :=
    coherent_operator_displacement F P htf hB hK hShift
  let u' := U ((F.D f).symm u)
  let v' := U ((F.D f).symm v)
  rw [hMove u, hMove v, ← hOp]
  change ⟪D u', M (D v')⟫_ℂ = ⟪u', D.symm (M (D v'))⟫_ℂ
  rw [← D.inner_map_map u' (D.symm (M (D v'))), D.apply_symm_apply]

/-- The whole conjugated pair entry has the recentered spatial columns
and translated fibre middle, integrated against the original Lebesgue
measure. -/
theorem displaced_pair_entry (F : Fock H hbar) (hhbar : 0 < hbar) (P : DS.Modes)
    {f : Amp} (hf : Amplitude f) {B : MeshSpace P → ℝ} (hB : Continuous B)
    (hK : HasCompactSupport B)
    (hShift : ∀ y, HasCompactSupport (fun z => B (z + label P (DS.translate y f))))
    {ι : Type*} [Fintype ι] (A : RegularCutPairAnalysis H ι) (u v : H.E) :
    let S := NativeAntiWickOperator.sectors F
    let U := spatialTranslation S hbar
    let M := NativeAntiWickOperator.operator (S.fock 1) P B hB hK
    let M' (y : Space3) := NativeAntiWickOperator.operator (S.fock 1) P
      (fun z => B (z + label P (DS.translate y f)))
      (hB.comp (continuous_id.add continuous_const)) (hShift y)
    let A' (i k : ι) (w : H.E) (y : Space3) := U y ((F.D f).symm (A i k (F.D f w) y))
    let Z := fractionPairOperator M U (spatialTranslation_cont S hbar) A
    ⟪u, conjugate (F.D f).symm Z v⟫_ℂ = ∑ i, ∑ k, ∫ y : Space3,
      ⟪A' i k u y, M' y (A' i k v y)⟫_ℂ := by
  intro S U M M' A' Z
  let D := F.D f
  change ⟪u, D.symm (Z (D v))⟫_ℂ = _
  rw [← D.inner_map_map u (D.symm (Z (D v))), D.apply_symm_apply]
  show ⟪D u, fractionPairOperator M U (spatialTranslation_cont S hbar) A (D v)⟫_ℂ = _
  rw [fractionPairOperator_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    displaced_pair_fibre F hhbar P hf hB hK y (hShift y) (A i k (D u) y) (A i k (D v) y))

end QG.Scalar.Geometry.PhysicalTranslatedMiddle
