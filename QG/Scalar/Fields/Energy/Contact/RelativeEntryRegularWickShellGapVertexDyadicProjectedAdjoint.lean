import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents

/-! The physical spatial and spectral averages preserve self-adjointness. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private countAverage_integrable countSpectralPhase countConjugation from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

private theorem wickVertexDyadic_integral_selfAdjoint {X : Type} [MeasurableSpace X]
    {μ : Measure X} {H : Hilbert} (T : Op H) (f : H.E → X → H.E)
    (hInt : ∀ v, Integrable (f v) μ) (hT : ∀ v, T v = ∫ x, f v x ∂μ)
    (hSym : ∀ x u v, ⟪f u x,v⟫_ℂ = ⟪u,f v x⟫_ℂ) :
    IsSelfAdjoint T := by
  have hMatrix (u v : H.E) : ⟪u,T v⟫_ℂ = ∫ x, ⟪u,f v x⟫_ℂ ∂μ := by
    calc
      ⟪u,T v⟫_ℂ = ⟪u,∫ x, f v x ∂μ⟫_ℂ := congrArg (fun z => ⟪u,z⟫_ℂ) (hT v)
      _ = ∫ x, ⟪u,f v x⟫_ℂ ∂μ :=
        (((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm (hInt v)).symm
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ
  calc
    ⟪T u,v⟫_ℂ = conj ⟪v,T u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = conj (∫ x, ⟪v,f u x⟫_ℂ ∂μ) := congrArg _ (hMatrix v u)
    _ = ∫ x, conj ⟪v,f u x⟫_ℂ ∂μ := integral_conj.symm
    _ = ∫ x, ⟪u,f v x⟫_ℂ ∂μ := integral_congr_ae (ae_of_all _ fun x => by
      exact (inner_conj_symm (f u x) v).trans (hSym x u v))
    _ = ⟪u,T v⟫_ℂ := (hMatrix u v).symm

private theorem wickVertexDyadic_unitary_symmetric {H : Hilbert} (V : Unitary H H) (T : Op H)
    (hT : IsSelfAdjoint T) (u v : H.E) :
    ⟪V (T (V.symm u)),v⟫_ℂ = ⟪u,V (T (V.symm v))⟫_ℂ := by
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  calc
    ⟪V (T (V.symm u)),v⟫_ℂ = ⟪V (T (V.symm u)),V (V.symm v)⟫_ℂ := by
      rw [V.apply_symm_apply]
    _ = ⟪T (V.symm u),V.symm v⟫_ℂ := V.inner_map_map _ _
    _ = ⟪V.symm u,T (V.symm v)⟫_ℂ := hSym _ _
    _ = ⟪V (V.symm u),V (T (V.symm v))⟫_ℂ := (V.inner_map_map _ _).symm
    _ = _ := by rw [V.apply_symm_apply]

private theorem wickVertexDyadic_rotationAverage_selfAdjoint {H : Hilbert}
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T : Op H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (wickVertexDyadic_rotationAverage V hV hInv T) :=
  wickVertexDyadic_integral_selfAdjoint _ _ (wickVertexDyadic_rotation_integrable V hV hInv T)
    (fun _ => rfl) (fun g u v => wickVertexDyadic_unitary_symmetric (V g) T hT u v)

private theorem wickVertexDyadic_signConjugate_selfAdjoint {H : Hilbert} (S : Sectors H)
    (T : Op H) (hT : IsSelfAdjoint T) : IsSelfAdjoint (wickVertexDyadic_signConjugate S T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hInv (w : H.E) : S.sign.symm w = S.sign w :=
    S.sign.injective (by rw [S.sign.apply_symm_apply, S.sign_sq])
  change ⟪S.sign (T (S.sign u)),v⟫_ℂ = ⟪u,S.sign (T (S.sign v))⟫_ℂ
  simpa only [hInv] using wickVertexDyadic_unitary_symmetric S.sign T hT u v

private theorem wickVertexDyadic_mateConjugate_selfAdjoint {H : Hilbert} (S : Sectors H)
    (T : Op H) (hT : IsSelfAdjoint T) : IsSelfAdjoint (wickVertexDyadic_mateConjugate S T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪S.mate (T (S.mate u)),v⟫_ℂ = ⟪u,S.mate (T (S.mate v))⟫_ℂ
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  calc
    ⟪S.mate (T (S.mate u)),v⟫_ℂ = conj ⟪T (S.mate u),S.mate v⟫_ℂ := by
      simpa only [S.mate_sq v] using S.anti (T (S.mate u)) (S.mate v)
    _ = conj ⟪S.mate u,T (S.mate v)⟫_ℂ := congrArg _ (hSym _ _)
    _ = ⟪u,S.mate (T (S.mate v))⟫_ℂ := by
      simpa only [S.mate_sq u] using (S.anti (S.mate u) (T (S.mate v))).symm

private theorem wickVertexDyadic_half_selfAdjoint {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((2⁻¹ : ℂ) • T) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪((2⁻¹ : ℂ) • T) u,v⟫_ℂ = ⟪u,((2⁻¹ : ℂ) • T) v⟫_ℂ
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, map_inv₀, map_ofNat]
  exact congrArg ((2⁻¹ : ℂ) * ·) (hSym u v)

theorem wickVertexDyadic_physicalSymmetry_selfAdjoint {H : Hilbert} (S : Sectors H)
    (T : Op H) (hT : IsSelfAdjoint T) : IsSelfAdjoint (wickVertexDyadic_physicalSymmetry S T) := by
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hA : IsSelfAdjoint A := wickVertexDyadic_rotationAverage_selfAdjoint _ _ _ T hT
  have hB : IsSelfAdjoint B := wickVertexDyadic_half_selfAdjoint _
    (hA.add (wickVertexDyadic_signConjugate_selfAdjoint S A hA))
  exact wickVertexDyadic_half_selfAdjoint _ (hB.sub (wickVertexDyadic_mateConjugate_selfAdjoint S B hB))

private theorem wickVertexDyadic_spectralPhase_inverse {H : Hilbert} (A : Spectrum H)
    (s : ℝ) (v : H.E) : countSpectralPhase A (-s) v = (countSpectralPhase A s).symm v := by
  apply (countSpectralPhase A s).injective
  rw [(countSpectralPhase A s).apply_symm_apply]
  change A.bounded (wave s) (A.bounded (wave (-s)) v) = v
  have h := boundedMul A (waveBB s) (waveBB (-s)) v
  have hProduct : wave s * wave (-s) = 1 := by rw [← waveAdd, add_neg_cancel, waveZero]
  rw [hProduct, boundedOne] at h
  exact h

private theorem wickVertexDyadic_countAverage_selfAdjoint {H : Hilbert} (A : Spectrum H)
    (w : ℝ) (T : Op H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (relativeEntry_countAverage A w T wickVertexPlateauWindow_integrable) := by
  refine wickVertexDyadic_integral_selfAdjoint _
    (fun v t => wickVertexPlateauWindow t • countConjugation A w T v t)
    (countAverage_integrable A w T wickVertexPlateauWindow_integrable) (fun _ => rfl) ?_
  intro t u v
  rw [inner_smul_left, inner_smul_right, wickVertexPlateauWindow_real]
  congr 1
  unfold countConjugation
  rw [neg_div, wickVertexDyadic_spectralPhase_inverse, wickVertexDyadic_spectralPhase_inverse]
  exact wickVertexDyadic_unitary_symmetric (countSpectralPhase A (t/w)) T hT u v

/-- The literal spatial projection followed by the two real ordered
averages preserves self-adjointness on the bounded physical window. -/
theorem wickVertexDyadic_projectedShell_selfAdjoint {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) (T : Op H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (wickVertexDyadic_projectedShell S ħ wE wSq T) :=
  wickVertexDyadic_countAverage_selfAdjoint _ _ _
    (wickVertexDyadic_countAverage_selfAdjoint _ _ _ (wickVertexDyadic_physicalSymmetry_selfAdjoint S T hT))

end QG.Scalar.Fields
