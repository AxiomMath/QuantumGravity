import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAverageOrder
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectionLinear

/-! Intertwining the physical projection with the two original spectral averages. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

open private wickVertexDyadic_signConjugate wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private countAverage_integrable countConjugation from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

private theorem wickVertexDyadic_countAverage_add {H : Hilbert}
    (A : Spectrum H) (w : ℝ) (T B : Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    relativeEntry_countAverage A w (T+B) hψ =
      relativeEntry_countAverage A w T hψ + relativeEntry_countAverage A w B hψ := by
  ext v
  simp only [relativeEntry_countAverage_apply, add_apply, map_add, smul_add]
  exact integral_add (countAverage_integrable A w T hψ v) (countAverage_integrable A w B hψ v)

private theorem wickVertexDyadic_countAverage_smul {H : Hilbert}
    (A : Spectrum H) (w : ℝ) (z : ℂ) (T : Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    relativeEntry_countAverage A w (z • T) hψ =
      z • relativeEntry_countAverage A w T hψ := by
  ext v
  simp only [relativeEntry_countAverage_apply, smul_apply, map_smul, smul_comm (ψ _) z, integral_smul]

private theorem wickVertexDyadic_mateConjugate_countAverage {H : Hilbert} (S : Sectors H)
    (A : Spectrum H) (w : ℝ) (T : Op H)
    (hMate : ∀ t v, A.bounded (wave t) (S.mate v) = S.mate (A.bounded (wave (-t)) v)) :
    wickVertexDyadic_mateConjugate S (relativeEntry_countAverage A w T wickVertexPlateauWindow_integrable) =
      relativeEntry_countAverage A w (wickVertexDyadic_mateConjugate S T)
        wickVertexPlateauWindow_integrable := by
  let L : H.E →ₗ[ℝ] H.E :=
    { toFun := S.mate
      map_add' := S.mate_add
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
          S.mate_smul]
        change conj (r : ℂ) • S.mate v = (r : ℂ) • S.mate v
        exact congrArg (fun z : ℂ => z • S.mate v) (Complex.conj_ofReal r) }
  let M := L.mkContinuous 1 fun v => by
    change ‖S.mate v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact (S.mateEquiv.norm_map v).le
  ext v
  let f (t : ℝ) := wickVertexPlateauWindow t • A.bounded (wave (t/w))
    (S.mate (T (S.mate (A.bounded (wave (-t/w)) v))))
  change M (∫ t, wickVertexPlateauWindow t • countConjugation A w T (S.mate v) t) = ∫ t, f t
  rw [← M.integral_comp_comm (countAverage_integrable A w T wickVertexPlateauWindow_integrable (S.mate v)),
    ← integral_neg_eq_self f volume]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change S.mate (wickVertexPlateauWindow t • A.bounded (wave (t/w))
      (T (A.bounded (wave (-t/w)) (S.mate v)))) = f (-t)
    have hFlip (x : H.E) : S.mate (A.bounded (wave (t/w)) x) =
        A.bounded (wave (-t/w)) (S.mate x) := by
      simpa only [neg_div, neg_neg] using (hMate (-t/w) x).symm
    unfold f
    rw [S.mate_smul, wickVertexPlateauWindow_real, wickVertexPlateauWindow_even, hFlip,
      ← hFlip v, neg_neg]

theorem wickVertexDyadic_physicalSymmetry_countAverage {H : Hilbert} (S : Sectors H)
    (ħ : ℝ) (A : Spectrum H)
    (hA : A = (S.fock ħ).energy ∨ A = (relativeEntry_countSquareEnergy ħ).spectral S)
    (w : ℝ) (T : Op H) :
    wickVertexDyadic_physicalSymmetry S
      (relativeEntry_countAverage A w T wickVertexPlateauWindow_integrable) =
      relativeEntry_countAverage A w (wickVertexDyadic_physicalSymmetry S T)
        wickVertexPlateauWindow_integrable := by
  obtain ⟨hRot, hSign, hMate⟩ := wickVertexDyadic_physicalPhase_intertwines S ħ A hA
  let Avg := relativeEntry_countAverage A w (ψ := wickVertexPlateauWindow)
  let V := wickVertexDyadic_physicalRotation S
  let Rot := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S)
  let F (X : Op H) := (2⁻¹ : ℂ) • (Rot X + wickVertexDyadic_signConjugate S (Rot X))
  let ψok := wickVertexPlateauWindow_integrable
  have hRotAvg (X : Op H) : Rot (Avg X ψok) = Avg (Rot X) ψok :=
    wickVertexDyadic_rotationAverage_countAverage V _ _ A w ψok hRot X
  have hSignAvg (X : Op H) : wickVertexDyadic_signConjugate S (Avg X ψok) =
      Avg (wickVertexDyadic_signConjugate S X) ψok :=
    relativeEntry_countAverage_compression A w _ _ X ψok
      (fun t v => (hSign t v).symm) (fun t v => (hSign t v).symm)
  have hF (X : Op H) : F (Avg X ψok) = Avg (F X) ψok := by
    unfold F
    rw [hRotAvg, hSignAvg]
    dsimp only [Avg]
    rw [wickVertexDyadic_countAverage_smul, wickVertexDyadic_countAverage_add]
  change (2⁻¹ : ℂ) • (F (Avg T ψok) - wickVertexDyadic_mateConjugate S (F (Avg T ψok))) =
    Avg ((2⁻¹ : ℂ) • (F T - wickVertexDyadic_mateConjugate S (F T))) ψok
  rw [hF, wickVertexDyadic_mateConjugate_countAverage S A w _ hMate]
  exact ((wickVertexDyadic_countAverage_smul A w (2⁻¹ : ℂ)
    (F T - wickVertexDyadic_mateConjugate S (F T)) ψok).trans
      (congrArg ((2⁻¹ : ℂ) • ·) (relativeEntry_countAverage_sub A w (F T)
        (wickVertexDyadic_mateConjugate S (F T)) ψok))).symm

/-- The exact order in the definition of the shell can equivalently be
used with the spatial projection after both spectral averages. -/
theorem wickVertexDyadic_projectedShell_averageOrder {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) (T : Op H) :
    wickVertexDyadic_projectedShell S ħ wE wSq T =
      wickVertexDyadic_physicalSymmetry S
        (relativeEntry_countOrderedAverages (S.fock ħ).energy
          ((relativeEntry_countSquareEnergy ħ).spectral S) wE wSq T wickVertexPlateauWindow_integrable) := by
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  rw [wickVertexDyadic_physicalSymmetry_countAverage S ħ _ (Or.inr rfl),
    wickVertexDyadic_physicalSymmetry_countAverage S ħ _ (Or.inl rfl)]

end QG.Scalar.Fields
