import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerCaps
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoefficientGradient

/-! Bundle the actual reopened Fourier jet into the two spaces used by
the affine reduced flow. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private sourceToCylinder_mode_ae from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

/-- The frozen configuration is packed in harmonic L¹, and the first
rates are packed separately in cylindrical L². The same physical entrance
appears in both readouts. -/
structure CarrierReopenedReducedInputs {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) where
  configuration : ReducedComponent → HarmonicLp 1
  velocity : ReducedRate → CylinderL2
  config_ae : ∀ j l, sourceDensity 2 (configuration j) l =ᵐ[volume] E.config j l
  rate_ae : ∀ k, ⇑(velocity k) =ᵐ[phaseFrequencyMeasure] fun p => E.rate k p.1 p.2
  config_real : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (configuration j))
  rate_real : ∀ k, cylinderRealityReflection (velocity k) = velocity k
  config_symm : ∀ i j : Index, configuration (.inl (i,j)) = configuration (.inl (j,i))
  rate_symm : ∀ b (i j : Index), velocity (b,.inl (i,j)) = velocity (b,.inl (j,i))
  spatial_rate : ∀ (i : Axis) j l, (fun ξ => velocity (i.succ,j) (l,ξ)) =ᵐ[volume]
    phaseModeDerivative Q i (sourceDensity 2 (configuration j)) l
  config_read : ∀ θ x j, evalMode Q (sourceDensity 2 (configuration j)) θ x =
    (carrierField (E.extension θ) j (τ,x) : ℂ)
  rate_read : ∀ θ x k, evalMode Q (fun l ξ => velocity k (l,ξ)) θ x =
    (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ)
  config_enorm : ‖configuration‖ₑ ≤ B
  config_price : ∀ j, modeSourceNorm 20 1 (sourceDensity 2 (configuration j)) ≤ B
  rate_mode_price : ∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 20 p (fun l ξ => velocity k (l,ξ)) ≤ W
  spatial_price : ∀ i k, modeSourceNorm 20 1 (liftedCoefficientInputs 2 Q i configuration k) ≤ max B W
  rate_price : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ m ≤ 10, ∀ k,
    carrierRescaledNorm ε m (fun l ξ => velocity k (l,ξ)) ≤ W

/-- Packing preserves the given representatives almost everywhere. The
physical symmetry identifies the two metric slots by Fourier uniqueness. -/
def CarrierReopenedFourierEntrance.reducedInputs {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hB : B < ∞) (hW : W < ∞) : CarrierReopenedReducedInputs E := by
  have hV₁ j := (E.config_bound j).trans_lt hB
  have hG₁ k := (E.rate_bound k 1 (Or.inl rfl)).trans_lt hW
  have hValue j : modeSourceNorm 2 1 (E.config j) < ∞ :=
    (modeSourceNorm_order_mono (by decide : 2 ≤ 20) 1 _).trans_lt (hV₁ j)
  have hRate k : modeSourceNorm 20 2 (E.rate k) < ∞ := (E.rate_bound k 2 (Or.inr rfl)).trans_lt hW
  let A (j : ReducedComponent) : HarmonicLp 1 := sourceOfMode (hValue j)
  let V (k : ReducedRate) : CylinderL2 := sourceToCylinder 20 (sourceOfMode (hRate k))
  have hA j l : sourceDensity 2 (A j) l =ᵐ[volume] E.config j l := sourceDensity_sourceOfMode _ l
  have hV k := sourceToCylinder_mode_ae 20 (E.rate_measurable k) (hRate k)
  have hVmode k l := cylinder_ae_section (hV k) l
  have hField (θ : ℝ) (i j : Index) :
      carrierField (E.extension θ) (.inl (i,j)) = carrierField (E.extension θ) (.inl (j,i)) := by
    funext p
    have hFlat : flat4.IsSymm := ADM.assemble_symm _ _ _ Matrix.isSymm_one
    change (E.extension θ).1 p i j - flat4 i j = (E.extension θ).1 p j i - flat4 j i
    rw [(E.symmetric θ p).apply j i, hFlat.apply j i]
  have hConfigSymm (i j : Index) := evalMode_injective_ae Q
    (E.config_measurable (.inl (i,j))) (E.config_measurable (.inl (j,i)))
    (hV₁ (.inl (i,j))) (hV₁ (.inl (j,i))) (fun θ x => by
      rw [E.config_read, E.config_read, hField θ i j])
  have hRateSymm (b : Index) (i j : Index) := evalMode_injective_ae Q
    (E.rate_measurable (b,.inl (i,j))) (E.rate_measurable (b,.inl (j,i)))
    (hG₁ (b,.inl (i,j))) (hG₁ (b,.inl (j,i))) (fun θ x => by
      rw [E.rate_read, E.rate_read, hField θ i j])
  have hGrad (i : Axis) j l : (fun ξ => V (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (A j)) l :=
    (hVmode (i.succ,j) l).trans <| (E.spatial_rate hB hW i j l).trans <|
      (hA j l).symm.mono fun ξ hξ => by simp only [phaseModeDerivative, hξ]
  have hConfigPrice j : modeSourceNorm 20 1 (sourceDensity 2 (A j)) ≤ B := by
    rw [modeSourceNorm_congr_ae (hA j)]
    exact E.config_bound j
  have hRatePrice k p (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 20 p (fun l ξ => V k (l,ξ)) ≤ W := by
    rw [modeSourceNorm_congr_ae (hVmode k)]
    exact E.rate_bound k p hp
  refine ⟨A,V,hA,hV,fun j => modeConjugateSymmetric_congr (hA j) (E.config_reality j),
    ?_,?_,?_,hGrad,?_,?_,?_,hConfigPrice,hRatePrice,?_,?_⟩
  · intro k
    exact (cylinderRealityReflection_eq_iff _).mpr
      (modeConjugateSymmetric_congr (hVmode k) (E.rate_reality k))
  · intro i j
    exact source_eq_of_density_ae (s := 2) fun l =>
      (hA (.inl (i,j)) l).trans ((hConfigSymm i j l).trans (hA (.inl (j,i)) l).symm)
  · intro b i j
    apply Lp.ext
    exact (hV (b,.inl (i,j))).trans <|
      (cylinder_ae_of_mode (E.rate_measurable (b,.inl (i,j)))
        (E.rate_measurable (b,.inl (j,i))) (hRateSymm b i j)).trans (hV (b,.inl (j,i))).symm
  · intro θ x j
    exact (evalMode_congr_ae Q θ x (hA j)).trans (E.config_read θ x j)
  · intro θ x k
    exact (evalMode_congr_ae Q θ x (hVmode k)).trans (E.rate_read θ x k)
  · rw [← ofReal_norm, ← ENNReal.ofReal_toReal hB.ne]
    apply ENNReal.ofReal_le_ofReal
    apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    intro j
    rw [← toReal_enorm (x := A j), show ‖A j‖ₑ = _ from enorm_sourceOfMode _]
    exact ENNReal.toReal_mono hB.ne ((modeSourceNorm_order_mono (by decide : 2 ≤ 20) 1 _).trans
      (E.config_bound j))
  · rintro i ⟨b,j⟩
    cases b
    · exact (hConfigPrice j).trans (le_max_left _ _)
    · change modeSourceNorm 20 1 (phaseModeDerivative Q i (sourceDensity 2 (A j))) ≤ _
      rw [← modeSourceNorm_congr_ae (hGrad i j)]
      exact (hRatePrice (i.succ,j) 1 (Or.inl rfl)).trans (le_max_right _ _)
  · intro ε hε hε₁ m hm k
    refine (carrierRescaledNorm_scale_order_le hε hε₁ hm (V k)).trans ?_
    have he : cylinderRescaledMode 1 10 (fun l ξ => V k (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode 10 (E.rate k) := by
      filter_upwards [hV k] with p hp
      rcases p with ⟨l,ξ⟩
      change V k (l,ξ) = E.rate k l ξ at hp
      simp only [cylinderRescaledMode, cylinderWeightedMode, one_pow, one_mul, hp]
    change eLpNorm (cylinderRescaledMode 1 10 (fun l ξ => V k (l,ξ))) 2 phaseFrequencyMeasure ≤ _
    rw [eLpNorm_congr_ae he]
    exact E.cylindrical_rate k

end QG.Scalar.Geometry.AuxiliaryPrice
