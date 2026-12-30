import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineSplitCylinder
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedContinuation
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoefficientGradient

/-! Project the original global entrance without placing its full value
in the cylindrical Hilbert space. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private sourceToCylinder_mode_ae from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private massTaylor_readout_mem_eball_of_fits from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

structure CarrierAffineEntrancePrices {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (Q μ B : ℝ) (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity) : Prop where
  valueRep : ∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l
  rateRep : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2
  valueReality : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))
  valueSymm : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))
  rateReality : ∀ k, cylinderRealityReflection (v₀ k) = v₀ k
  rateSymm : ∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))
  gradient : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
    phaseModeDerivative Q i (sourceDensity 2 (a j)) l
  valueNorm : ∀ j, ‖a j‖ ≤ B*μ
  valuePrice : ∀ j, modeSourceNorm 44 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2)
  spatialRatePrice : ∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs 2 Q i a k) ≤
    ENNReal.ofReal (B*μ)
  ratePrice : ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ {m : ℕ}, m ≤ 22 → ∀ k,
    carrierRescaledNorm ε m (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B*μ)
  ordinaryEntry : ∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
    2 phaseFrequencyMeasure ≤ ENNReal.ofReal B
  coefficientFit : P.Fits 2 a
  massFit : M.Fits 2 a
  pointFit : ∀ θ x, let y j := (evalMode 0 (sourceDensity 2 (a j)) θ x).re
    (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem exists_carrierAffineEntrancePrices {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {Q μ B δ : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hB : 0 ≤ B)
    (hSmall : B * μ^2 ≤ δ)
    (hFit : ∀ (a : ReducedComponent → HarmonicLp 1), ‖a‖ ≤ δ → P.Fits 2 a ∧ M.Fits 2 a)
    (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
    (hG : ∀ k l, Measurable (G k l))
    (hVr : ∀ j, ModeConjugateSymmetric (V j)) (hGr : ∀ k, ModeConjugateSymmetric (G k))
    (hVs : ∀ i j : Index, V (.inl (i,j)) = V (.inl (j,i)))
    (hGs : ∀ b (i j : Index), G (b,.inl (i,j)) = G (b,.inl (j,i)))
    (hV₁ : ∀ j, modeSourceNorm 45 1 (V j) ≤ ENNReal.ofReal (B*μ^2))
    (hG₁ : ∀ k, modeSourceNorm 45 1 (G k) ≤ ENNReal.ofReal (B*μ))
    (hG₂ : ∀ k, modeSourceNorm 45 2 (G k) ≤ ENNReal.ofReal (B*μ))
    (hGrad : ∀ (i : Axis) j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) :
    ∃ a v₀, CarrierAffineEntrancePrices P M Q μ B a v₀ V G ∧
      ∀ (F : ReducedComponent → ModeDensity) (W : Axis → ReducedComponent → ModeDensity),
         (∀ j l, Measurable (F j l)) → (∀ i j l, Measurable (W i j l)) →
        (∀ j, modeSourceNorm 45 2 (F j) ≤ ENNReal.ofReal (B*μ^2)) →
        (∀ i j, modeSourceNorm 45 2 (W i j) ≤ ENNReal.ofReal (B*μ^2)) →
        (∀ (i : Axis) j l, G (i.succ,j) l =ᵐ[volume] (phaseModeDerivative Q i (F j) + W i j) l) →
        ∃ (z₀ : ReducedComponent → CylinderL2) (gTail : Axis → ReducedComponent → CylinderL2),
          (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => F j p.1 p.2) ∧
          (∀ n j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
            cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j)) ∧
          ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ n i j, carrierRescaledNorm ε 22
            (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤ ENNReal.ofReal (B*μ^2) := by
  have hVtop j : modeSourceNorm 2 1 (V j) < ∞ :=
    ((modeSourceNorm_order_mono (by decide : 2 ≤ 45) 1 _).trans (hV₁ j)).trans_lt ENNReal.ofReal_lt_top
  have hGtop k : modeSourceNorm 45 2 (G k) < ∞ := (hG₂ k).trans_lt ENNReal.ofReal_lt_top
  let a (j : ReducedComponent) : HarmonicLp 1 := sourceOfMode (hVtop j)
  let v₀ (k : ReducedRate) := sourceToCylinder 45 (sourceOfMode (hGtop k))
  have ha j l : sourceDensity 2 (a j) l =ᵐ[volume] V j l := sourceDensity_sourceOfMode _ l
  have hv k := sourceToCylinder_mode_ae 45 (hG k) (hGtop k)
  have hNorm (j : ReducedComponent) : ‖a j‖ ≤ B*μ^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg μ))).mp
    rw [ofReal_norm, show a j = sourceOfMode (hVtop j) from rfl, enorm_sourceOfMode]
    exact (modeSourceNorm_order_mono (by decide : 2 ≤ 45) 1 _).trans (hV₁ j)
  have hNorm' : B*μ^2 ≤ B*μ := mul_le_mul_of_nonneg_left
    (by rw [pow_two]; exact mul_le_of_le_one_left hμ hμ₁) hB
  have hGrad' i j l : G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity 2 (a j)) l :=
    (hGrad i j l).trans <| (ha j l).symm.mono fun ξ hξ => by
      simp only [phaseModeDerivative,hξ]
  have hf := hFit a (((pi_norm_le_iff_of_nonneg (mul_nonneg hB (sq_nonneg μ))).mpr hNorm).trans hSmall)
  have hOrd (m : ℕ) (hm : 2*m ≤ 45) k : eLpNorm (cylinderWeightedMode m
      (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal (B*μ) := by
    have he : cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode m (G k) := by
      filter_upwards [hv k] with p hp
      rcases p with ⟨l,ξ⟩
      change v₀ k (l,ξ) = G k l ξ at hp
      simp only [cylinderWeightedMode,hp]
    rw [eLpNorm_congr_ae he]
    exact (cylinderL2_le_modeSourceNorm_two m (hG k)).trans
      ((modeSourceNorm_order_mono hm 2 _).trans (hG₂ k))
  have hPrice j : modeSourceNorm 44 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2) := by
    rw [modeSourceNorm_congr_ae (ha j)]
    exact (modeSourceNorm_order_mono (by decide : 44 ≤ 45) 1 _).trans (hV₁ j)
  refine ⟨a,v₀,⟨ha,hv,fun j => modeConjugateSymmetric_congr (ha j) (hVr j),?_,?_,?_,?_,
    fun j => (hNorm j).trans hNorm',hPrice,?_,?_,?_,hf.1,hf.2,?_⟩,?_⟩
  · intro i j
    exact source_eq_of_density_ae (s := 2) fun l =>
      (ha (.inl (i,j)) l).trans ((hVs i j).symm ▸ (ha (.inl (j,i)) l).symm)
  · intro k
    apply (cylinderRealityReflection_eq_iff _).mpr
    exact modeConjugateSymmetric_congr (cylinder_ae_section (hv k)) (hGr k)
  · intro b i j
    exact Lp.ext ((hv (b,.inl (i,j))).trans ((hGs b i j).symm ▸ (hv (b,.inl (j,i))).symm))
  · exact fun i j l => (cylinder_ae_section (hv (i.succ,j)) l).trans (hGrad' i j l)
  · rintro i ⟨b,j⟩
    cases b
    · exact (hPrice j).trans (ENNReal.ofReal_le_ofReal hNorm')
    · change modeSourceNorm 44 1 (phaseModeDerivative Q i (sourceDensity 2 (a j))) ≤ _
      rw [← modeSourceNorm_congr_ae (hGrad' i j)]
      exact (modeSourceNorm_order_mono (by decide : 44 ≤ 45) 1 _).trans (hG₁ (i.succ,j))
  · intro ε he he₁ m hm k
    exact (carrierAffine_cylinderRatePrice he he₁ hm (hG k) (hGtop k)).trans (hG₂ k)
  · exact fun i j => (hOrd 4 (by decide) (i.succ,j)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB hμ₁))
  · exact fun θ x => ⟨reducedTaylor_readout_mem_eball_of_fits P 2 a hf.1 0 θ x,
      massTaylor_readout_mem_eball_of_fits M 2 a hf.2 0 θ x⟩
  · intro F W hF hW hFprice hWprice hSplit
    have hf j := (hFprice j).trans_lt ENNReal.ofReal_lt_top
    have hw i j := (hWprice i j).trans_lt ENNReal.ofReal_lt_top
    let z₀ (j : ReducedComponent) := sourceToCylinder 45 (sourceOfMode (hf j))
    let gTail (i : Axis) (j : ReducedComponent) := sourceToCylinder 45 (sourceOfMode (hw i j))
    exact ⟨z₀,gTail,fun j => sourceToCylinder_mode_ae 45 (hF j) (hf j),
      fun n j i => carrierAffine_split_projectedGradient Q n i (hG (i.succ,j)) (hF j) (hW i j)
        (hGtop (i.succ,j)) (hf j) (hw i j) (hSplit i j),
      fun ε he he₁ n i j => (carrierAffine_split_tailPrice he he₁ n (hW i j) (hw i j)).trans (hWprice i j)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
