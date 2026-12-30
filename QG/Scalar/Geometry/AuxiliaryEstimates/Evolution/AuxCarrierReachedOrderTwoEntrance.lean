import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow

/-! The order-two harmonic representation of the original carrier entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

set_option maxHeartbeats 5000000 in
/-- An order-45 entrance density is represented in the order-two Taylor
chart. The given cylindrical witnesses and compatible spatial derivatives
are preserved exactly. -/
theorem exists_carrierOrderTwoEntrance
    (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    {Q ε μ B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hB : 0 ≤ B)
    (hV : ∀ j l, Measurable (V j l)) (hG : ∀ k l, Measurable (G k l))
    (hVr : ∀ j, ModeConjugateSymmetric (V j)) (hGr : ∀ k, ModeConjugateSymmetric (G k))
    (hVs : ∀ i j : Index, V (.inl (i,j)) = V (.inl (j,i)))
    (hGs : ∀ b (i j : Index), G (b,.inl (i,j)) = G (b,.inl (j,i)))
    (hz : ∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2)
    (hv : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2)
    (hV₁ : ∀ j, modeSourceNorm 45 1 (V j) ≤ ENNReal.ofReal (B*μ^2))
    (hV₂ : ∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B*μ^2))
    (hG₂ : ∀ k, modeSourceNorm 45 2 (G k) ≤ ENNReal.ofReal (B*μ))
    (hComp : ∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) :
    ∃ a : ReducedComponent → HarmonicLp 1,
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) ∧
      (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) ∧
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity 2 (a j) p.1 p.2) ∧
      (∀ j, ‖a j‖ ≤ B*μ) ∧ (∀ j, modeSourceNorm 1 1 (sourceDensity 2 (a j)) < ∞) ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2)) ∧
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B*μ)) ∧
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) ∧
      (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B) := by
  have hVtop j : modeSourceNorm 2 1 (V j) < ∞ :=
    ((modeSourceNorm_order_mono (show 2 ≤ 45 by decide) 1 (V j)).trans (hV₁ j)).trans_lt ENNReal.ofReal_lt_top
  let a (j : ReducedComponent) : HarmonicLp 1 := sourceOfMode (hVtop j)
  have ha j l : sourceDensity 2 (a j) l =ᵐ[volume] V j l := sourceDensity_sourceOfMode _ l
  have hZ j : ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity 2 (a j) p.1 p.2 :=
    (hz j).trans (cylinder_ae_of_mode (sourceDensity_measurable 2 (a j)) (hV j) (ha j)).symm
  have hNorm j : ‖a j‖ ≤ B*μ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hμ)).mp
    rw [ofReal_norm, show a j = sourceOfMode (hVtop j) from rfl, enorm_sourceOfMode]
    exact ((modeSourceNorm_order_mono (show 2 ≤ 45 by decide) 1 (V j)).trans (hV₁ j)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_of_le_one_left hμ hμ₁) hB))
  refine ⟨a,ha,fun j => modeConjugateSymmetric_congr (ha j) (hVr j),?_,?_,?_,hZ,hNorm,?_,?_,?_,?_,?_⟩
  · intro i j
    apply source_eq_of_density_ae (s := 2)
    intro l
    have he := ha (.inl (i,j)) l
    rw [hVs i j] at he
    exact he.trans (ha (.inl (j,i)) l).symm
  · intro k
    apply (cylinderRealityReflection_eq_iff _).mpr
    exact modeConjugateSymmetric_congr (cylinder_ae_section (hv k)) (hGr k)
  · intro b i j
    apply Lp.ext
    filter_upwards [hv (b,.inl (i,j)),hv (b,.inl (j,i))] with p hl hr
    rw [hl,hr,hGs b i j]
  · intro j
    rw [modeSourceNorm_congr_ae (ha j)]
    exact ((modeSourceNorm_order_mono (show 1 ≤ 45 by decide) 1 (V j)).trans (hV₁ j)).trans_lt
      ENNReal.ofReal_lt_top
  · intro j
    have he : cylinderRescaledMode ε 5 (sourceDensity 2 (a j)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε 5 (fun l ξ => z₀ j (l,ξ)) := by
      filter_upwards [hZ j] with p hp
      simp only [cylinderRescaledMode, hp]
    unfold carrierRescaledNorm
    rw [eLpNorm_congr_ae he]
    exact (carrierRescaledNorm_entranceMode_le hε hε₁ (show 2*5 ≤ 45 by decide) (z₀ j)
      (hV j) (hz j)).trans (hV₂ j)
  · intro k
    exact (carrierRescaledNorm_entranceMode_le hε hε₁ (show 2*5 ≤ 45 by decide) (v₀ k)
      (hG k) (hv k)).trans (hG₂ k)
  · exact fun i j => phaseModeDerivative_entrance_ae_of_cutoff_compatible
      2 Q (a j) i (z₀ j) (v₀ (i.succ,j)) (hZ j) (fun n => hComp n i j)
  · intro i j
    have he : cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode 4 (G (i.succ,j)) := by
      filter_upwards [hv (i.succ,j)] with p hp
      simp only [cylinderWeightedMode,hp]
    rw [eLpNorm_congr_ae he]
    exact ((cylinderL2_le_modeSourceNorm_two 4 (hG (i.succ,j))).trans
      ((modeSourceNorm_order_mono (show 2*4 ≤ 45 by decide) 2 _).trans (hG₂ (i.succ,j)))).trans
        (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hB hμ₁))

end QG.Scalar.Geometry.AuxiliaryPrice
