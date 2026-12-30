import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedInputs

/-! The actual compactly localized reopened data in the compressed Cauchy spaces. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private sourceToCylinder_mode_ae from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
open private divided_rescaled_le_modeSourceNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedNegative
open private modeConjugateSymmetric_congr from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

/-- Use the same bump for the frozen Taylor source, the cylindrical
position and every cylindrical rate. The affine constraint on the
spatial rows holds at every cutoff. On the inner ball the entire
physical Cauchy jet is the prescribed changed jet. -/
theorem exists_reopenedLocalized_projectedEntrance {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K < (∞ : ℝ≥0∞), ∀ (o : Space3) (β : ContDiffBump o),
      β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
      B < ∞ → W < ∞ →
      ∃ (A : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
        (v₀ : ReducedRate → CylinderL2),
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (A j))) ∧
      (∀ k, cylinderRealityReflection (v₀ k) = v₀ k) ∧
      (∀ i j : Index, A (.inl (i,j)) = A (.inl (j,i))) ∧
      (∀ b (i j : Index), v₀ (b,.inl (i,j)) = v₀ (b,.inl (j,i))) ∧
      (∀ j l, (fun ξ => z₀ j (l,ξ)) =ᵐ[volume] sourceDensity 2 (A j) l) ∧
      (∀ k, modeSourceNorm 20 1 (fun l ξ => v₀ k (l,ξ)) ≤ K*(B+W)) ∧
      (∀ b j l, (fun ξ => v₀ (b.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q b (sourceDensity 2 (A j)) l) ∧
      (∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
      (∀ j, modeSourceNorm 20 1 (sourceDensity 2 (A j)) ≤ K*B) ∧
      (∀ j {ε : ℝ}, |ε| ≤ 1 → eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => z₀ j (l,ξ)))
        2 phaseFrequencyMeasure ≤ K*B) ∧
      (∀ k {ε : ℝ}, |ε| ≤ 1 → ∀ m ≤ 10, eLpNorm (cylinderRescaledMode ε m (fun l ξ => v₀ k (l,ξ)))
        2 phaseFrequencyMeasure ≤ K*(B+W)) ∧
      (∀ j {ε : ℝ}, |ε| ≤ 1 → carrierRescaledNorm ε 5 (sourceDensity 2 (A j)) ≤ K*B) ∧
      (∀ j, (fun p : PhaseFrequency => sourceDensity 2 (A j) p.1 p.2) =ᵐ[phaseFrequencyMeasure]
        fun p => localCarrierMode (carrierBumpFourier β) (E.config j) p.1 p.2) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p =>
        Fin.cases (motive := fun _ => ModeDensity)
          (localCarrierMode (carrierBumpFourier β) (E.rate (0,k.2)))
          (fun i => phaseModeDerivative Q i
            (localCarrierMode (carrierBumpFourier β) (E.config k.2))) k.1 p.1 p.2) ∧
      ∀ θ x, x ∈ Metric.ball o rIn →
        (∀ j, evalMode Q (sourceDensity 2 (A j)) θ x =
          (carrierField (E.extension θ) j (τ,x) : ℂ)) ∧
        (∀ k, evalMode Q (fun l ξ => v₀ k (l,ξ)) θ x =
          (d4 (carrierField (E.extension θ) k.2) k.1 (τ,x) : ℂ)) := by
  obtain ⟨K,hK,hLocal⟩ := exists_reopenedLocalized_fourier_entrance hIn hOut
  refine ⟨K,hK,?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W E hB hW
  let V (j : ReducedComponent) := localCarrierMode (carrierBumpFourier β) (E.config j)
  let G (k : ReducedRate) := Fin.cases (motive := fun _ => ModeDensity)
    (localCarrierMode (carrierBumpFourier β) (E.rate (0,k.2)))
    (fun i => phaseModeDerivative Q i (V k.2)) k.1
  obtain ⟨hVm,hGm,hVr,hGr,hVPrice,hGPrice,hRead⟩ := hLocal o β hβIn hβOut E hB hW
  have hV₁ j : modeSourceNorm 2 1 (V j) < ∞ :=
    (modeSourceNorm_order_mono (by decide : 2 ≤ 20) 1 _).trans_lt
      ((hVPrice j 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK hB))
  have hV₂ j : modeSourceNorm 20 2 (V j) < ∞ :=
    (hVPrice j 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top hK hB)
  have hG₂ k : modeSourceNorm 20 2 (G k) < ∞ :=
    (hGPrice k 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨hB,hW⟩))
  let A j := sourceOfMode (hV₁ j)
  let z₀ j := sourceToCylinder 20 (sourceOfMode (hV₂ j))
  let v₀ k := sourceToCylinder 20 (sourceOfMode (hG₂ k))
  have hA j l : sourceDensity 2 (A j) l =ᵐ[volume] V j l := sourceDensity_sourceOfMode (hV₁ j) l
  have hZ j := sourceToCylinder_mode_ae 20 (hVm j) (hV₂ j)
  have hU k := sourceToCylinder_mode_ae 20 (hGm k) (hG₂ k)
  let R := E.reducedInputs hB hW
  have hVs (i j : Index) : V (.inl (i,j)) = V (.inl (j,i)) := by
    refine normalizedModeProduct_congr_ae (fun _ => EventuallyEq.rfl) (fun l => ?_)
    have h₁ := R.config_ae (.inl (i,j)) l
    rw [R.config_symm i j] at h₁
    exact h₁.symm.trans (R.config_ae (.inl (j,i)) l)
  have hGs (b i j : Index) : G (b,.inl (i,j)) = G (b,.inl (j,i)) := by
    refine Fin.cases ?_ (fun d => ?_) b
    · refine normalizedModeProduct_congr_ae (fun _ => EventuallyEq.rfl) (fun l => ?_)
      have h₁ := cylinder_ae_section (R.rate_ae (0,.inl (i,j))) l
      have h₂ := cylinder_ae_section (R.rate_ae (0,.inl (j,i))) l
      rw [R.rate_symm 0 i j] at h₁
      exact h₁.symm.trans h₂
    · change phaseModeDerivative Q d (V (.inl (i,j))) = phaseModeDerivative Q d (V (.inl (j,i)))
      rw [hVs i j]
  refine ⟨A,z₀,v₀,fun j => modeConjugateSymmetric_congr (hA j) (hVr j),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    exact (cylinderRealityReflection_eq_iff _).mpr
      (modeConjugateSymmetric_congr (cylinder_ae_section (hU k)) (hGr k))
  · intro i j
    apply source_eq_of_density_ae (s := 2)
    intro l
    exact (hA (.inl (i,j)) l).trans (by rw [hVs]; exact (hA (.inl (j,i)) l).symm)
  · intro b i j
    apply Lp.ext
    refine (hU (b,.inl (i,j))).trans ?_
    change (fun p => G (b,.inl (i,j)) p.1 p.2) =ᵐ[phaseFrequencyMeasure] ⇑(v₀ (b,.inl (j,i)))
    rw [hGs b i j]
    exact (hU (b,.inl (j,i))).symm
  · intro j l
    exact (cylinder_ae_section (hZ j) l).trans (hA j l).symm
  · intro k
    rw [modeSourceNorm_congr_ae (cylinder_ae_section (hU k))]
    exact hGPrice k 1 (Or.inl rfl)
  · intro b j l
    refine (cylinder_ae_section (hU (b.succ,j)) l).trans ?_
    filter_upwards [hA j l] with ξ hξ
    change phaseModeDerivative Q b (V j) l ξ = phaseModeDerivative Q b (sourceDensity 2 (A j)) l ξ
    simp only [phaseModeDerivative,hξ]
  · intro n i j
    exact cylinderCut_entranceGradient 20 n Q i (hVm j) (hV₂ j) (hG₂ (i.succ,j))
  · intro j
    rw [modeSourceNorm_congr_ae (hA j)]
    exact hVPrice j 1 (Or.inl rfl)
  · intro j ε hε
    have he : cylinderRescaledMode ε 5 (fun l ξ => z₀ j (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε 5 (V j) := by
      filter_upwards [hZ j] with p hp
      change z₀ j (p.1,p.2) = V j p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    rw [eLpNorm_congr_ae he]
    exact (divided_rescaled_le_modeSourceNorm hε 5 (hVm j)).trans
      ((modeSourceNorm_order_mono (by decide : 2*5 ≤ 20) 2 _).trans (hVPrice j 2 (Or.inr rfl)))
  · intro k ε hε m hm
    have he : cylinderRescaledMode ε m (fun l ξ => v₀ k (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (G k) := by
      filter_upwards [hU k] with p hp
      change v₀ k (p.1,p.2) = G k p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    rw [eLpNorm_congr_ae he]
    exact (divided_rescaled_le_modeSourceNorm hε m (hGm k)).trans
      ((modeSourceNorm_order_mono (by omega : 2*m ≤ 20) 2 _).trans (hGPrice k 2 (Or.inr rfl)))
  · intro j ε hε
    have he : cylinderRescaledMode ε 5 (sourceDensity 2 (A j)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε 5 (V j) := by
      filter_upwards [cylinder_ae_of_mode (sourceDensity_measurable 2 (A j)) (hVm j) (hA j)] with p hp
      change sourceDensity 2 (A j) p.1 p.2 = V j p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    change eLpNorm (cylinderRescaledMode ε 5 (sourceDensity 2 (A j))) 2 phaseFrequencyMeasure ≤ K*B
    rw [eLpNorm_congr_ae he]
    exact (divided_rescaled_le_modeSourceNorm hε 5 (hVm j)).trans
      ((modeSourceNorm_order_mono (by decide : 2*5 ≤ 20) 2 _).trans (hVPrice j 2 (Or.inr rfl)))
  · intro j
    exact cylinder_ae_of_mode (sourceDensity_measurable 2 (A j)) (hVm j) (hA j)
  · exact hU
  · intro θ x hx
    exact ⟨fun j => (evalMode_congr_ae Q θ x (hA j)).trans ((hRead θ x hx).1 j),
      fun k => (evalMode_congr_ae Q θ x (cylinder_ae_section (hU k))).trans ((hRead θ x hx).2 k)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
