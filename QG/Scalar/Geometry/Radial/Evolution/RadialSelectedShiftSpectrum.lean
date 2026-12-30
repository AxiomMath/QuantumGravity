import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricDirection
import QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrumPrice
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutedShift

/-! Fourier readout of the actual selected shift strain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private radial_inverseReal_continuous from QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- The shift spectrum is taken on the selected Dirichlet tangent itself.
Its symmetric-gradient slot agrees with the L² angular transform of
the physical strain and pays six commutes from the tangent estimate. -/
theorem tangent_shift_spectrum_priced (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ Y : Space3 → Axis → ℂ,
      (∀ i, Measurable (fun k => Y k i) ∧ Integrable (fun k => Y k i) ∧
        tangentShift r i = inverseReal (fun k => Y k i)) ∧
      (∀ i j, ∃ H : SpatialLpJets 2 6 (tangentShiftStrain r i j),
        (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
          slotFourier (tangentShiftStrain r i j) H.value ∧
        tangentShiftStrain r i j = inverseReal (fun k => radialNativeShiftStrain Y k (tt i j))) ∧
      ∀ a : Component, let S := fun k => (radialScreenWeight 6 k : ℂ) * radialNativeShiftStrain Y k a
        MemLp S 2 volume ∧ lpNorm S 2 volume ≤ B * r.weight := by
  obtain ⟨G, hG, hAux⟩ := continuation_selected_auxiliary_variation_prices A hK hC
  let B : ℝ := 2^6 * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^6)) * (G+G)
  refine ⟨B, by dsimp only [B]; positivity, fun r => ?_⟩
  have hSlot (i : Axis) := hAux r.t r.ht r.w r.hw r.v r.hv
    (fun q x => r.jet q [] (by simp) x) (true, some i)
  have hV (i j : Axis) : RadialRateJets (G * r.weight) (partialD (r.tangentShift i) j) :=
    (hSlot i).2 j
  have H (i j : Axis) : SpatialLpJets 2 6 (partialD (r.tangentShift i) j) :=
    ⟨(hV i j).smooth, fun a ha => ((hV i j).bound a ha).1⟩
  have hEnd (i : Axis) : Tendsto (r.tangentShift i) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [tangentShift, nativeAuxiliaryIncrement_slot]
    change Tendsto (scalarValue · (dirichletForget (by decide) (r.v (true, some i))))
      (Bornology.cobounded Space3) (𝓝 0)
    exact scalarValue_tendsto _
  have hSmooth (i : Axis) : ContDiff ℝ 2 (r.tangentShift i) := (hSlot i).1.smooth 2
  have hExists (i : Axis) := radial_homogeneous_spectrum (hSmooth i) (hEnd i)
    (fun j => (H i j).lower (by decide))
  choose y hy hy₁ _ hyEq hyGrad using hExists
  let Y (k : Space3) (i : Axis) := y i k
  have hStrain (i j : Axis) : RadialRateJets ((G+G) * r.weight) (r.tangentShiftStrain i j) := by
    rw [add_mul]
    exact (hV j i).add (hV i j)
  have HStrain (i j : Axis) : SpatialLpJets 2 6 (r.tangentShiftStrain i j) :=
    ⟨(hStrain i j).smooth, fun a ha => ((hStrain i j).bound a ha).1⟩
  have hSpec (i j : Axis) :
      (fun k => radialNativeShiftStrain Y k (tt i j)) =ᵐ[volume]
        slotFourier (r.tangentShiftStrain i j) (HStrain i j).value := by
    have he := slotFourier_add_scaled (HStrain i j).value (H j i).value (H i j).value 1
      (fun x => by simp only [tangentShiftStrain, Pi.add_apply, one_mul])
    filter_upwards [he, hyGrad j i, hyGrad i j] with k h h₁ h₂
    rw [h, ← h₁, ← h₂]
    simp only [radialNativeShiftStrain, tt, Sum.elim_inl, Complex.ofReal_one, one_mul, Y, derivWeight]
    ring
  refine ⟨Y, fun i => ⟨hy i, hy₁ i, hyEq i⟩, ?_, ?_⟩
  · intro i j
    refine ⟨HStrain i j, hSpec i j, ?_⟩
    have hInt := slotFourier_integrable ((HStrain i j).lower (by decide : 2 ≤ 6))
    have hInt' := hInt.congr (hSpec i j).symm
    have hInv := slotFourier_inverse_ae ((HStrain i j).lower (by decide : 1 ≤ 6)) hInt' (hSpec i j).symm
    exact Measure.eq_of_ae_eq hInv ((hStrain i j).smooth 0).continuous
      (radial_inverseReal_continuous hInt')
  · intro a
    rcases a with ⟨i,j⟩ | a
    · let S (k : Space3) := (radialScreenWeight 6 k : ℂ) * radialNativeShiftStrain Y k (tt i j)
      let s (k : Space3) := (1 + ‖k‖)^6 * ‖slotFourier (r.tangentShiftStrain i j) (HStrain i j).value k‖
      have hMeas : AEStronglyMeasurable S volume := by
        have hY (i : Axis) : Measurable (fun k => Y k i) := hy i
        simp only [S, radialScreenWeight, radialNativeShiftStrain, tt, Sum.elim_inl]
        fun_prop
      have he : (fun k => ‖S k‖) =ᵐ[volume] s := by
        filter_upwards [hSpec i j] with k hk
        dsimp only [S, s, radialScreenWeight]
        rw [hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hPrice := radial_ordinary_spectrum_price (HStrain i j) (fun a ha => ((hStrain i j).bound a ha).2)
      refine ⟨(memLp_norm_iff hMeas).mp (hPrice.1.ae_eq he.symm), ?_⟩
      change lpNorm S 2 volume ≤ B * r.weight
      rw [← lpNorm_norm hMeas, ← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
      exact hPrice.2.trans_eq (by dsimp only [B]; ring)
    · have hZero : (fun k => (radialScreenWeight 6 k : ℂ) *
          radialNativeShiftStrain Y k (.inr a)) = 0 := by
        funext k
        simp [radialNativeShiftStrain]
      rw [hZero]
      dsimp only
      rw [lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg (by dsimp only [B]; positivity) r.weight_nonneg⟩

end SelectedScalarDirection
end QG.Scalar.Geometry.Dirichlet
