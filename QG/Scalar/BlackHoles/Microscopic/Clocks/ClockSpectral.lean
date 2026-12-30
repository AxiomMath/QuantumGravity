import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockBlocks
import QG.Spectral.Continuous
import QG.Spectral.Transport
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The real sine and cosine in the actual clock spectrum give the
operators in the two-copy rotation. -/

noncomputable section

open ContinuousLinearMap MeasureTheory QG.ScalarModel QG.Recognition
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic

open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

/-- A projection reducing the joint clock resolution reduces every bounded
Borel control of that resolution. -/
theorem clockProjection_boundedCommutes (σ : Spectral H X) {Q : Op H}
    (hQ : IsStarProjection Q) (hcut : ∀ U, MeasurableSet U → Commute Q (σ.P U))
    {f : X → ℂ} (hf : IsBoundedBorel f) : Commute Q (σ.bounded f) := by
  let K := Q.range
  have hK : IsClosed (K : Set H.E) := by
    convert isClosed_eq Q.continuous continuous_id using 1
    ext v
    exact ⟨fun ⟨w, hw⟩ => hw ▸ DFunLike.congr_fun hQ.isIdempotentElem w, fun hv => ⟨v, hv⟩⟩
  let : CompleteSpace K := hK.completeSpace_coe
  have he : K.starProjection = Q := (isStarProjection_iff_eq_starProjection_range.mp hQ).2.symm
  have hU : Transported σ σ K.reflection := by
    intro U hU v
    have hc : Q (σ.P U v) = σ.P U (Q v) := DFunLike.congr_fun (hcut U hU).eq v
    simp only [Submodule.reflection_apply, he, map_sub, map_nsmul, hc]
  show Q * σ.bounded f = σ.bounded f * Q
  ext v
  have h := QG.Spectral.transportBounded hU hf v
  simp only [Submodule.reflection_apply, he, map_sub, map_nsmul] at h
  have h₂ : (2 : ℂ) • Q (σ.bounded f v) = (2 : ℂ) • σ.bounded f (Q v) := by
    simpa only [two_smul, two_nsmul] using sub_left_inj.mp h
  exact smul_right_injective (M := H.E) (by norm_num : (2 : ℂ) ≠ 0) h₂

namespace ClockRotationData

/-- Construct the real-angle rotation in the full clock spectral resolution
after compression to the late projection. The Borel assumptions apply to
the actual activated angle on every chart label. -/
def ofSpectral (σ : Spectral H X) (Q I : Op H) (θ : X → ℝ)
    (hQ : IsStarProjection Q) (hI : I.adjoint * I = Q) (hQI : Q * I = 0)
    (hcut : ∀ U, MeasurableSet U → Commute Q (σ.P U))
    (hC : IsBoundedBorel (fun t => (Real.cos (θ t) : ℂ)))
    (hS : IsBoundedBorel (fun t => (Real.sin (θ t) : ℂ))) :
    ClockRotationData H := by
  let c : X → ℂ := fun t => (Real.cos (θ t) : ℂ)
  let s : X → ℂ := fun t => (Real.sin (θ t) : ℂ)
  let C := σ.bounded c
  let S := σ.bounded s
  have hQQ : Q * Q = Q := hQ.isIdempotentElem
  have hQC : Commute Q C := clockProjection_boundedCommutes σ hQ hcut hC
  have hQS : Commute Q S := clockProjection_boundedCommutes σ hQ hcut hS
  have hMul {f g : X → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
      σ.bounded f * σ.bounded g = σ.bounded (f * g) :=
    ContinuousLinearMap.ext (boundedMul σ hf hg)
  have hCS : Commute C S := by
    show σ.bounded c * σ.bounded s = σ.bounded s * σ.bounded c
    rw [hMul hC hS, hMul hS hC, mul_comm]
  have hC' : IsSelfAdjoint C := by
    change (σ.bounded c).adjoint = σ.bounded c
    rw [boundedAdj σ hC]
    congr 1
    funext t
    exact Complex.conj_ofReal _
  have hS' : IsSelfAdjoint S := by
    change (σ.bounded s).adjoint = σ.bounded s
    rw [boundedAdj σ hS]
    congr 1
    funext t
    exact Complex.conj_ofReal _
  have hone : C * C + S * S = 1 := by
    have hsym : c * c + s * s = 1 := by
      funext t
      change (Real.cos (θ t) : ℂ) * (Real.cos (θ t) : ℂ) +
        (Real.sin (θ t) : ℂ) * (Real.sin (θ t) : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact_mod_cast (by simpa only [pow_two, add_comm] using Real.sin_sq_add_cos_sq (θ t) :
        Real.cos (θ t) * Real.cos (θ t) + Real.sin (θ t) * Real.sin (θ t) = 1)
    change σ.bounded c * σ.bounded c + σ.bounded s * σ.bounded s = 1
    rw [hMul hC hC, hMul hS hS]
    ext v
    rw [add_apply, ← boundedAdd σ (bbMul hC hC) (bbMul hS hS), hsym, boundedOne,
      one_apply_eq_self]
  have pack (A B : Op H) (hB : Commute Q B) : (A * Q) * (B * Q) = (A * B) * Q := by
    rw [mul_assoc A Q, ← mul_assoc Q, hB.eq, mul_assoc B Q, hQQ, ← mul_assoc A B]
  refine
    { source := Q
      sourceProjection := hQ
      image := I
      imageSource := hI
      imageApart := hQI
      cosine := C * Q
      sine := S * Q
      cosineSelfAdjoint := ?_
      sineSelfAdjoint := ?_
      cosineSupported := by rw [mul_assoc, hQQ]
      sineSupported := by rw [mul_assoc, hQQ]
      commutation := ?_
      circle := ?_ }
  · change star (C * Q) = C * Q
    rw [star_mul, hQ.isSelfAdjoint.star_eq, hC'.star_eq, hQC.eq]
  · change star (S * Q) = S * Q
    rw [star_mul, hQ.isSelfAdjoint.star_eq, hS'.star_eq, hQS.eq]
  · show (C * Q) * (S * Q) = (S * Q) * (C * Q)
    rw [pack _ _ hQS, pack _ _ hQC, hCS.eq]
  · rw [pack _ _ hQC, pack _ _ hQS, ← add_mul, hone, one_mul]

end ClockRotationData

end QG.Scalar.Microscopic
