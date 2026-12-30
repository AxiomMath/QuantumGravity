import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory

set_option autoImplicit false

open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

set_option maxHeartbeats 800000 in
theorem flight_frame_mirror :
    ∃ W : 𝓢(Space3, ℂ) → 𝓢(Space3, ℂ),
      (∀ f x, W f x = conj (f x)) ∧
      (∀ f j, schwartzSeminormFamily ℝ Space3 ℂ j (W f) ≤
        schwartzSeminormFamily ℝ Space3 ℂ j f) ∧
      ∀ (f : Component → 𝓢(Space3, ℂ)) (z : Amp),
      (∀ᵐ k ∂volume, z k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)) →
      ∀ᵐ k ∂volume, realMate z k =
        radialMeshFibreProjection k (fun a => faceFlatComplexFourier (W (f a)) k) := by
  let P : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let W : 𝓢(Space3, ℂ) → 𝓢(Space3, ℂ) := SchwartzMap.postcompCLM P
  have hW (f : 𝓢(Space3, ℂ)) (x : Space3) : W f x = conj (f x) := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · intro f j
    rcases j with ⟨m, n⟩
    change SchwartzMap.seminorm ℝ m n (W f) ≤ SchwartzMap.seminorm ℝ m n f
    apply SchwartzMap.seminorm_le_bound ℝ m n _ (apply_nonneg _ _)
    intro x
    have hFun : (W f : Space3 → ℂ) = P ∘ (f : Space3 → ℂ) := rfl
    rw [hFun]
    have hd := P.iteratedFDeriv_comp_left (n := n) (x := x)
      (f.smooth (n : ℕ∞)).contDiffAt le_rfl
    erw [hd]
    have hNorm : ‖P‖ = 1 := Complex.conjCLE_norm
    calc
      _ ≤ ‖x‖ ^ m * (‖P‖ * ‖iteratedFDeriv ℝ n f x‖) :=
        mul_le_mul_of_nonneg_left (P.norm_compContinuousMultilinearMap_le _) (by positivity)
      _ = ‖x‖ ^ m * ‖iteratedFDeriv ℝ n f x‖ := by rw [hNorm, one_mul]
      _ ≤ _ := SchwartzMap.le_seminorm ℝ m n f x
  · have hFourier (f : 𝓢(Space3, ℂ)) (k : Space3) :
        conj (faceFlatComplexFourier f (-k)) = faceFlatComplexFourier (W f) k := by
      rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply,
        map_mul, Complex.conj_ofReal, ← integral_conj]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
          Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul, hW]
    intro f z hz
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hz]
      with k hk
    funext a
    change conj (z (-k) a) = _
    rw [hk]
    simp only [radialMeshFibreProjection, map_sum, map_mul, screenCoordinate_conj_neg, hFourier]

end QG.Scalar.Fields
