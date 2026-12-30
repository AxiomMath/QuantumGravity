import QG.Scalar.Fields.Flight.Screen.FlightFrameMirror
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinarySlots

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

theorem flight_frame_reflected {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ (N q : ℕ) (K : ℝ) (y p : Space3)
      (H : Axis → Axis → 𝓢(Space3, ℂ)), (∀ i j, H i j ∈ U) →
      let m := pilotGrazingSpectrum N q K y p H
      let u := fun k => radialMeshFibreProjection k (m k)
      ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
        let w := pilotGrazingSpectrum N q K y (-p) G
        realMate m = w ∧ realMate u = fun k => radialMeshFibreProjection k (w k) := by
  let W : 𝓢(Space3, ℂ) →L[ℝ] 𝓢(Space3, ℂ) :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hW (f : 𝓢(Space3, ℂ)) (x : Space3) : W f x = conj (f x) := rfl
  have hFourier (f : 𝓢(Space3, ℂ)) (k : Space3) :
      conj (faceFlatComplexFourier f (-k)) = faceFlatComplexFourier (W f) k := by
    rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply,
      map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul, hW]
  have hPhase (k y : Space3) : conj (grazingCarrierPhase k y) = grazingCarrierPhase (-k) y := by
    simp only [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]
  refine ⟨W '' U, hU.image W.continuous, ?_⟩
  intro N q K y p H hH m u
  let G (i j : Axis) := W (H i j)
  refine ⟨G, fun i j => ⟨H i j, hH i j, rfl⟩, ?_⟩
  let w := pilotGrazingSpectrum N q K y (-p) G
  have hRaw : realMate m = w := by
    funext k a
    rcases a with ⟨i,j⟩ | ⟨⟩
    · have hMomentum : (Real.sqrt K)⁻¹ • (-k - K • p) = -((Real.sqrt K)⁻¹ • (k - K • (-p))) := by
        simp only [smul_neg, sub_eq_add_neg, neg_neg, smul_add, neg_add_rev]
        abel
      simp only [realMate, m, w, pilotGrazingSpectrum, Sum.elim_inl, neg_neg, map_mul,
        Complex.conj_ofReal, map_pow, map_natCast, hPhase, hMomentum, hFourier, G]
    · simp only [realMate, m, w, pilotGrazingSpectrum, Sum.elim_inr, map_zero]
  refine ⟨hRaw, ?_⟩
  change realMate u = fun k => radialMeshFibreProjection k (w k)
  rw [← hRaw]
  funext k a
  simp only [realMate, u, radialMeshFibreProjection, map_sum, map_mul, screenCoordinate_conj_neg]

end QG.Scalar.Fields
