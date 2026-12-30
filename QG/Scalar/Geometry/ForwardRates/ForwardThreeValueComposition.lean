import QG.Scalar.Geometry.MassVariation.MassRayUniformValueComposition
import QG.Scalar.Geometry.MassVariation.MassRayUniformBoundedComposition
import QG.Scalar.Geometry.MassVariation.MassRayUniformLoadProducts
import QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition

/-! Uniform bounds for the composed ADM value jets. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_prodMk from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private boundedPair boundedPair_apply span_smooth_fderiv spatialDirection_comp boundedFieldToLpTop
  from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

private local instance uniformValueSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {S : ι → Set X} {n : ℕ} [Fact (UniqueDiffOn ℝ U)]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open private uniform_bounded_mul_six_word from QG.Scalar.Geometry.MassVariation.MassRayUniformValueComposition

private theorem threeUniformBounded_lpTop {f : ι → X → Function3}
    (h : HasUniformBoundedRepresentative n U S f) : HasUniformLpRepresentative n U S ∞ f := by
  obtain ⟨F,hF,hrep⟩ := h
  refine HasUniformLpRepresentative.clm hF boundedFieldToLpTop fun t z hz => ?_
  rw [← hrep t z hz]
  exact (F t z).memLp_top.coeFn_toLp

variable [FiniteDimensional ℝ E]

/-- Uniform parameter derivatives of the two kinds of ADM value jets. -/
structure ThreeUniformValueCoefficient (n : ℕ) (U : Set X) (S : ι → Set X)
    (f : ι → X → Function3) : Prop where
  top : ∀ l : List Axis, l.length ≤ 2 → HasUniformLpRepresentative n U S ∞
    (fun t z => spatialDerivative (f t z) l)
  six : ∀ l : List Axis, l.length = 3 → HasUniformLpRepresentative n U S 6
    (fun t z => spatialDerivative (f t z) l)

/-- A smooth finite-dimensional coefficient has all the strong value jet
maps. At the top order, peel off the innermost derivative first. The
differentiated value factor always has positive order and uses L⁶.
The derivatives of the coefficient differential have order at most three
and use the supremum norm. -/
theorem threeUniformValueCoefficient_comp (f : E → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (v : ι → X → Space3 → E) (hv : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (v t z))
    (hTop : ∀ l : List Axis, l.length ≤ 2 →
      HasUniformBoundedRepresentative n U S (fun t z => spatialDifferentialWord (v t z) l))
    (h₆ : ∀ (l : List Axis), 0 < l.length → l.length ≤ 3 → ∀ L : E →L[ℝ] ℝ,
      HasUniformLpRepresentative n U S 6 (fun t z => L ∘ spatialDifferentialWord (v t z) l)) :
    ThreeUniformValueCoefficient n U S (fun t z => f ∘ v t z) := by
  constructor
  · intro l hl
    exact threeUniformBounded_lpTop (uniformBoundedComposition_spatialWord hf l v hv (fun k hk => hTop k (hk.trans hl)))
  · intro l hl
    rcases l.eq_nil_or_concat' with rfl | ⟨l,i,rfl⟩
    · simp at hl
    have hlen : l.length ≤ 2 := by simp at hl; omega
    let b := Module.finBasis ℝ E
    let e (j : Fin (Module.finrank ℝ E)) := LinearMap.toContinuousLinearMap (b.coord j)
    let C (j : Fin (Module.finrank ℝ E)) (p : E) := fderiv ℝ f p (b j)
    let D (j : Fin (Module.finrank ℝ E)) (t : ι) (z : X) := e j ∘ spatialDirection i (v t z)
    have hC (j) (m : ℕ) : ContDiff ℝ m (C j) := (span_smooth_fderiv hf m).clm_apply contDiff_const
    have hD (j) (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (D j t z) :=
      (e j).contDiff.comp (spatialDifferentialWord_smooth (hv t z hz) [i] m)
    let M (j : Fin (Module.finrank ℝ E)) (t : ι) (z : X) : Function3 := fun x => C j (v t z x) * D j t z x
    have hM (j) (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (M j t z) :=
      ((hC j m).comp (hv t z hz m)).mul (hD j t z hz m)
    have hterm (j) : HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (M j t z) l) :=
      uniform_bounded_mul_six_word l (fun t z hz m => (hC j m).comp (hv t z hz m)) (hD j)
        (fun k hk => threeUniformBounded_lpTop (uniformBoundedComposition_spatialWord (hC j) k v hv
          (fun w hw => hTop w ((hw.trans hk).trans hlen))))
        (fun k hk => by
          refine (h₆ (k ++ [i]) (by simp) (by simp; omega) (e j)).congr_on fun t z hz => ?_
          have hword := spatialDifferentialWord_clm (e j)
            (spatialDifferentialWord_smooth (hv t z hz) [i]) k
          have happend : spatialDifferentialWord (v t z) (k ++ [i]) =
              spatialDifferentialWord (spatialDifferentialWord (v t z) [i]) k := by
            simp only [spatialDifferentialWord, List.foldr_append]
          rw [happend]
          exact hword.symm)
    have H := HasUniformLpRepresentative.spatialWord_sum l hM hterm
    refine H.congr_on fun t z hz => ?_
    simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    change spatialDifferentialWord (∑ j, M j t z) l =
      spatialDifferentialWord (spatialDirection i (f ∘ v t z)) l
    rw [spatialDirection_comp i (hv t z hz 1) (hf 1)]
    congr 1
    funext x
    rw [Finset.sum_apply]
    let L := fderiv ℝ f (v t z x)
    let w := spatialDirection i (v t z) x
    change (∑ j, L (b j) * b.repr w j) = L w
    conv_rhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

end QG.Scalar.Geometry.Dirichlet
