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

/-- A family of spatially bounded continuous representatives with uniform
parameter derivatives up to the prescribed finite order. -/
def HasUniformBoundedRepresentative (n : ℕ) (U : Set X) (S : ι → Set X)
    (f : ι → X → Space3 → E) : Prop :=
  ∃ F : ι → X → (Space3 →ᵇ E), UniformFrechetBounds n U F ∧
    ∀ t z, z ∈ S t → ⇑(F t z) = f t z

private theorem HasUniformBoundedRepresentative.pair {f : ι → X → Space3 → E}
    {g : ι → X → Space3 → F}
    (hf : HasUniformBoundedRepresentative n U S f) (hg : HasUniformBoundedRepresentative n U S g) :
    HasUniformBoundedRepresentative n U S (fun t z x => (f t z x,g t z x)) := by
  obtain ⟨A,hA,ra⟩ := hf
  obtain ⟨B,hB,rb⟩ := hg
  have hU : UniqueDiffOn ℝ U := Fact.out
  have h₁ := hA.clm hU ((ContinuousLinearMap.inl ℝ E F).compLeftContinuousBounded Space3)
  have h₂ := hB.clm hU ((ContinuousLinearMap.inr ℝ E F).compLeftContinuousBounded Space3)
  refine ⟨fun t z => boundedPair (A t z) (B t z), h₁.add h₂ hU, fun t z hz => ?_⟩
  funext x
  rw [boundedPair_apply, congrFun (ra t z hz) x, congrFun (rb t z hz) x]

private theorem HasUniformBoundedRepresentative.lpTop {f : ι → X → Function3}
    (h : HasUniformBoundedRepresentative n U S f) : HasUniformLpRepresentative n U S ∞ f := by
  obtain ⟨F,hF,hrep⟩ := h
  refine HasUniformLpRepresentative.clm hF boundedFieldToLpTop fun t z hz => ?_
  rw [← hrep t z hz]
  exact (F t z).memLp_top.coeFn_toLp

variable [FiniteDimensional ℝ E]

/-- Uniform parameter derivatives of the two kinds of ADM value jets. -/
structure UniformValueCoefficient (n : ℕ) (U : Set X) (S : ι → Set X)
    (f : ι → X → Function3) : Prop where
  top : ∀ l : List Axis, l.length ≤ 5 → HasUniformLpRepresentative n U S ∞
    (fun t z => spatialDerivative (f t z) l)
  six : ∀ l : List Axis, l.length = 6 → HasUniformLpRepresentative n U S 6
    (fun t z => spatialDerivative (f t z) l)

/-- Bounded ordered jets are preserved by smooth finite-dimensional
composition. The proof differentiates the finite-dimensional coefficient
on the pair of the value and its Cartesian derivative. -/
theorem uniformBoundedComposition_spatialWord {f : E → F} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (a : List Axis) (v : ι → X → Space3 → E)
    (hv : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (v t z))
    (hrep : ∀ l : List Axis, l.length ≤ a.length →
      HasUniformBoundedRepresentative n U S (fun t z => spatialDifferentialWord (v t z) l)) :
    HasUniformBoundedRepresentative n U S
      (fun t z => spatialDifferentialWord (f ∘ v t z) a) := by
  induction a using List.reverseRecOn generalizing E F with
  | nil =>
    obtain ⟨V,hV,hrepV⟩ := hrep [] le_rfl
    refine ⟨fun t z => boundedComposition f (hf 0).continuous (V t z),
      hV.boundedComposition (Fact.out : UniqueDiffOn ℝ U) hf, fun t z hz => ?_⟩
    change f ∘ ⇑(V t z) = f ∘ v t z
    rw [hrepV t z hz]
    rfl
  | append_singleton a i ih =>
    let W (t : ι) (z : X) (x : Space3) := (v t z x, spatialDirection i (v t z) x)
    let G (p : E × E) := fderiv ℝ f p.1 p.2
    have hG (m : ℕ) : ContDiff ℝ m G :=
      ((span_smooth_fderiv hf m).comp contDiff_fst).clm_apply contDiff_snd
    have hW (t : ι) (z : X) (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (W t z) :=
      (hv t z hz m).prodMk (spatialDifferentialWord_smooth (hv t z hz) [i] m)
    have hB (l : List Axis) (hl : l.length ≤ a.length) :
        HasUniformBoundedRepresentative n U S (fun t z => spatialDifferentialWord (W t z) l) := by
      have h₁ := hrep l (by simp; omega)
      have h₂ := hrep (l ++ [i]) (by simp; omega)
      have hP := h₁.pair h₂
      obtain ⟨B,hB,hre⟩ := hP
      refine ⟨B,hB,fun t z hz => ?_⟩
      rw [hre t z hz]
      have he := spatialDifferentialWord_prodMk (hv t z hz)
        (spatialDifferentialWord_smooth (hv t z hz) [i]) l
      simpa only [W, spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using he.symm
    obtain ⟨B,hB,hBe⟩ := ih hG W hW hB
    refine ⟨B,hB, fun t z hz => ?_⟩
    rw [hBe t z hz]
    simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
    change spatialDifferentialWord (G ∘ W t z) a = spatialDifferentialWord (spatialDirection i (f ∘ v t z)) a
    rw [spatialDirection_comp i (hv t z hz 1) (hf 1)]
    rfl


private theorem uniform_bounded_mul_six_word {f g : ι → X → Function3} (a : List Axis)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (hTop : ∀ b : List Axis, b.length ≤ a.length →
      HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) b))
    (h₆ : ∀ b : List Axis, b.length ≤ a.length →
      HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (g t z) b)) :
    HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (fun x => f t z x * g t z x) a) := by
  let L := productLists a
  let T (i : Fin L.length) (t : ι) (z : X) := fun x =>
    spatialDerivative (f t z) L[i].1 x * spatialDerivative (g t z) L[i].2 x
  have hT (i : Fin L.length) : HasUniformLpRepresentative n U S 6 (T i) := by
    have hm := productLists_spec (List.getElem_mem (l := L) i.isLt)
    exact HasUniformLpRepresentative.mul (hTop L[i].1 hm.1.length_le) (h₆ L[i].2 hm.2.1.length_le)
  refine (HasUniformLpRepresentative.sum hT).congr_on fun t z hz => ?_
  rw [spatial_product (hf t z hz) (hg t z hz) a]
  simp_rw [sum_map_eq_finset]
  rfl

/-- A smooth finite-dimensional coefficient has all the strong value jet
maps. At the top order, peel off the innermost derivative first. The
differentiated value factor always has positive order and uses L⁶.
The derivatives of the coefficient differential have order at most five
and use the supremum norm. -/
theorem uniformValueCoefficient_comp (f : E → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (v : ι → X → Space3 → E) (hv : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (v t z))
    (hTop : ∀ l : List Axis, l.length ≤ 5 →
      HasUniformBoundedRepresentative n U S (fun t z => spatialDifferentialWord (v t z) l))
    (h₆ : ∀ (l : List Axis), 0 < l.length → l.length ≤ 6 → ∀ L : E →L[ℝ] ℝ,
      HasUniformLpRepresentative n U S 6 (fun t z => L ∘ spatialDifferentialWord (v t z) l)) :
    UniformValueCoefficient n U S (fun t z => f ∘ v t z) := by
  constructor
  · intro l hl
    exact (uniformBoundedComposition_spatialWord hf l v hv (fun k hk => hTop k (hk.trans hl))).lpTop
  · intro l hl
    rcases l.eq_nil_or_concat' with rfl | ⟨l,i,rfl⟩
    · simp at hl
    have hlen : l.length ≤ 5 := by simp at hl; omega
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
        (fun k hk => (uniformBoundedComposition_spatialWord (hC j) k v hv
          (fun w hw => hTop w ((hw.trans hk).trans hlen))).lpTop)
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
