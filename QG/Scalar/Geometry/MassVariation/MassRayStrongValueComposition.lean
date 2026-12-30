import QG.Scalar.Geometry.MassVariation.MassRayBoundedComposition
import QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Smooth ordered value coefficients. The lower words are controlled
in the supremum norm and the top word in spatial Lebesgue L⁶. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_prodMk from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U S : Set X} {n : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth dependence in the bounded continuous representative space. -/
def HasSmoothBoundedRepresentative (n : ℕ) (U S : Set X) (f : X → Space3 → E) : Prop :=
  ∃ F : X → (Space3 →ᵇ E), ContDiffOn ℝ n F U ∧
    ∀ z ∈ S, ⇑(F z) = f z

private def boundedPair (A : Space3 →ᵇ E) (B : Space3 →ᵇ F) : Space3 →ᵇ (E × F) :=
  (ContinuousLinearMap.inl ℝ E F).compLeftContinuousBounded Space3 A +
    (ContinuousLinearMap.inr ℝ E F).compLeftContinuousBounded Space3 B

private theorem boundedPair_apply (A : Space3 →ᵇ E) (B : Space3 →ᵇ F) (x : Space3) :
    boundedPair A B x = (A x, B x) := by simp [boundedPair]

private theorem HasSmoothBoundedRepresentative.pair {f : X → Space3 → E} {g : X → Space3 → F}
    (hf : HasSmoothBoundedRepresentative n U S f) (hg : HasSmoothBoundedRepresentative n U S g) :
    HasSmoothBoundedRepresentative n U S (fun z x => (f z x,g z x)) := by
  obtain ⟨A,hA,ra⟩ := hf
  obtain ⟨B,hB,rb⟩ := hg
  have h₁ := ((ContinuousLinearMap.inl ℝ E F).compLeftContinuousBounded Space3).contDiff.comp_contDiffOn hA
  have h₂ := ((ContinuousLinearMap.inr ℝ E F).compLeftContinuousBounded Space3).contDiff.comp_contDiffOn hB
  exact ⟨fun z => boundedPair (A z) (B z), h₁.add h₂, fun z hz => by
    funext x
    rw [boundedPair_apply, congrFun (ra z hz) x, congrFun (rb z hz) x]⟩

private theorem span_smooth_fderiv {f : E → F} (hf : ∀ n : ℕ, ContDiff ℝ n f) (m : ℕ) :
    ContDiff ℝ m (fderiv ℝ f) := (hf (m+1)).fderiv_right (by norm_cast)

private theorem spatialDirection_comp {v : Space3 → E} {f : E → F} (i : Axis)
    (hv : ContDiff ℝ 1 v) (hf : ContDiff ℝ 1 f) :
    spatialDirection i (f ∘ v) = fun x => fderiv ℝ f (v x) (spatialDirection i v x) := by
  funext x
  simp only [spatialDirection, fderiv_comp x (hf.differentiable one_ne_zero (v x))
    (hv.differentiable one_ne_zero x), ContinuousLinearMap.comp_apply]

variable [FiniteDimensional ℝ E]

/-- Bounded ordered jets are preserved by smooth finite-dimensional
composition. The proof differentiates the finite-dimensional coefficient
on the pair of the value and its Cartesian derivative. -/
theorem boundedComposition_spatialWord {f : E → F} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (a : List Axis) (v : X → Space3 → E)
    (hv : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (v z))
    (hrep : ∀ l : List Axis, l.length ≤ a.length →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (v z) l)) :
    HasSmoothBoundedRepresentative n U S
      (fun z => spatialDifferentialWord (f ∘ v z) a) := by
  induction a using List.reverseRecOn generalizing E F with
  | nil =>
    obtain ⟨V,hV,hrepV⟩ := hrep [] le_rfl
    refine ⟨fun z => boundedComposition f (hf 0).continuous (V z),
      (boundedComposition_contDiff (A := Space3) hf n).comp_contDiffOn hV, fun z hz => ?_⟩
    change f ∘ ⇑(V z) = f ∘ v z
    rw [hrepV z hz]
    rfl
  | append_singleton a i ih =>
    let W (z : X) (x : Space3) := (v z x, spatialDirection i (v z) x)
    let G (p : E × E) := fderiv ℝ f p.1 p.2
    have hG (m : ℕ) : ContDiff ℝ m G :=
      ((span_smooth_fderiv hf m).comp contDiff_fst).clm_apply contDiff_snd
    have hW (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (W z) :=
      (hv z hz m).prodMk (spatialDifferentialWord_smooth (hv z hz) [i] m)
    have hB (l : List Axis) (hl : l.length ≤ a.length) :
        HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (W z) l) := by
      have h₁ := hrep l (by simp; omega)
      have h₂ := hrep (l ++ [i]) (by simp; omega)
      have hP := h₁.pair h₂
      obtain ⟨B,hB,hre⟩ := hP
      refine ⟨B,hB,fun z hz => ?_⟩
      rw [hre z hz]
      have he := spatialDifferentialWord_prodMk (hv z hz)
        (spatialDifferentialWord_smooth (hv z hz) [i]) l
      simpa only [W, spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using he.symm
    obtain ⟨B,hB,hBe⟩ := ih hG W hW hB
    refine ⟨B,hB, fun z hz => ?_⟩
    rw [hBe z hz]
    simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
    change spatialDifferentialWord (G ∘ W z) a = spatialDifferentialWord (spatialDirection i (f ∘ v z)) a
    rw [spatialDirection_comp i (hv z hz 1) (hf 1)]
    rfl


private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

open private HasSmoothLpRepresentative.mul HasSmoothLpRepresentative.sum from QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts
open private HasSmoothLpRepresentative.word_sum from QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

private def boundedFieldToLpTop : BoundedField →L[ℝ] SpatialLp ∞ :=
  LinearMap.mkContinuous
    { toFun f := f.memLp_top.toLp f
      map_add' f g := by
        apply Lp.ext
        filter_upwards [(f+g).memLp_top.coeFn_toLp, f.memLp_top.coeFn_toLp,
          g.memLp_top.coeFn_toLp, Lp.coeFn_add (f.memLp_top.toLp f) (g.memLp_top.toLp g)]
          with x h₁ h₂ h₃ h₄
        simp only [h₁, h₄, Pi.add_apply, h₂, h₃, BoundedContinuousFunction.add_apply]
      map_smul' r f := by
        apply Lp.ext
        filter_upwards [(r • f).memLp_top.coeFn_toLp, f.memLp_top.coeFn_toLp,
          Lp.coeFn_smul r (f.memLp_top.toLp f)] with x h₁ h₂ h₃
        simp only [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂, BoundedContinuousFunction.smul_apply] }
    1 fun f => by
      change ‖f.memLp_top.toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, eLpNorm_exponent_top f.memLp_top.aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (.of_forall f.norm_coe_le_norm))).trans_eq
          (ENNReal.toReal_ofReal (norm_nonneg f))

private theorem HasSmoothBoundedRepresentative.lpTop {f : X → Function3}
    (h : HasSmoothBoundedRepresentative n U S f) :
    HasSmoothLpRepresentative n U S ∞ f := by
  obtain ⟨F,hF,hrep⟩ := h
  refine ⟨boundedFieldToLpTop ∘ F, boundedFieldToLpTop.contDiff.comp_contDiffOn hF, fun z hz => ?_⟩
  rw [← hrep z hz]
  exact (F z).memLp_top.coeFn_toLp

private theorem bounded_mul_six_word {f g : X → Function3} (a : List Axis)
    (hf : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f z))
    (hg : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (g z))
    (hTop : ∀ b : List Axis, b.length ≤ a.length →
      HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) b))
    (h₆ : ∀ b : List Axis, b.length ≤ a.length →
      HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (g z) b)) :
    HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (fun x => f z x * g z x) a) := by
  let L := productLists a
  let T (i : Fin L.length) (z : X) := fun x =>
    spatialDerivative (f z) L[i].1 x * spatialDerivative (g z) L[i].2 x
  have hT (i : Fin L.length) : HasSmoothLpRepresentative n U S 6 (T i) := by
    have hm := productLists_spec (List.getElem_mem (l := L) i.isLt)
    exact HasSmoothLpRepresentative.mul (hTop L[i].1 hm.1.length_le) (h₆ L[i].2 hm.2.1.length_le)
  refine (HasSmoothLpRepresentative.sum hT).congr_on fun z hz => ?_
  rw [spatial_product (hf z hz) (hg z hz) a]
  simp_rw [sum_map_eq_finset]
  rfl

/-- A smooth finite-dimensional coefficient has all the strong value jet
maps. At the top order, peel off the innermost derivative first. The
differentiated value factor always has positive order and uses L⁶.
The derivatives of the coefficient differential have order at most five
and use the supremum norm. -/
theorem strongValueCoefficient_comp (f : E → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (v : X → Space3 → E) (hv : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (v z))
    (hTop : ∀ l : List Axis, l.length ≤ 5 →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (v z) l))
    (h₆ : ∀ (l : List Axis), 0 < l.length → l.length ≤ 6 → ∀ L : E →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6 (fun z => L ∘ spatialDifferentialWord (v z) l)) :
    StrongValueCoefficient n U S (fun z => f ∘ v z) := by
  constructor
  · intro l hl
    exact (boundedComposition_spatialWord hf l v hv (fun k hk => hTop k (hk.trans hl))).lpTop
  · intro l hl
    rcases l.eq_nil_or_concat' with rfl | ⟨l,i,rfl⟩
    · simp at hl
    have hlen : l.length ≤ 5 := by simp at hl; omega
    let b := Module.finBasis ℝ E
    let e (j : Fin (Module.finrank ℝ E)) := LinearMap.toContinuousLinearMap (b.coord j)
    let C (j : Fin (Module.finrank ℝ E)) (p : E) := fderiv ℝ f p (b j)
    let D (j : Fin (Module.finrank ℝ E)) (z : X) := e j ∘ spatialDirection i (v z)
    have hC (j) (m : ℕ) : ContDiff ℝ m (C j) := (span_smooth_fderiv hf m).clm_apply contDiff_const
    have hD (j) (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (D j z) :=
      (e j).contDiff.comp (spatialDifferentialWord_smooth (hv z hz) [i] m)
    let M (j : Fin (Module.finrank ℝ E)) (z : X) : Function3 := fun x => C j (v z x) * D j z x
    have hM (j) (z : X) (hz : z ∈ S) (m : ℕ) : ContDiff ℝ m (M j z) :=
      ((hC j m).comp (hv z hz m)).mul (hD j z hz m)
    have hterm (j) : HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (M j z) l) :=
      bounded_mul_six_word l (fun z hz m => (hC j m).comp (hv z hz m)) (hD j)
        (fun k hk => (boundedComposition_spatialWord (hC j) k v hv
          (fun w hw => hTop w ((hw.trans hk).trans hlen))).lpTop)
        (fun k hk => by
          refine (h₆ (k ++ [i]) (by simp) (by simp; omega) (e j)).congr_on fun z hz => ?_
          have hword := spatialDifferentialWord_clm (e j)
            (spatialDifferentialWord_smooth (hv z hz) [i]) k
          have happend : spatialDifferentialWord (v z) (k ++ [i]) =
              spatialDifferentialWord (spatialDifferentialWord (v z) [i]) k := by
            simp only [spatialDifferentialWord, List.foldr_append]
          rw [happend]
          exact hword.symm)
    have H := HasSmoothLpRepresentative.word_sum Finset.univ l (fun j _ => hM j) (fun j _ => hterm j)
    refine H.congr_on fun z hz => ?_
    simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    change spatialDifferentialWord (∑ j, M j z) l =
      spatialDifferentialWord (spatialDirection i (f ∘ v z)) l
    rw [spatialDirection_comp i (hv z hz 1) (hf 1)]
    congr 1
    funext x
    rw [Finset.sum_apply]
    let L := fderiv ℝ f (v z x)
    let w := spatialDirection i (v z) x
    change (∑ j, L (b j) * b.repr w j) = L w
    conv_rhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

end QG.Scalar.Geometry.Dirichlet
