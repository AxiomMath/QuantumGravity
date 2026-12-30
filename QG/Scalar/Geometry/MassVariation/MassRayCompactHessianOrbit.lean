import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayCartesianJetNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform spatial multiplier bounds control the ordered Fréchet jets
of the translated weak Hessian in operator norm. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private translatedRepresentative_ae from QG.Scalar.Geometry.MassVariation.MassRayMultiplierDerivative
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private local instance (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

local notation "SpatialLp" => (fun p => Lp ℝ p (volume : Measure Space3))

private theorem spatialWord_multiplierTranslate_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Function3} (hf : SpatialJetMemLp p f) (F : SpatialLp p) (hF : ⇑F =ᵐ[volume] f)
    (w : List Axis) (s : Space3) :
    ⇑(spatialDifferentialWord (fun a => multiplierTranslate a F) w s) =ᵐ[volume]
      fun x => spatialDifferentialWord f w (x+s) := by
  induction w generalizing s with
  | nil => exact translatedRepresentative_ae hF s
  | cons k w ih =>
    let f' := spatialDifferentialWord f w
    have hf' : SpatialJetMemLp p f' := by
      refine ⟨spatialDifferentialWord_smooth hf.smooth w, fun l => ?_⟩
      simpa only [f', spatialDifferentialWord, List.foldr_append] using hf.memLp (l ++ w)
    let F' := (hf'.memLp []).toLp f'
    have hF' : ⇑F' =ᵐ[volume] f' := (hf'.memLp []).coeFn_toLp
    have he : spatialDifferentialWord (fun a => multiplierTranslate a F) w =
        fun a => multiplierTranslate a F' := funext fun a =>
      Lp.ext ((ih a).trans (translatedRepresentative_ae hF' a).symm)
    have hDf := hf'.fderiv
    let U := (hDf.memLp []).toLp (fderiv ℝ f')
    have hU : ⇑U =ᵐ[volume] fderiv ℝ f' := (hDf.memLp []).coeFn_toLp
    have hder := hasFDerivAt_multiplierTranslate F' U hF' hU
      (fun x => ((hf'.smooth 1).differentiable one_ne_zero x).hasFDerivAt)
      (hDf.smooth 0).continuous s (hDf.contDiff_translate U hU 0).continuous.continuousAt
    rw [spatialDifferentialWord_cons, he]
    change ⇑(fderiv ℝ (fun a => multiplierTranslate a F') s (axis k)) =ᵐ[volume] _
    rw [hder.fderiv]
    exact (multiplierDerivative_ae (multiplierTranslate s U) (axis k)).trans
      ((translatedRepresentative_ae hU s).mono fun x hx => congrFun (congrArg DFunLike.coe hx) (axis k))

private theorem spatialWord_multiplierTranslate_norm_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Function3} (hf : SpatialJetMemLp p f) (F : SpatialLp p) (hF : ⇑F =ᵐ[volume] f)
    (w : List Axis) :
    ‖spatialDifferentialWord (fun a => multiplierTranslate a F) w 0‖ =
      lpNorm (spatialDifferentialWord f w) p volume := by
  have he : spatialDifferentialWord (fun a => multiplierTranslate a F) w 0 =
      (hf.memLp w).toLp (spatialDifferentialWord f w) := Lp.ext <|
    (by simpa only [add_zero] using spatialWord_multiplierTranslate_ae hf F hF w 0 :
      ⇑(spatialDifferentialWord (fun a => multiplierTranslate a F) w 0) =ᵐ[volume]
        spatialDifferentialWord f w).trans ((hf.memLp w).coeFn_toLp).symm
  rw [he, Lp.norm_toLp, toReal_eLpNorm]

/-- Entrywise Lebesgue bounds on the actual spatial Hessian kernels through
order six suffice for the uniform operator bounds on the translated weak Hessian. -/
theorem continuation_centre_hessian_shift_bound_of_spatialWord_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjet : ∀ t ∈ K, ∀ i j : AuxiliaryJet, ∀ w : List Axis, w.length ≤ 6 →
      lpNorm (spatialDifferentialWord (canonicalHessianKernel units (A.y t) (A.a t) i j) w)
          (coefficientExponent i j) volume ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ K, ∀ n ≤ (6 : ℕ),
      ‖iteratedFDeriv ℝ n (fun x => weakHessianOperator (weakHessianCoefficientShift x
        (continuationCentreHessianCoefficients A t))) 0‖ ≤ M := by
  let M := ‖weakHessianOperator‖ * ∑ n ∈ Finset.range 7, (Fintype.card (Fin n → Axis) : ℝ) * B
  refine ⟨M,mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hB),
    fun t ht n hn => ?_⟩
  let H (x : Space3) := weakHessianCoefficientShift x (continuationCentreHessianCoefficients A t)
  have hH (k : ℕ) : ContDiff ℝ k H := continuation_centre_hessian_coefficientShift_contDiff A t k
  have hword (w : List Axis) (hw : w.length ≤ 6) : ‖spatialDifferentialWord H w 0‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro j
    let Q : WeakHessianCoefficients →L[ℝ] SpatialLp (coefficientExponent i j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j => SpatialLp (coefficientExponent i j)) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => ∀ j, SpatialLp (coefficientExponent i j)) i)
    have hQ : (fun s => multiplierTranslate s (continuationCentreHessianCoefficients A t i j)) = Q ∘ H := rfl
    change ‖Q (spatialDifferentialWord H w 0)‖ ≤ B
    rw [← show spatialDifferentialWord (Q ∘ H) w 0 = Q (spatialDifferentialWord H w 0) from
      congrFun (spatialDifferentialWord_clm Q hH w) 0, ← hQ,
      spatialWord_multiplierTranslate_norm_zero (continuation_centre_hessian_spatialJetMemLp A t i j)
        _ (continuationCentreHessianCoefficients_ae A t i j)]
    exact hjet t ht i j w hw
  have hder := cartesianMultilinear_norm_le (iteratedFDeriv ℝ n H 0) hB (fun d => by
    rw [← spatialDifferentialWord_ofFn_eq_iteratedFDeriv (hH n) d 0]
    exact hword (List.ofFn d) (by simpa only [List.length_ofFn] using hn))
  have hs : (Fintype.card (Fin n → Axis) : ℝ) * B ≤
      ∑ k ∈ Finset.range 7, (Fintype.card (Fin k → Axis) : ℝ) * B :=
    Finset.single_le_sum (f := fun k => (Fintype.card (Fin k → Axis) : ℝ) * B)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) hB) (show n ∈ Finset.range 7 from Finset.mem_range.mpr (by omega))
  exact (weakHessianOperator.norm_iteratedFDeriv_comp_left (hH n).contDiffAt le_rfl).trans
    (mul_le_mul_of_nonneg_left (hder.trans hs) (ContinuousLinearMap.opNorm_nonneg _))

end QG.Scalar.Geometry.Dirichlet
