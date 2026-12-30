import QG.Scalar.Geometry.MassVariation.MassRayWeakLoad
import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier

/-! The exact first auxiliary variation as a spatial volumetric load
at positive determinant. -/

noncomputable section
open Filter Set MeasureTheory InnerProductSpace
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Geometry.Hamiltonian

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak from
  QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private holder_nnreal from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private densityJet_first_value densityJet_first_gradient from QG.Scalar.Geometry.MassVariation.RateExpansionFirst
open private spatialDifferentialWord_add from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

@[reducible] private local instance canonicalResidualWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance canonicalResidualWeakInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- The pointwise first-variation density in each auxiliary test slot. -/
def canonicalLoadCoefficient (c : Constants) (y : Amp) (a : Aux) (i : AuxiliaryJet) : Function3 :=
  fun x => fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0 (unitJet i)

private theorem densityAtJet_first_sum (c : Constants) (H : DensityValues) (D : DensityRates)
    (b : AuxiliaryJetSpace) :
    fderiv ℝ (densityAtJet c H D) 0 b =
      ∑ i, fderiv ℝ (densityAtJet c H D) 0 (unitJet i) * b i := by
  let F := fderiv ℝ (densityAtJet c H D) 0
  have h := congrArg F (pi_single_expand b)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- Pack the physical first-variation coefficients in their exact
weak-load Lebesgue spaces. -/
def canonicalAuxiliaryLoad (c : Constants) (y : Amp) (a : Aux)
    (h : ∀ i, MemLp (canonicalLoadCoefficient c y a i) (loadExponent i) volume) : WeakAuxiliaryLoad :=
  fun i => (h i).toLp (canonicalLoadCoefficient c y a i)

/-- The order-zero weak Riesz vector evaluates to the exact canonical
first variation on the compact tests, including both multiplier slots. -/
theorem canonicalAuxiliaryLoad_test (c : Constants) (y : Amp) (a : Aux)
    (h : ∀ i, MemLp (canonicalLoadCoefficient c y a i) (loadExponent i) volume)
    (v : TestAux) (hv : compactAux v) :
    ⟪weakAuxiliaryLoad (canonicalAuxiliaryLoad c y a h), includeWeakAux v⟫_ℝ =
      weakVariation c y a (testAux v) := by
  rw [weakAuxiliaryLoad_test _ _ hv]
  unfold weakVariation
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => (h i).coeFn_toLp] with x hx
  simp only [canonicalAuxiliaryLoad, hx]
  exact (densityAtJet_first_sum c _ _ (auxiliaryJetAt (testAux v) x)).symm

/-- This representation vanishes at the actual stationary critical
point by density of the original compact tests. -/
theorem canonicalAuxiliaryLoad_eq_zero_of_stationary {c : Constants} {y : Amp} {a : Aux}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (h : ∀ i, MemLp (canonicalLoadCoefficient c y a i) (loadExponent i) volume) :
    weakAuxiliaryLoad (canonicalAuxiliaryLoad c y a h) = 0 := by
  apply (ext_inner_right ℝ)
  intro v
  refine dense_includeCompactWeak.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro v
  change ⟪weakAuxiliaryLoad (canonicalAuxiliaryLoad c y a h), includeWeakAux v.val⟫_ℝ =
    ⟪0, includeWeakAux v.val⟫_ℝ
  rw [canonicalAuxiliaryLoad_test _ _ _ h _ v.property, inner_zero_left]
  have hfirst := zeroSource_action_hasDerivAt_weakVariation (Energy.regularPoint_of_stationary hs hy)
    hy (fun f hf => (hs.regular f hf).1) hs.defined v.property
  exact hfirst.unique (hs.critical _ v.property)

private theorem holder_two_three : ENNReal.HolderTriple 2 3 (6 / 5) := by
  have he : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [← he]
  exact_mod_cast holder_nnreal 2 3 (6/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem spatialDirection_mul {f g : Function3} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Axis) :
    spatialDirection i (f * g) = spatialDirection i f * g + f * spatialDirection i g := by
  funext x
  simpa only [spatialDirection, Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul, add_comm, mul_comm]
    using DFunLike.congr_fun (((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv) (axis i)

private theorem SpatialJetMemLp.mul_of_holder {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : Function3} (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp q g) :
    SpatialJetMemLp r (f * g) := by
  constructor
  · intro n
    exact (hf.smooth n).mul (hg.smooth n)
  · intro l
    induction l using List.reverseRecOn generalizing f g with
    | nil => exact (hf.memLp []).mul (hg.memLp [])
    | append_singleton l i ih =>
      rw [show spatialDifferentialWord (f * g) (l ++ [i]) =
        spatialDifferentialWord (spatialDirection i (f * g)) l by
          simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]]
      rw [spatialDirection_mul ((hf.smooth 1).differentiable one_ne_zero)
        ((hg.smooth 1).differentiable one_ne_zero)]
      have h₁ (n : ℕ) : ContDiff ℝ n (spatialDirection i f * g) :=
        ((hf.direction i).smooth n).mul (hg.smooth n)
      have h₂ (n : ℕ) : ContDiff ℝ n (f * spatialDirection i g) :=
        (hf.smooth n).mul ((hg.direction i).smooth n)
      rw [spatialDifferentialWord_add h₁ h₂]
      exact (ih (hf.direction i) hg).add (ih hf (hg.direction i))

private theorem SpatialJetMemLp.sum_values {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    {f : ι → Space3 → ℝ} (hf : ∀ i, SpatialJetMemLp p (f i)) :
    SpatialJetMemLp p (fun x => ∑ i, f i x) := by
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i by funext x; rw [Finset.sum_apply]]
  exact SpatialJetMemLp.sum Finset.univ (fun i _ => hf i)

/-- The exact nonlinear value load is in L^(6/5) and the gradient
load is in L², at every available spatial order. Each value-rate product
uses one L² rate factor and one L³ rate factor. -/
theorem canonicalLoadCoefficient_spatialJetMemLp {c : Constants} {y : Amp} {a : Aux}
    (hdet : ∀ x, 0 < (baseDensityValues c y a x).metric.det)
    (hcoef : ∀ i j, SpatialJetMemLp ∞ (fun x => rateEntry c (baseDensityValues c y a x) i j))
    (hvar : ∀ l i j, SpatialJetMemLp ∞
      (fun x => rateEntryVariation c (baseDensityValues c y a x) l i j))
    (hr₀ : ∀ i, SpatialJetMemLp 2 (fun x => (baseDensityRates c y a x).entry i))
    (hr₁ : ∀ i, SpatialJetMemLp 3 (fun x => (baseDensityRates c y a x).entry i))
    (k : AuxiliaryJet) :
    SpatialJetMemLp (loadExponent k) (canonicalLoadCoefficient c y a k) := by
  rcases k with l | l
  · have he : canonicalLoadCoefficient c y a (.inl l) = fun x =>
        ∑ i, ∑ j, rateEntryVariation c (baseDensityValues c y a x) l i j *
          (baseDensityRates c y a x).entry i * (baseDensityRates c y a x).entry j :=
      funext fun x => densityJet_first_value c _ _ (hdet x) l
    rw [he]
    let _ := holder_two_three
    refine SpatialJetMemLp.sum_values fun i => SpatialJetMemLp.sum_values fun j => ?_
    change SpatialJetMemLp (6 / 5) _
    exact ((hvar l i j).mul_of_holder (r := 2) (hr₀ i)).mul_of_holder (hr₁ j)
  · have he : canonicalLoadCoefficient c y a (.inr l) = fun x =>
        ∑ i, ∑ j, rateEntry c (baseDensityValues c y a x) i j *
          (rateGradientEntry l i * (baseDensityRates c y a x).entry j +
            (baseDensityRates c y a x).entry i * rateGradientEntry l j) :=
      funext fun x => densityJet_first_gradient c _ _ (hdet x) l
    rw [he]
    refine SpatialJetMemLp.sum_values fun i => SpatialJetMemLp.sum_values fun j => ?_
    have H := ((hr₀ j).const_smul (rateGradientEntry l i)).add ((hr₀ i).const_smul (rateGradientEntry l j))
    have he' (x : Space3) : (rateGradientEntry l i * (baseDensityRates c y a x).entry j +
        (baseDensityRates c y a x).entry i * rateGradientEntry l j) =
        ((rateGradientEntry l i • (fun z => (baseDensityRates c y a z).entry j)) +
          (rateGradientEntry l j • (fun z => (baseDensityRates c y a z).entry i))) x := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (rateGradientEntry l j)]
    simp only [he']
    change SpatialJetMemLp 2 _
    exact (hcoef i j).mul_of_holder H

/-- A spatial jet family for the canonical nonlinear coefficients gives
a weak source with a Cˢ translation orbit in the original weak space. -/
theorem canonicalAuxiliaryLoad_contDiff_shift {c : Constants} {y : Amp} {a : Aux}
    (h : ∀ i, SpatialJetMemLp (loadExponent i) (canonicalLoadCoefficient c y a i)) (s : ℕ) :
    ContDiff ℝ s (fun x => weakAuxiliaryShift x
      (weakAuxiliaryLoad (canonicalAuxiliaryLoad c y a (fun i => (h i).memLp [])))) := by
  apply weakAuxiliaryLoad_contDiff_shift
  apply contDiff_pi.mpr
  intro i
  exact (h i).contDiff_translate _ ((h i).memLp []).coeFn_toLp s

end QG.Scalar.Geometry.Dirichlet
