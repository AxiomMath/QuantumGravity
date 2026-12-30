import QG.Scalar.Geometry.ForwardRates.ForwardFourUniformRate
import QG.Scalar.Geometry.ForwardRates.RateBounds
import QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff

/-! The spatial Sobolev map used for one factor of each quadratic momentum term. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

open private testDerivativeLp testDerivativeLp_norm from QG.Scalar.Geometry.Dirichlet.StrongSlot

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private def rateToSix : Rate →L[ℝ] SpatialLp 6 :=
  (testDerivativeLp 6 []).toLinearMap.extendOfNorm includeRate.toLinearMap

private theorem rateToSix_test (f : Test) :
    rateToSix (includeRate f) = f.toLp 6 volume := by
  change rateToSix (includeRate f) = testDerivativeLp 6 [] f
  apply LinearMap.extendOfNorm_eq dense_rate
  exact ⟨sobolevFactor, fun g => (testDerivativeLp_norm 6 [] g).trans_le (rateTest_l6 [] (by simp) g)⟩

/-- Reconstruct the original spatial function in L⁶ from the order-two
L² words of its smooth realizations. The map is defined on the entire
parameter domain and preserves the uniform parameter derivatives. -/
theorem uniform_spatial_sobolev_six
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : Set E} [Fact (UniqueDiffOn ℝ U)] {S : ι → Set E}
    {f : ι → E → Function3}
    (hs : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hTwo : ∀ l : List Axis, l.length ≤ 2 → HasUniformLpRepresentative n U S 2
      (fun t z => spatialDerivative (f t z) l)) :
    HasUniformLpRepresentative n U S 6 f := by
  have hs' (o : Orders 2) : (List.ofFn o.2).length ≤ 2 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ o.1.isLt
  choose A hA hRep using fun o => hTwo (List.ofFn o.2) (hs' o)
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders 2 => RealL2)).symm.toContinuousLinearMap
  let L : (Orders 2 → RealL2) →L[ℝ] SpatialLp 6 :=
    rateToSix ∘L rateSpace.orthogonalProjectionOnto ∘L P
  have h := UniformFrechetBounds.pi hA (Fact.out : UniqueDiffOn ℝ U)
  refine HasUniformLpRepresentative.clm h L fun t z hz => ?_
  let J : RateJets := P (fun o => A o t z)
  have hMem (l : List Axis) (hl : l.length ≤ 2) : MemLp (spatialDerivative (f t z) l) 2 volume :=
    (Lp.memLp _).ae_eq (by simpa only [List.ofFn_get] using hRep (⟨⟨l.length, by omega⟩,l.get⟩ : Orders 2) t z hz)
  obtain ⟨g,hg,hloc⟩ := exists_l2_cutoff 2 (f t z) (hs t z hz) hMem
  have hJ : Tendsto (fun j => rateJets (g j)) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders 2 => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro o
    let l := List.ofFn o.2
    have he : A o t z = (hMem l (hs' o)).toLp (spatialDerivative (f t z) l) :=
      Lp.ext ((hRep o t z hz).trans ((hMem l (hs' o)).coeFn_toLp).symm)
    change Tendsto (fun j => (testDerivatives l (g j)).toLp 2 volume) atTop (𝓝 (A o t z))
    rw [he]
    exact tendsto_cutoffDerivative (hMem l (hs' o)) (hg l (hs' o))
  have hIn : J ∈ rateSpace :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
      (.of_forall fun j => (includeRate (g j)).property)
  let R : Rate := ⟨J,hIn⟩
  have hR : rateSpace.orthogonalProjectionOnto J = R :=
    rateSpace.orthogonalProjectionOnto_mem_subspace_eq_self R
  change ⇑(rateToSix (rateSpace.orthogonalProjectionOnto J)) =ᵐ[volume] f t z
  rw [hR]
  have hT : Tendsto (fun j => includeRate (g j)) atTop (𝓝 R) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hJ
  have hS := rateToSix.continuous.continuousAt.tendsto.comp hT
  obtain ⟨m,hm,hLim⟩ := (tendstoInMeasure_of_tendsto_Lp hS).exists_seq_tendsto_ae
  have hEq (j : ℕ) : ⇑(rateToSix (includeRate (g j))) =ᵐ[volume] g j :=
    rateToSix_test (g j) ▸ (g j).coeFn_toLp 6 volume
  filter_upwards [hLim, ae_all_iff.mpr hEq] with x hx he
  apply tendsto_nhds_unique hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually (hloc x)] with j hj
  exact hj.eq_of_nhds.symm.trans (he (m j)).symm

/-- A quadratic term through order three has a factor with at most one
spatial derivative. The uniform L⁶ representative follows from the
original L² word maps and the same Sobolev constant as the rate space. -/
theorem FourUniformRate.six
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {U : Set E} [Fact (UniqueDiffOn ℝ U)] {S : ι → Set E}
    {f : ι → E → Function3} (hf : FourUniformRate n U S f)
    (hs : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (l : List Axis) (hl : l.length ≤ 1) :
    HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) l) := by
  apply uniform_spatial_sobolev_six (fun t z hz => spatial_smooth (hs t z hz) l)
  intro a ha
  have hb : (a ++ l).length ≤ 4 := by simp; omega
  simpa only [spatialDerivative, List.foldr_append] using hf.two (a ++ l) hb

end QG.Scalar.Geometry.Dirichlet
