import QG.Scalar.Geometry.ForwardRates.ForwardThreeFourier
import QG.Scalar.Geometry.ForwardRates.VelocityInput
import QG.Scalar.Geometry.Flow.ScaleGradient
import QG.Scalar.Geometry.ForwardRates.RateBounds

/-! Interpolated velocity derivatives and their original rate representatives
on the completed order-three free inputs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open private smooth_velocity from QG.Scalar.Geometry.ForwardRates.VelocityInput
open private testDerivativeLp testDerivativeLp_norm from QG.Scalar.Geometry.Dirichlet.StrongSlot

private def threeVelocityWordJets (a : List Axis) (ha : a.length ≤ 1)
    (i : ScalarModel.Component) : Phase →L[ℝ] RateJets :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun u : Orders 2 =>
      phaseThreeVelocityDerivativeLp (List.ofFn u.2 ++ a) (by
        simp only [List.length_append, List.length_ofFn]
        have := u.1.isLt
        omega) i

/-- At most two derivatives of a velocity, collected into the original
inhomogeneous H² rate space. -/
def phaseThreeVelocityRate (a : List Axis) (ha : a.length ≤ 1)
    (i : ScalarModel.Component) : Phase →L[ℝ] Rate :=
  rateSpace.orthogonalProjectionOnto ∘L threeVelocityWordJets a ha i

private theorem phaseThreeVelocityRate_approx (a : List Axis) (ha : a.length ≤ 1)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ∃ g : ℕ → Test,
      Tendsto (fun n => includeRate (testDerivatives a (g n))) atTop
        (𝓝 (phaseThreeVelocityRate a ha i (coordinates 3 y))) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] velocity y i := by
  have hM (l : List Axis) (hl : l.length ≤ 3) : MemLp (spatialDerivative (velocity y i) l) 2 volume :=
    (Lp.memLp _).ae_eq (phaseThreeVelocityDerivativeLp_ae l hl i hy)
  obtain ⟨g,hg,hloc⟩ := exists_l2_cutoff 3 (velocity y i) (smooth_velocity hy i) hM
  let J := threeVelocityWordJets a ha i (coordinates 3 y)
  have hJ : Tendsto (fun n => rateJets (testDerivatives a (g n))) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders 2 => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro u
    let l := List.ofFn u.2 ++ a
    have hl : l.length ≤ 3 := by
      simp only [l,List.length_append,List.length_ofFn]
      have := u.1.isLt
      omega
    change Tendsto (fun n => (testDerivatives (List.ofFn u.2) (testDerivatives a (g n))).toLp 2 volume)
      atTop (𝓝 (phaseThreeVelocityDerivativeLp l hl i (coordinates 3 y)))
    simp only [← testDerivatives_append]
    have he : phaseThreeVelocityDerivativeLp l hl i (coordinates 3 y) =
        (hM l hl).toLp (spatialDerivative (velocity y i) l) :=
      Lp.ext ((phaseThreeVelocityDerivativeLp_ae l hl i hy).trans (hM l hl).coeFn_toLp.symm)
    rw [he]
    exact tendsto_cutoffDerivative (hM l hl) (hg l hl)
  have hmem : J ∈ rateSpace :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
      (.of_forall fun n => (includeRate (testDerivatives a (g n))).property)
  let R : Rate := ⟨J,hmem⟩
  have hR : phaseThreeVelocityRate a ha i (coordinates 3 y) = R :=
    rateSpace.orthogonalProjectionOnto_mem_subspace_eq_self R
  rw [hR]
  exact ⟨g,Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hJ,hloc⟩

theorem phaseThreeVelocityRate_derivative_ae (a : List Axis) (ha : a.length ≤ 1)
    (b : List Axis) (hb : b.length ≤ 2) (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(rateDerivativeL2 b hb (phaseThreeVelocityRate a ha i (coordinates 3 y))) =ᵐ[volume]
      spatialDerivative (velocity y i) (b++a) := by
  obtain ⟨g,hg,hloc⟩ := phaseThreeVelocityRate_approx a ha i hy
  have hcon := (rateDerivativeL2 b hb).continuous.continuousAt.tendsto.comp hg
  obtain ⟨n,hn,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hcon).exists_seq_tendsto_ae
  have he (j : ℕ) :
      ⇑(rateDerivativeL2 b hb (includeRate (testDerivatives a (g j)))) =ᵐ[volume]
        spatialDerivative (g j) (b++a) := by
    rw [rateDerivativeL2_test, ← testDerivatives_append]
    exact ((testDerivatives (b++a) (g j)).coeFn_toLp 2 volume).trans
      (.of_forall (congrFun (testDerivatives_apply (b++a) (g j))))
  filter_upwards [hlim,ae_all_iff.mpr he] with x hx htests
  apply tendsto_nhds_unique hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.tendsto_atTop.eventually (hloc x)] with j hj
  exact (spatial_congr_nhds hj (b++a)).eq_of_nhds.symm.trans (htests (n j)).symm

private def rateDerivativeThree (a : List Axis) : Rate →L[ℝ] Lp ℝ 3 (volume : Measure Space3) :=
  (testDerivativeLp 3 a).toLinearMap.extendOfNorm includeRate.toLinearMap

private theorem rateDerivativeThree_test (a : List Axis) (ha : a.length ≤ 1) (f : Test) :
    rateDerivativeThree a (includeRate f) = (testDerivatives a f).toLp 3 volume :=
  LinearMap.extendOfNorm_eq dense_rate
    ⟨max 1 sobolevFactor, fun g => (testDerivativeLp_norm 3 a g).trans_le (rateTest_l3 a ha g)⟩ f

/-- Velocity derivatives through order two as bounded linear L³ maps. -/
def phaseThreeVelocityDerivativeThree (a : List Axis) (ha : a.length ≤ 2)
    (i : ScalarModel.Component) : Phase →L[ℝ] Lp ℝ 3 (volume : Measure Space3) :=
  rateDerivativeThree (a.take 1) ∘L phaseThreeVelocityRate (a.drop 1) (by simp; omega) i

theorem phaseThreeVelocityDerivativeThree_ae (a : List Axis) (ha : a.length ≤ 2)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreeVelocityDerivativeThree a ha i (coordinates 3 y)) =ᵐ[volume]
      spatialDerivative (velocity y i) a := by
  obtain ⟨g,hg,hloc⟩ := phaseThreeVelocityRate_approx (a.drop 1) (by simp; omega) i hy
  have hcon := (rateDerivativeThree (a.take 1)).continuous.continuousAt.tendsto.comp hg
  obtain ⟨n,hn,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hcon).exists_seq_tendsto_ae
  have he (j : ℕ) :
      ⇑(rateDerivativeThree (a.take 1) (includeRate (testDerivatives (a.drop 1) (g j)))) =ᵐ[volume]
        spatialDerivative (g j) a := by
    rw [rateDerivativeThree_test _ (by simp), ← testDerivatives_append, List.take_append_drop]
    exact ((testDerivatives a (g j)).coeFn_toLp 3 volume).trans
      (.of_forall (congrFun (testDerivatives_apply a (g j))))
  filter_upwards [hlim,ae_all_iff.mpr he] with x hx htests
  change rateDerivativeThree (a.take 1) (phaseThreeVelocityRate (a.drop 1) _ i (coordinates 3 y)) x =
    spatialDerivative (velocity y i) a x
  apply tendsto_nhds_unique hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.tendsto_atTop.eventually (hloc x)] with j hj
  exact (spatial_congr_nhds hj a).eq_of_nhds.symm.trans (htests (n j)).symm

end QG.Scalar.Geometry.Dirichlet
