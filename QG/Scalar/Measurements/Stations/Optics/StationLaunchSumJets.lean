import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumSource

/-! The weighted Green difference retains both Cauchy jets. -/

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Canonical.StationPlacement

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem launch_slice_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {g : Four → E} (hg : ContDiffOn ℝ 1 g (Prod.fst ⁻¹' I)) (y : Space3) :
    DifferentiableAt ℝ (fun s : ℝ => g (s,y)) t :=
  ((hg.contDiffAt ((hI.preimage continuous_fst).mem_nhds (show (t,y) ∈ _ from ht))).differentiableAt
    (by simp)).comp t (differentiableAt_id.prodMk (differentiableAt_const y))

private theorem launch_slice_support {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι]
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {g : ι → Four → E} (hg : ∀ i, ContDiffOn ℝ 1 (g i) (Prod.fst ⁻¹' I))
    (a : ι → ℝ) (U : ι → Set Space3) (hU : ∀ i, IsClosed (U i))
    (h₀ : ∀ i, tsupport (fun y => g i (t,y)) ⊆ U i)
    (h₁ : ∀ i, tsupport (fun y => deriv (fun s : ℝ => g i (s,y)) t) ⊆ U i) :
    tsupport (fun y => ∑ i, a i • g i (t,y)) ⊆ ⋃ i, U i ∧
    tsupport (fun y => deriv (fun s : ℝ => ∑ i, a i • g i (s,y)) t) ⊆ ⋃ i, U i := by
  refine ⟨launch_tsupport_sum_subset _ U hU (fun i => ?_),?_⟩
  · exact (tsupport_smul_subset_right (fun _ => a i) _).trans (h₀ i)
  · have hDer (y : Space3) :
        deriv (fun s : ℝ => ∑ i, a i • g i (s,y)) t =
          ∑ i, a i • deriv (fun s : ℝ => g i (s,y)) t := by
      have hDi (i : ι) : DifferentiableAt ℝ (fun s : ℝ => a i • g i (s,y)) t :=
        (launch_slice_differentiable hI ht (hg i) y).const_smul (a i)
      rw [deriv_fun_sum (u := Finset.univ) (A := fun i s => a i • g i (s,y)) (fun i _ => hDi i)]
      exact Finset.sum_congr rfl fun i _ =>
        deriv_const_smul _ (launch_slice_differentiable hI ht (hg i) y)
    simp_rw [hDer]
    exact launch_tsupport_sum_subset _ U hU
      (fun i => (tsupport_smul_subset_right (fun _ => a i) _).trans (h₁ i))

theorem stationLaunch_sliceJets_sum {ι : Type*} [Fintype ι]
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {u : ι → Source}
    (hu : ∀ i, ContDiffOn ℝ 1 (u i).1 (Prod.fst ⁻¹' I) ∧
      ContDiffOn ℝ 1 (u i).2 (Prod.fst ⁻¹' I))
    (a : ι → ℝ) (U : ι → Set Space3) (hU : ∀ i, IsClosed (U i))
    (hJets : ∀ i, sliceJets (u i) t (U i)) :
    sliceJets (∑ i, a i • u i) t (⋃ i, U i) := by
  have h₁ (p : Four) : (∑ i, a i • u i).1 p = ∑ i, a i • (u i).1 p := by
    change ((LinearMap.fst ℝ Tensor ℝ).comp (launchSourceAt p)) (∑ i, a i • u i) = _
    rw [map_sum]
    rfl
  have h₂ (p : Four) : (∑ i, a i • u i).2 p = ∑ i, a i • (u i).2 p := by
    change ((LinearMap.snd ℝ Tensor ℝ).comp (launchSourceAt p)) (∑ i, a i • u i) = _
    rw [map_sum]
    rfl
  obtain ⟨hV₁,hD₁⟩ := launch_slice_support hI ht (fun i => (hu i).1) a U hU
    (fun i => (hJets i).1) (fun i => (hJets i).2.2.1)
  obtain ⟨hV₂,hD₂⟩ := launch_slice_support hI ht (fun i => (hu i).2) a U hU
    (fun i => (hJets i).2.1) (fun i => (hJets i).2.2.2)
  unfold sliceJets
  simp_rw [h₁,h₂]
  exact ⟨hV₁,hV₂,hD₁,hD₂⟩

end QG.Scalar.Measurements.Stations
