import QG.Scalar.Scattering.Clustering.ClusterSlices
import QG.Scalar.Scattering.Clustering.ClusterCoherentDense
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount

/-! Energy-controlled density of compact-momentum coherent powers. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral Fields
open private amplitude_offBand sharpOffBand_projection_expVec from
  QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private sharpBandCount_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
open private orderedCount_wave from QG.Scalar.Scattering.Products.OrderedPower
open private clusterSlices_finiteCount_iff clusterSlices_countEntire from QG.Scalar.Scattering.Clustering.ClusterSlices

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Exact occupation slice decay on compact-momentum coherent powers. -/
def ClusterPowerDecay (x : Realized c) (S : Sectors x.H) : Prop :=
  ∀ {k : ℕ} (a : Fin k → ℕ) (f : Fin k → Amp), (∀ i, Amplitude (f i)) →
    ∀ D : ℝ, 0 ≤ D → (∀ i, ∀ p : Space3, D < ‖p‖ → f i p = 0) →
    ∀ y : ℕ → Fin k → Four,
      (∀ i j, i ≠ j →
        Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) →
      ∀ n : ℕ, Tendsto (fun m => x.F.number.P {(n : ℝ)}
        (clusterDefect x (y m) (fun i => orderedCount S (a i) (S.expVec (f i))))) atTop (𝓝 0)

/-- Coherent powers of degree at most `N` with amplitudes supported in a
fixed closed ball generate this algebraic subspace. -/
def clusterPowerSpan (S : Sectors x.H) (N : ℕ) (R : ℝ) : Submodule ℂ x.H.E :=
  Submodule.span ℂ {u | ∃ n ≤ N, ∃ f : Amp, Amplitude f ∧
    (∀ p : Space3, R < ‖p‖ → f p = 0) ∧ u = orderedCount S n (S.expVec f)}

private def clusterPowerOutside (R : ℝ) : Set Space3 := {p | R < ‖p‖}

private theorem clusterPowerOutside_measurable (R : ℝ) :
    MeasurableSet (clusterPowerOutside R) := measurableSet_lt measurable_const measurable_norm

private def clusterPowerLegCut (S : Sectors x.H) (R : ℝ) : Op x.H :=
  ((sharpBandCount _ (clusterPowerOutside_measurable R)).spectral S).P {0}

private theorem clusterPowerLegCut_commute (S : Sectors x.H) (R : ℝ) (n : ℕ) (u : x.H.E) :
    clusterPowerLegCut S R (orderedCount S n u) =
      orderedCount S n (clusterPowerLegCut S R u) := by
  apply S.ext
  intro m
  let B := sharpBandCount _ (clusterPowerOutside_measurable R)
  filter_upwards [B.spectral_event S {0} (measurableSet_singleton 0) m (orderedCount S n u),
    B.spectral_event S {0} (measurableSet_singleton 0) m u,
    orderedCount_wave S n m u, orderedCount_wave S n m (clusterPowerLegCut S R u)]
      with k hL hR hNum hAll
  change S.wave m (clusterPowerLegCut S R (orderedCount S n u)) k = _ at hL
  change S.wave m (clusterPowerLegCut S R u) k = _ at hR
  rw [hL, hAll, hNum, hR]
  by_cases hm : m = n <;> simp [hm]

private theorem clusterPowerLegCut_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {E R : ℝ} (hER : E ≤ c.hbar * R) {u : x.H.E} (hu : boundedEnergy x E u) :
    clusterPowerLegCut S R u = u := by
  rw [clusterPowerLegCut, sharpBandCount_zero_projection]
  apply (sharpOffBand S (clusterPowerOutside R)).starProjection_eq_self_iff.mpr
  apply sharpOffBand_mem_of_wave S (clusterPowerOutside_measurable R)
  intro n
  have hEnergy := (boundedEnergy_iff E u).mp hu n
  change ∀ᵐ k ∂volume, E < (freeTotal c.hbar k).1 → x.F.wave n u k = 0 at hEnergy
  simp only [hF, Sectors.fock] at hEnergy
  filter_upwards [hEnergy] with k hk σ hσ j hj
  have hj' : R < ‖k j‖ := hj
  have hCut : E < (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact (hER.trans_lt (mul_lt_mul_of_pos_left hj' c.quantum)).trans_le
      (Finset.single_le_sum (f := fun i => c.hbar * ‖k i‖)
        (fun _ _ => mul_nonneg c.quantum.le (norm_nonneg _)) (Finset.mem_univ j))
  exact hσ (congrFun (hk hCut) σ)

private theorem clusterPowerLegCut_expVec (S : Sectors x.H) (R : ℝ) {f : Amp} (hf : Amplitude f) :
    clusterPowerLegCut S R (S.expVec f) =
      S.expVec ((clusterPowerOutside R)ᶜ.indicator f) := by
  rw [clusterPowerLegCut, sharpBandCount_zero_projection,
    sharpOffBand_projection_expVec S (clusterPowerOutside_measurable R) hf]

/-- The energy of a single compact-momentum coherent power is at most its
degree times the one-leg energy cap. -/
theorem clusterPower_boundedEnergy (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {R : ℝ} {a : ℕ} {f : Amp} (hf : Amplitude f)
    (hSupp : ∀ p : Space3, R < ‖p‖ → f p = 0) :
    boundedEnergy x ((a : ℝ) * (c.hbar * R)) (orderedCount S a (S.expVec f)) := by
  apply (boundedEnergy_iff _ _).mpr
  intro n
  simp only [hF, Sectors.fock]
  filter_upwards [orderedCount_wave S a n (S.expVec f), S.exponential hf n]
    with k hk hExp hLarge
  by_cases hn : n = a
  · subst n
    have hBad : ∃ j, R < ‖k j‖ := by
      by_contra! hAll
      have hBound : (freeTotal c.hbar k).1 ≤ (a : ℝ) * (c.hbar * R) := by
        rw [freeTotal_time]
        calc
          _ ≤ ∑ _ : Fin a, c.hbar * R :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hAll j) c.quantum.le
          _ = _ := by simp [nsmul_eq_mul]
      exact hLarge.not_ge hBound
    obtain ⟨j, hj⟩ := hBad
    rw [hk, ite_eq_left rfl, hExp]
    funext σ
    rw [exponentialSector,
      Finset.prod_eq_zero (Finset.mem_univ j) (congrFun (hSupp _ hj) (σ j)), zero_div]
    rfl
  · rw [hk, ite_eq_right hn]

/-- The algebraic power span has a uniform occupation ceiling and energy
ceiling. -/
theorem clusterPowerSpan_support (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {u : x.H.E} (hu : u ∈ clusterPowerSpan S N R) :
    boundedEnergy x ((N : ℝ) * (c.hbar * R)) u ∧ finiteCount x N u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, hn, f, hf, hSupp, rfl⟩ := hu
    refine ⟨boundedEnergy_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (mul_nonneg c.quantum.le hR)) (clusterPower_boundedEnergy S hF hf hSupp), ?_⟩
    apply (clusterSlices_finiteCount_iff S hF N _).mpr
    apply orderedLow_of_count S hn
    rw [orderedCount_count, ite_eq_left rfl]
  | zero => exact ⟨map_zero _, map_zero _⟩
  | add u v _ _ hu hv =>
    exact ⟨by unfold boundedEnergy at *; simp only [map_add, hu.1, hv.1],
      by unfold finiteCount at *; simp only [map_add, hu.2, hv.2]⟩
  | smul z u _ hu =>
    exact ⟨by unfold boundedEnergy at *; simp only [map_smul, hu.1],
      by unfold finiteCount at *; simp only [map_smul, hu.2]⟩

private def clusterPowerCut (S : Sectors x.H) (N : ℕ) (R : ℝ) : Op x.H :=
  (clusterPowerLegCut S R).comp (∑ n ∈ Finset.range (N+1), orderedCount S n)

private theorem clusterPowerCut_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {E R : ℝ} (hER : E ≤ c.hbar * R) {u : x.H.E}
    (huE : boundedEnergy x E u) (huN : finiteCount x N u) : clusterPowerCut S N R u = u := by
  simp only [clusterPowerCut, ContinuousLinearMap.comp_apply, sum_apply]
  rw [orderedLow_sum S ((clusterSlices_finiteCount_iff S hF N u).mp huN)]
  exact clusterPowerLegCut_fixed S hF hER huE

private theorem clusterPowerCut_expVec_mem (S : Sectors x.H) (N : ℕ) (R : ℝ)
    {f : Amp} (hf : Amplitude f) : clusterPowerCut S N R (S.expVec f) ∈ clusterPowerSpan S N R := by
  simp only [clusterPowerCut, ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  refine Submodule.sum_mem _ fun n hn => ?_
  rw [clusterPowerLegCut_commute, clusterPowerLegCut_expVec S R hf]
  exact Submodule.subset_span ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hn),
    (clusterPowerOutside R)ᶜ.indicator f, amplitude_offBand (clusterPowerOutside_measurable R) hf,
    fun p hp => indicator_of_notMem
      (notMem_compl_iff.mpr (show p ∈ clusterPowerOutside R from hp)) _, rfl⟩

/-- Cutting a norm-dense coherent span in occupation and one-leg momentum
approximates every input that is fixed by those cuts. -/
theorem mem_closure_clusterPowerSpan (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {E R : ℝ} (hER : E ≤ c.hbar * R) {u : x.H.E}
    (huE : boundedEnergy x E u) (huN : finiteCount x N u) :
    u ∈ closure (clusterPowerSpan S N R : Set x.H.E) := by
  let P := clusterPowerCut S N R
  have hMap : Submodule.span ℂ (S.expVec '' {f | Amplitude f}) ≤
      (clusterPowerSpan S N R).comap P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact clusterPowerCut_expVec_mem S N R hf
  have h := mem_closure_image P.continuous.continuousAt (S.expVec_total u)
  rw [show P u = u from clusterPowerCut_fixed S hF hER huE huN] at h
  exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hMap hv) h

end QG.Scalar.Scattering
