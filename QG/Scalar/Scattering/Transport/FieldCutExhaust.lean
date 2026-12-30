import QG.Scalar.Scattering.Transport.FieldCutRange
import QG.Scalar.Scattering.Transport.FieldCutRelabel
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import Mathlib.Logic.Equiv.List

/-! Scalar tests can be exhausted by measurable pieces of a countable cover. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {g k : ℕ} {v : ℕ → Shell k → ℂ}

/-- Restricting the test to a fixed measurable set preserves it. -/
theorem FieldCutTest.indicator (h : FieldCutTest c g v) {D : Set (Shell k)}
    (hD : MeasurableSet D) : FieldCutTest c g (fun j => D.indicator (v j)) := by
  let m := D.indicator (fun _ : Shell k => (1 : ℂ))
  have hm : Measurable m := measurable_const.indicator hD
  have hb (q : Shell k) : ‖m q‖ ≤ (1 : ℝ) := by
    by_cases hq : q ∈ D <;> simp [m, hq]
  refine (h.mul hm hb).congr fun j => ae_of_all _ fun q => ?_
  by_cases hq : q ∈ D <;> simp [m, hq]

private theorem fieldCutTest_finsetCover {ι : Type*} (D : ι → Set (Shell k))
    (hD : ∀ i, MeasurableSet (D i)) (hTest : ∀ i, FieldCutTest c g (fun j => (D i).indicator (v j)))
    (I : Finset ι) : FieldCutTest c g (fun j => (⋃ i ∈ I, D i).indicator (v j)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using
      (show FieldCutTest c g (fun (_ : ℕ) (_ : Shell k) => (0 : ℂ)) from FieldCutTest.zero)
  | insert i I hi ih =>
    rw [show (⋃ a ∈ insert i I, D a) = D i ∪ (⋃ a ∈ I, D a) by
      change (⋃ a ∈ (↑(insert i I) : Set ι), D a) = _
      rw [Finset.coe_insert, Set.biUnion_insert]
      rfl]
    refine ((hTest i).add (ih.indicator (hD i).compl)).congr fun j => ae_of_all _ fun q => ?_
    by_cases hq : q ∈ D i
    · simp [hq]
    · by_cases hq' : q ∈ ⋃ a ∈ I, D a <;> simp [hq, hq']

/-- A uniformly Lebesgue-`L²` bounded family satisfies the scalar test if
its restrictions to a countable measurable cover of its supports do.
The cover may overlap and only needs to hold almost everywhere at each date. -/
theorem FieldCutTest.of_cover {ι : Type*} [Countable ι] (D : ι → Set (Shell k))
    (hD : ∀ i, MeasurableSet (D i)) (hv : ∀ j, MemLp (v j) 2 volume)
    (hNorm : ∃ C : ℝ, ∀ j, (∫ q, ‖v j q‖ ^ 2) ≤ C)
    (hCover : ∀ j, ∀ᵐ q ∂volume, v j q ≠ 0 → ∃ i, q ∈ D i)
    (hTest : ∀ i, FieldCutTest c g (fun j => (D i).indicator (v j))) :
    FieldCutTest c g v := by
  classical
  refine ⟨hv, fun u hu huLp t ht s => ?_⟩
  obtain ⟨C, hC⟩ := hNorm
  obtain ⟨d, hd, hmajor⟩ := hu.majorant s
  let A (I : Finset ι) : Set (Shell k) := ⋃ i ∈ I, D i
  let covered : Set (Shell k) := ⋃ i, D i
  let tail (I : Finset ι) := (covered \ A I).indicator (fun q => ‖d q‖)
  have hA (I : Finset ι) : MeasurableSet (A I) :=
    I.measurableSet_biUnion fun i _ => hD i
  have hTail (I : Finset ι) : MemLp (tail I) 2 volume :=
    hd.norm.indicator ((MeasurableSet.iUnion hD).diff (hA I)).nullMeasurableSet
  have hTail₀ (I : Finset ι) (q : Shell k) : 0 ≤ tail I q := by
    by_cases hq : q ∈ covered \ A I <;> simp [tail, hq]
  have htailZero (q : Shell k) : ∀ᶠ I : Finset ι in atTop, tail I q = 0 := by
    by_cases hq : q ∈ covered
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with I hI
      have hqA : q ∈ A I := mem_iUnion₂.mpr ⟨i, hI (Finset.mem_singleton_self i), hi⟩
      simp [tail, show q ∉ covered \ A I from fun h => h.2 hqA]
    · exact Eventually.of_forall fun I => by
        simp [tail, show q ∉ covered \ A I from fun h => hq h.1]
  have htendsto : Tendsto (fun I : Finset ι => ∫ q, (tail I q) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (fun q => ‖d q‖ ^ 2)
      (F := fun I q => (tail I q) ^ 2) (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun I => (hTail I).aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun I => ae_of_all _ fun q => by
        by_cases hq : q ∈ covered \ A I
        · simp [tail, hq, Real.norm_of_nonneg (sq_nonneg _)]
        · simpa [tail, hq] using sq_nonneg (d q))
      (hd.integrable_norm_pow (by decide : 2 ≠ 0))
      (ae_of_all _ fun q => tendsto_const_nhds.congr' ((htailZero q).mono fun I hI => by simp [hI]))
    simpa only [integral_zero] using h
  let pairing (j : ℕ) := ∫ q, conj (v j q) * u (t j) q s
  let coveredPairing (I : Finset ι) (j : ℕ) := ∫ q, conj ((A I).indicator (v j) q) * u (t j) q s
  have herror (I : Finset ι) (j : ℕ) :
      ‖pairing j - coveredPairing I j‖ ≤ Real.sqrt C * Real.sqrt (∫ q, (tail I q) ^ 2) := by
    have hFull : Integrable (fun q => conj (v j q) * u (t j) q s) :=
      (hv j).star.integrable_mul (huLp (t j) s)
    have hCut : Integrable (fun q => conj ((A I).indicator (v j) q) * u (t j) q s) :=
      ((hv j).indicator (hA I).nullMeasurableSet).star.integrable_mul (huLp (t j) s)
    unfold pairing coveredPairing
    rw [← integral_sub hFull hCut]
    refine (norm_integral_le_of_norm_le ((hv j).norm.integrable_mul (hTail I)) ?_).trans ?_
    · filter_upwards [hCover j, hmajor (t j)] with q hq huq
      change ‖conj (v j q) * u (t j) q s - conj ((A I).indicator (v j) q) * u (t j) q s‖ ≤
        ‖v j q‖ * tail I q
      by_cases hqA : q ∈ A I
      · simp [hqA, mul_nonneg (norm_nonneg _) (hTail₀ I q)]
      · by_cases hqC : q ∈ covered
        · simp only [indicator_of_notMem hqA, map_zero, zero_mul, sub_zero, norm_mul,
            Complex.norm_conj, tail,
            indicator_of_mem (show q ∈ covered \ A I from ⟨hqC, hqA⟩)]
          exact mul_le_mul_of_nonneg_left (huq.trans (le_abs_self _)) (norm_nonneg _)
        · have hzero : v j q = 0 := by
            by_contra hn
            exact hqC (mem_iUnion.mpr (hq hn))
          simp [hzero, hqA]
    · exact (integral_mul_le_sqrt_integral_sq_mul (hv j).norm (hTail I)
        (fun _ => norm_nonneg _) (hTail₀ I)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC j)) (Real.sqrt_nonneg _))
  have herrorSmall : Tendsto (fun I : Finset ι => Real.sqrt C * Real.sqrt (∫ q, (tail I q) ^ 2))
      atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp htendsto).const_mul (Real.sqrt C)
    change Tendsto (fun I => Real.sqrt C * Real.sqrt (∫ q, (tail I q) ^ 2)) atTop
      (𝓝 (Real.sqrt C * Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero, mul_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨I, hI⟩ := (herrorSmall.eventually_lt_const (half_pos hε)).exists
  have hpair := (fieldCutTest_finsetCover D hD hTest I).pair u hu huLp t ht s
  filter_upwards [Metric.tendsto_nhds.mp hpair (ε/2) (half_pos hε)] with j hj
  change dist (pairing j) 0 < ε
  change dist (coveredPairing I j) 0 < ε/2 at hj
  rw [dist_zero_right] at hj ⊢
  calc
    ‖pairing j‖ = ‖(pairing j - coveredPairing I j) + coveredPairing I j‖ := by rw [sub_add_cancel]
    _ ≤ ‖pairing j - coveredPairing I j‖ + ‖coveredPairing I j‖ := norm_add_le _ _
    _ < ε := by linarith only [(herror I j).trans_lt hI, hj]

end QG.Scalar.Scattering
