import QG.Scalar.Geometry.ForwardRates.ForwardFrozenOverlap
import QG.Scalar.Geometry.ForwardRates.ForwardPrimalTest

/-! The continuous entrywise test controls the norms in frozen uniqueness. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private lpNorm_prodMk_le from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousNorm

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem norm_pi_le_sum_norm {ι : Type*} [Fintype ι]
    {E : Type*} [SeminormedAddCommGroup E] (v : ι → E) :
    ‖v‖ ≤ ∑ i, ‖v i‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)

private theorem lpNorm_pi_three_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {f : ι → Space3 → E} (hf : ∀ i, MemLp (f i) 3 volume) :
    lpNorm (fun x i => f i x) 3 volume ≤ ∑ i, lpNorm (f i) 3 volume := by
  let F (i : ι) := norm ∘ f i
  have hF (i : ι) : MemLp (F i) 3 volume := (hf i).norm
  have hSum := memLp_finsetSum' Finset.univ (fun i _ => hF i)
  refine (lpNorm_mono_real (f := fun x i => f i x) hSum fun x => ?_).trans ?_
  · simpa only [Finset.sum_apply, F, Function.comp_apply] using norm_pi_le_sum_norm (fun i => f i x)
  · refine (lpNorm_sum_le (s := Finset.univ) (fun i _ => hF i) (by norm_num)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => lpNorm_norm (hf i).aestronglyMeasurable _

/-- For two slices with bounded metric and Lebesgue L³ rate entries, the
entrywise test bounds the metric difference pointwise and the joint rate
difference in L³. -/
theorem forward_primal_test_bounds {Y y : Amp} {b a : Aux} {B : ℝ}
    (hY : ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units Y b)
      (fun _ => spatialMomentum units Y b) B)
    (hy : ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units y a)
      (fun _ => spatialMomentum units y a) B) :
    (∀ x, ‖forwardMetricValue Y b x - forwardMetricValue y a x‖ ≤ forwardPrimalTest Y y b a) ∧
    MemLp (forwardPrimalRate Y b - forwardPrimalRate y a) 3 volume ∧
    lpNorm (forwardPrimalRate Y b - forwardPrimalRate y a) 3 volume ≤ forwardPrimalTest Y y b a := by
  let V (i j : Axis) (x : Space3) := ‖spatialMetric units Y b x i j - spatialMetric units y a x i j‖
  let G (k i j : Axis) := entryD (spatialMetric units Y b) k i j - entryD (spatialMetric units y a) k i j
  let M (i j : Axis) (x : Space3) := spatialMomentum units Y b x i j - spatialMomentum units y a x i j
  let v := ∑ i, ∑ j, sSup (range (V i j))
  let g := ∑ k, ∑ i, ∑ j, lpNorm (G k i j) 3 volume
  let m := ∑ i, ∑ j, lpNorm (M i j) 3 volume
  have hz : (0 : ℝ) ∈ ({0} : Set ℝ) := mem_singleton _
  have hv (i j : Axis) (x : Space3) : V i j x ≤ sSup (range (V i j)) := by
    apply le_csSup _ (mem_range_self x)
    exact ⟨B+B, forall_mem_range.mpr fun x =>
      (norm_sub_le _ _).trans (add_le_add ((hY 0 hz i j).1 x) ((hy 0 hz i j).1 x))⟩
  have hv₀ : 0 ≤ v :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (norm_nonneg _).trans (hv i j 0)
  have hg₀ : 0 ≤ g := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hm₀ : 0 ≤ m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hg (k i j : Axis) : MemLp (G k i j) 3 volume :=
    ((hY 0 hz i j).2.1 k).sub ((hy 0 hz i j).2.1 k)
  have hm (i j : Axis) : MemLp (M i j) 3 volume :=
    (hY 0 hz i j).2.2.sub (hy 0 hz i j).2.2
  have hG : MemLp (fun x k i j => G k i j x) 3 volume :=
    MemLp.of_eval fun k => MemLp.of_eval fun i => MemLp.of_eval (hg k i)
  have hM : MemLp (fun x i j => M i j x) 3 volume :=
    MemLp.of_eval fun i => MemLp.of_eval (hm i)
  have hGnorm : lpNorm (fun x k i j => G k i j x) 3 volume ≤ g :=
    (lpNorm_pi_three_le (f := fun k x i j => G k i j x)
      (fun k => MemLp.of_eval fun i => MemLp.of_eval (hg k i))).trans
      (Finset.sum_le_sum fun k _ =>
        (lpNorm_pi_three_le (fun i => MemLp.of_eval (hg k i))).trans
          (Finset.sum_le_sum fun i _ => lpNorm_pi_three_le (hg k i)))
  have hMnorm : lpNorm (fun x i j => M i j x) 3 volume ≤ m :=
    (lpNorm_pi_three_le (fun i => MemLp.of_eval (hm i))).trans
      (Finset.sum_le_sum fun i _ => lpNorm_pi_three_le (hm i))
  have hRate : forwardPrimalRate Y b - forwardPrimalRate y a =
      (fun x => ((fun k i j => G k i j x), fun i j => M i j x)) := rfl
  refine ⟨fun x => ?_, ?_, ?_⟩
  · let U := forwardMetricValue Y b x - forwardMetricValue y a x
    change ‖U‖ ≤ v + g + m
    have hU : ‖U‖ ≤ v := (norm_pi_le_sum_norm U).trans
      (Finset.sum_le_sum fun i _ => (norm_pi_le_sum_norm (U i)).trans
        (Finset.sum_le_sum fun j _ => hv i j x))
    linarith
  · rw [hRate]
    exact MemLp.of_fst_snd ⟨hG,hM⟩
  · rw [hRate]
    change lpNorm (fun x => ((fun k i j => G k i j x), fun i j => M i j x)) 3 volume ≤ v + g + m
    have h := (lpNorm_prodMk_le hG hM).trans (add_le_add hGnorm hMnorm)
    linarith

/-- If the continuous primal test is below the uniform neighbourhood margin,
the order-five stationary root equals the literal order-six solve when the
lower root itself satisfies the frozen value and rate tests. -/
theorem radial_forward_orderFive_overlap_of_primal_test
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ r > (0 : ℝ), ∀ t ∈ K,
      ∀ {I : Set ℝ} {f : ℝ → Amp} {d : ℝ} {B : ℕ → ℝ},
      t ∈ I → slab I A.y d f A.solve →
      Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t) →
      ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 5),
      Energy.RegularPoint units (f t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
      (∀ w : TestAux, compactAux w → weakVariation units (f t) a (testAux w) = 0) →
      (∀ q x, dirichletValue 3 (z q) x = auxiliarySlot a q x) →
      let b := A.solve t (f t)
      let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
      let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
      let V (x : Space3) := (baseDensityValues units (f t) a x).coords
      let D (x : Space3) := (baseDensityRates units (f t) a x).coords
      (∀ x, ‖V x - V₀ x‖ < r) → MemLp (D - D₀) 3 volume → lpNorm (D - D₀) 3 volume < r →
      (∃ C : ℝ,
        ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units (f t) b)
          (fun _ => spatialMomentum units (f t) b) C ∧
        ForwardPrimalSlices ({0} : Set ℝ) (fun _ => spatialMetric units (A.y t) (A.a t))
          (fun _ => spatialMomentum units (A.y t) (A.a t)) C) →
      forwardPrimalTest (f t) (A.y t) b (A.a t) < r →
      a = b := by
  obtain ⟨v, hv, k, hk, hOverlap⟩ := radial_forward_orderFive_overlap_of_primal_close A hK
  let r := min v k
  refine ⟨r, lt_min hv hk, fun t ht I f d B htI hSlab hChart a z ha hReg hZero hz => ?_⟩
  intro b V₀ D₀ V D hVal hMem hRate hSlices hTest
  obtain ⟨_, hActual, hCentre⟩ := hSlices
  obtain ⟨hMetric, hRateMem, hRateBound⟩ := forward_primal_test_bounds hActual hCentre
  exact hOverlap t ht htI hSlab hChart a z ha hReg hZero hz
    (fun x => ⟨(hVal x).trans_le (min_le_left v k),
      ((hMetric x).trans_lt hTest).trans_le (min_le_left v k)⟩)
    hMem (hRate.trans_le (min_le_right v k)) hRateMem
    ((hRateBound.trans_lt hTest).trans_le (min_le_right v k))

/-- A single entrance radius and a single frozen neighbourhood work on the
installed buffered slab. At each admissible fixed launch the primal test is
continuous, and every date passing the tests identifies the lower root. -/
theorem radial_forward_buffered_orderFive_overlap_of_primal_test
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t₀ ∈ K, ∀ Y₀, admissible (A.y t₀) ε Y₀ →
      let Y (t : ℝ) := A.flow t₀ t Y₀
      let b (t : ℝ) := A.solve t (Y t)
      let test (t : ℝ) := forwardPrimalTest (Y t) (A.y t) (b t) (A.a t)
      ContinuousOn test K ∧ ∀ t ∈ K, ∀ (a : Aux) (z : AuxiliarySlot → ScalarCompletion 5),
        Energy.RegularPoint units (Y t) a → (∀ u ∈ auxFields a, ContDiff ℝ 2 u) →
        (∀ w : TestAux, compactAux w → weakVariation units (Y t) a (testAux w) = 0) →
        (∀ q x, dirichletValue 3 (z q) x = auxiliarySlot a q x) →
        (∀ x, ‖(baseDensityValues units (Y t) a x).coords -
          (baseDensityValues units (A.y t) (A.a t) x).coords‖ < r) →
        let D := (fun x => (baseDensityRates units (Y t) a x).coords) -
          (fun x => (baseDensityRates units (A.y t) (A.a t) x).coords)
        MemLp D 3 volume → lpNorm D 3 volume < r → test t < r → a = b t := by
  obtain ⟨I,_,_,hKI,_,_,_,d,_,ε₁,hε₁,_,⟨B,hChart⟩,_,_,hMove⟩ := A.moves K hK
  obtain ⟨ε₂,hε₂,hIncrements⟩ := radial_forward_buffered_primal_increments A hK hc
  obtain ⟨ε₃,hε₃,hContinuous⟩ := radial_forward_buffered_primal_test_continuous A hK hc
  obtain ⟨r,hr,hOverlap⟩ := radial_forward_orderFive_overlap_of_primal_test A hK
  let ε := min ε₁ (min ε₂ ε₃)
  refine ⟨ε,lt_min hε₁ (lt_min hε₂ hε₃),r,hr,fun t₀ ht₀ Y₀ hY₀ => ?_⟩
  have hAdmissible {ε' : ℝ} (h : ε ≤ ε') : admissible (A.y t₀) ε' Y₀ :=
    ⟨hY₀.1,hY₀.2.trans_le h⟩
  have hSlab := ((hMove t₀ ht₀).2.2.2.1 Y₀ (hAdmissible (min_le_left _ _))).2
  have hInc := hIncrements t₀ ht₀ Y₀
    (hAdmissible ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C,hC,hActual,_⟩ := hInc false
  obtain ⟨D,hD,hCentre,_⟩ := hInc true
  intro Y b test
  refine ⟨hContinuous t₀ ht₀ Y₀ (hAdmissible ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
  intro t ht a z ha hReg hZero hz hVal dRate hRateMem hRate hTest
  refine hOverlap t ht (hKI ht) hSlab (hChart t (hKI ht)) a z ha hReg hZero hz hVal
    hRateMem hRate ⟨C+D, ?_, ?_⟩ hTest
  · intro _ _ i j
    obtain ⟨hValue,hEntries⟩ := hActual t ht i j
    exact ⟨fun x => (hValue x).trans (le_add_of_nonneg_right hD),hEntries⟩
  · intro _ _ i j
    obtain ⟨hValue,hEntries⟩ := hCentre t ht i j
    exact ⟨fun x => (hValue x).trans (le_add_of_nonneg_left hC),hEntries⟩

end QG.Scalar.Geometry.Dirichlet
