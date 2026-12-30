import QG.Canonical.StationPlacement
import QG.Scalar.Fields.Peierls.WaitCausalHomogeneous

/-! Finite superposition of the original compact launch Green fields. -/

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Scalar.Fields QG.Scalar.Geometry.ADM

set_option autoImplicit false
set_option maxHeartbeats 1000000

def launchSourceAt (p : Four) : Source →ₗ[ℝ] Tensor × ℝ where
  toFun u := (u.1 p,u.2 p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem launch_mem_locus_sum {ι : Type*} [Fintype ι] (J : ι → Source) (a : ι → ℝ)
    (hJ : Pairwise fun i j => Disjoint (locus (J i)) (locus (J j)))
    {i : ι} (ha : a i ≠ 0) {q : Four} (hq : q ∈ locus (J i)) :
    q ∈ locus (∑ j, a j • J j) := by
  classical
  let eval (p : Four) := launchSourceAt p
  let K := ∑ j, a j • J j
  by_contra hn
  have hEq {F : Source} (hp : q ∉ locus F) :
      ∀ᶠ p in 𝓝 q, eval p F = 0 := by
    have h₁ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (Or.inl h))
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (Or.inr h))
    filter_upwards [h₁,h₂] with p h₁p h₂p
    exact Prod.ext h₁p h₂p
  have hOthers : ∀ᶠ p in 𝓝 q, ∀ j : ι, j ≠ i → eval p (J j) = 0 := by
    rw [eventually_all]
    intro j
    by_cases hji : j = i
    · filter_upwards [] with p hp
      exact False.elim (hp hji)
    · exact (hEq (fun h => Set.disjoint_left.mp (hJ hji) h hq)).mono fun _ h _ => h
  have hi : ∀ᶠ p in 𝓝 q, eval p (J i) = 0 := by
    filter_upwards [hEq hn,hOthers] with p hK hOthers
    change eval p (∑ j, a j • J j) = 0 at hK
    rw [map_sum] at hK
    simp only [map_smul] at hK
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hOthers j hj, smul_zero])
      (fun hi => (hi (Finset.mem_univ i)).elim)] at hK
    exact (smul_eq_zero.mp hK).resolve_left ha
  have h₁ : q ∉ tsupport (J i).1 :=
    notMem_tsupport_iff_eventuallyEq.mpr (hi.mono fun _ hp => congrArg Prod.fst hp)
  have h₂ : q ∉ tsupport (J i).2 :=
    notMem_tsupport_iff_eventuallyEq.mpr (hi.mono fun _ hp => congrArg Prod.snd hp)
  change q ∈ tsupport (J i).1 ∨ q ∈ tsupport (J i).2 at hq
  exact hq.elim h₁ h₂

private theorem launch_eq_smul {c : Constants} {g : Metric4} {φ : Function4} {u : Source}
    {p : Four} {Q : Tensor × ℝ} (a : ℝ)
    (h : HasDerivAt (fun s : ℝ => fieldEq c (g+s • u.1) (φ+s • u.2) p) Q 0) :
    HasDerivAt (fun s : ℝ => fieldEq c (g+s • (a • u).1) (φ+s • (a • u).2) p)
      (a • Q) 0 := by
  have ht : HasDerivAt (fun s : ℝ => a*s) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have he : (fun s : ℝ => fieldEq c (g+s • u.1) (φ+s • u.2) p) ∘ (fun s => a*s) =
      (fun s : ℝ => fieldEq c (g+s • (a • u).1) (φ+s • (a • u).2) p) := by
    funext s
    change fieldEq c (g+(a*s) • u.1) (φ+(a*s) • u.2) p =
      fieldEq c (g+s • (a • u.1)) (φ+s • (a • u.2)) p
    rw [smul_smul, smul_smul, mul_comm s a]
  have hc := h.scomp_of_eq 0 ht (by simp)
  rw [he] at hc
  exact hc

private theorem launch_eq_entries {I : Set ℝ} (hI : IsOpen I) {u : Metric4}
    (hu : ContDiffOn ℝ ∞ u (Prod.fst ⁻¹' I)) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => u p i j) (Prod.fst ⁻¹' I) := by
  intro p hp
  exact (contDiffAt_metric_iff.mp
    (hu.contDiffAt ((hI.preimage continuous_fst).mem_nhds hp)) i j).contDiffWithinAt

private theorem launch_eq_add {c : Constants} {I : Set ℝ} (hI : IsOpen I)
    {g : Metric4} {φ : Function4}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) (Prod.fst ⁻¹' I))
    (hφ : ContDiffOn ℝ ∞ φ (Prod.fst ⁻¹' I))
    {U V : Source} (hu : ContDiffOn ℝ ∞ U.1 (Prod.fst ⁻¹' I))
    (hu₂ : ContDiffOn ℝ ∞ U.2 (Prod.fst ⁻¹' I))
    (hv : ContDiffOn ℝ ∞ V.1 (Prod.fst ⁻¹' I))
    (hv₂ : ContDiffOn ℝ ∞ V.2 (Prod.fst ⁻¹' I))
    {p : Four} (hp : p.1 ∈ I) (hdet : (g p).det ≠ 0) {Q R : Tensor × ℝ}
    (hQ : HasDerivAt (fun s : ℝ => fieldEq c (g+s • U.1) (φ+s • U.2) p) Q 0)
    (hR : HasDerivAt (fun s : ℝ => fieldEq c (g+s • V.1) (φ+s • V.2) p) R 0) :
    HasDerivAt (fun s : ℝ => fieldEq c (g+s • (U+V).1) (φ+s • (U+V).2) p) (Q+R) 0 := by
  have hNeg := launch_eq_smul (-1) hR
  simp only [neg_one_smul] at hNeg
  have hSub := hasDerivAt_fieldEq_sub (hI.preimage continuous_fst) hg hφ
    (launch_eq_entries hI hu) hu₂
    (launch_eq_entries hI (show ContDiffOn ℝ ∞ (-V).1 (Prod.fst ⁻¹' I) from hv.neg))
    hv₂.neg hp hdet hQ hNeg
  simpa only [sub_neg_eq_add] using hSub

private theorem launch_green_sums {ι : Type*} {c : Constants} {I : Set ℝ}
    (hI : IsOpen I) {g : Metric4} {φ : Function4}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) (Prod.fst ⁻¹' I))
    (hφ : ContDiffOn ℝ ∞ φ (Prod.fst ⁻¹' I))
    (hdet : ∀ p : Four, p.1 ∈ I → (g p).det ≠ 0)
    {J U : ι → Source} (a : ι → ℝ) {r : Bool}
    (hU : ∀ i, Green c g φ I (J i) (U i) r) (s : Finset ι) :
    let v := ∑ i ∈ s, a i • U i
    (∀ n : ℕ, ContDiffOn ℝ n v.1 (Prod.fst ⁻¹' I) ∧
      ContDiffOn ℝ n v.2 (Prod.fst ⁻¹' I)) ∧
    ∀ p : Four, p.1 ∈ I → (v.1 p).IsSymm ∧
      HasDerivAt (fun t : ℝ => fieldEq c (g+t • v.1) (φ+t • v.2) p)
        (launchSourceAt p (∑ i ∈ s, a i • J i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, map_zero]
      exact ⟨fun _ => ⟨contDiffOn_const,contDiffOn_const⟩,
        fun p _ => ⟨Matrix.isSymm_zero,hasDerivAt_const _ _⟩⟩
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Prod.fst_add, Prod.snd_add]
      have hReg (n : ℕ) :
          ContDiffOn ℝ n (a i • (U i).1) (Prod.fst ⁻¹' I) ∧
          ContDiffOn ℝ n (a i • (U i).2) (Prod.fst ⁻¹' I) :=
        ⟨contDiffOn_const.smul ((hU i).1 n).1, contDiffOn_const.smul ((hU i).1 n).2⟩
      refine ⟨fun n => ⟨(hReg n).1.add (ih.1 n).1,(hReg n).2.add (ih.1 n).2⟩,?_⟩
      intro p hp
      refine ⟨(((hU i).2 p hp).1.smul (a i)).add (ih.2 p hp).1,?_⟩
      rw [map_add, map_smul]
      exact launch_eq_add hI hg hφ (contDiffOn_infty.mpr fun n => (hReg n).1)
        (contDiffOn_infty.mpr fun n => (hReg n).2)
        (contDiffOn_infty.mpr fun n => (ih.1 n).1)
        (contDiffOn_infty.mpr fun n => (ih.1 n).2)
        hp (hdet p hp) (launch_eq_smul (a i) ((hU i).2 p hp).2.1) (ih.2 p hp).2

theorem stationLaunch_green_sum {ι : Type*} [Fintype ι] {c : Constants} {I : Set ℝ}
    (hI : IsOpen I) {g : Metric4} {φ : Function4}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) (Prod.fst ⁻¹' I))
    (hφ : ContDiffOn ℝ ∞ φ (Prod.fst ⁻¹' I))
    (hdet : ∀ p : Four, p.1 ∈ I → (g p).det ≠ 0)
    {J U : ι → Source} (a : ι → ℝ) {r : Bool}
    (hJ : Pairwise fun i j => Disjoint (locus (J i)) (locus (J j)))
    (hU : ∀ i, Green c g φ I (J i) (U i) r) :
    Green c g φ I (∑ i, a i • J i) (∑ i, a i • U i) r := by
  classical
  have hSum := launch_green_sums hI hg hφ hdet a hU Finset.univ
  refine ⟨hSum.1, fun p hp => ⟨(hSum.2 p hp).1,(hSum.2 p hp).2,?_⟩⟩
  intro hpU
  have hNonzero : ∃ i, a i ≠ 0 ∧ launchSourceAt p (U i) ≠ 0 := by
    by_contra! h
    apply hpU
    change launchSourceAt p (∑ i, a i • U i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    by_cases ha : a i = 0
    · simp [ha]
    · simp [h i ha]
  obtain ⟨i,ha,hi⟩ := hNonzero
  obtain ⟨q,hq,hReach⟩ := ((hU i).2 p hp).2.2 hi
  exact ⟨q,launch_mem_locus_sum J a hJ ha hq,hReach⟩

end QG.Scalar.Measurements.Stations
