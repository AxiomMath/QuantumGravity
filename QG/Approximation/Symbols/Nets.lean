import QG.Approximation.Symbols.Batches
import QG.Approximation.Symbols.Samples
import QG.Approximation.Symbols.SpectralError

/-! Finite nets and their original nested spans. At a count inside a batch use the preceding complete net. -/

noncomputable section
open Set Filter Submodule
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def ApproximationNet (L : V →ₗ[ℝ] Slice) (R : ℝ) (U : Submodule ℝ V) : Prop :=
  ∀ v : V, ∀ A : ℝ, 0 < A → control (L v) ≤ A →
    ∃ w ∈ U, R^4 * ‖inL2 (L (v-w))‖ ≤ A * Real.sqrt (4 * tailMass)

def LocalizedList (L : V →ₗ[ℝ] Slice) (v : ℕ → V) : Prop :=
  ∃ M : ℕ, ∀ n, M ≤ n → ∃ R : ℝ, 1 ≤ R ∧
    (∀ w ∈ span ℝ (v '' Iio n), compactSpectrum (4*R) (L w)) ∧
    ApproximationNet L R (span ℝ (v '' Iio n))

theorem finite_net (L : V →ₗ[ℝ] Slice) (cut : ℝ → V → V)
    (hc : ∀ R v i, component i (L (cut R v)) = band R (component i (L v)))
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ s : Finset V, (∀ w ∈ s, compactSpectrum (2*R) (L w)) ∧
      ∀ U : Submodule ℝ V, ↑s ⊆ (U : Set V) → ApproximationNet L R U := by
  classical
  have hp : 0 < R := by linarith
  obtain ⟨s,hs,h⟩ := spectral_samples L R (1/(R^4 * (1+R)^4)) (by positivity)
  refine ⟨s.image (cut R),?_,fun U hu v A ha hv => ?_⟩
  · intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    exact band_support hp (hc R x)
  have hi : control (L (A⁻¹ • v)) ≤ 1 := by
    rw [map_smul, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha, mul_one]
    exact hv
  obtain ⟨x,hx,he⟩ := h _ hi
  have hw : cut R x ∈ U := hu (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  refine ⟨A • cut R x, U.smul_mem _ hw, ?_⟩
  have hh := spectral_norm_le (band_error hR hi (hs _ hx) (hc R x) he)
  rw [show v - A • cut R x = A • (A⁻¹ • v - cut R x) by
    rw [smul_sub, smul_inv_smul₀ ha.ne'], map_smul, map_smul, norm_smul,
    Real.norm_of_nonneg ha.le, mul_left_comm, map_sub]
  exact mul_le_mul_of_nonneg_left hh ha.le

open Batches

theorem localized_of_batches (L : V →ₗ[ℝ] Slice) (s : ℕ → Finset V)
    (hs : ∀ j, ∀ w ∈ s j, compactSpectrum (2*((j:ℝ)+1)) (L w))
    (hn : ∀ j, ∀ U : Submodule ℝ V, ↑(s j) ⊆ (U : Set V) → ApproximationNet L (j+1 : ℝ) U)
    (v : ℕ → V) (hp : ∀ n, ∃ k, n ≤ k ∧ span ℝ (v '' Iio n) = span ℝ (item s '' Iio k)) :
    LocalizedList L v := by
  refine ⟨start s 1, fun n h => ?_⟩
  obtain ⟨k,hk,he⟩ := hp n
  have h1 := (stage_ge s).mpr (h.trans hk)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
  refine ⟨j+1,by simp,?_,?_⟩
  · rw [he]
    intro w hw
    apply compactSpectrum.span L _ hw
    rintro _ ⟨i,hi,rfl⟩
    rcases item_spec s i with hs'|hz
    · have hi' : stage s i ≤ j.succ := by
        rw [← hj, stage_le]
        exact lt_trans hi (Nat.find_spec (reaches s k))
      have hl : (stage s i : ℝ) ≤ j + 1 := by exact_mod_cast hi'
      exact fun a x hx => hs _ _ hs' a x (by linarith)
    · rw [hz, map_zero]
      intro a x _
      rw [map_zero]
      rfl
  · apply hn j
    rw [he]
    have hu : start s (j+1) ≤ k := (stage_ge s).mp hj.ge
    exact (capture s j).trans ((image_mono (Iio_subset_Iio hu)).trans subset_span)

variable [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem localized_list (L : V →ₗ[ℝ] Slice) (hL : Function.Injective L)
    (cut : ℝ → V → V)
    (hc : ∀ R v i, component i (L (cut R v)) = band R (component i (L v)))
    (ht : ∀ v, Tendsto (fun R => cut R v) atTop (𝓝 v))
    (a : ℕ → V) (ha : LinearIndependent ℝ a) (hd : Dense (span ℝ (range a) : Set V)) :
    ∃ v : ℕ → V, Orthonormal ℝ ((inL2.toLinearMap.comp L) ∘ v) ∧
      Dense (span ℝ (range v) : Set V) ∧ LocalizedList L v := by
  classical
  choose t hs hn using fun j : ℕ => finite_net L cut hc (j+1) (by simp)
  let s := fun j : ℕ => t j ∪ (Finset.range j).image (fun i => cut (j+1) (a i))
  let U := span ℝ (range (item s))
  have hsub : range a ⊆ (U.topologicalClosure : Set V) := by
    rintro _ ⟨i,rfl⟩
    have ht' : Tendsto (fun j : ℕ => cut (j+1) (a i)) atTop (𝓝 (a i)) :=
      (ht (a i)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    apply mem_closure_of_tendsto ht'
    filter_upwards [eventually_gt_atTop i] with j hj
    have hm : cut (j+1) (a i) ∈ s j := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr hj,rfl⟩)
    exact subset_span (image_subset_range _ _ (capture s j hm))
  have hd' : Dense (U : Set V) := by
    intro x
    exact isClosed_closure.closure_subset
      (closure_mono (show (span ℝ (range a) : Set V) ⊆ closure (U : Set V)
        from span_le.mpr hsub) (hd x))
  obtain ⟨v,hv,hfull,hp⟩ := prune (inL2.toLinearMap.comp L)
    (inL2_injective.comp hL) a ha (item s) hd'
  refine ⟨v,hv,hfull,localized_of_batches L s ?_ ?_ v hp⟩
  · intro j w hw
    rcases Finset.mem_union.mp hw with h|h
    · exact hs j _ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact band_support (by positivity) (hc _ _)
  · intro j V' h
    exact hn j _ (fun x hx => h (Finset.mem_union_left _ hx))

end QG.Approximation
