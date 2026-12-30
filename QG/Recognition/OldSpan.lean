import QG.Recognition.Total

/-! Express the extension's zero-distance condition as totality of the original
columns in the extended space. -/

noncomputable section
open Finsupp
open scoped InnerProductSpace
namespace QG.Recognition
open ScalarModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem supportedCombination {X Y : Type*} (v : X → H) (j : Y → X) (c : X →₀ ℂ)
    (hc : ∀ w ∈ c.support, w ∈ Set.range j) :
    linearCombination ℂ v c ∈ Submodule.span ℂ (Set.range (v ∘ j)) := by
  rw [linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro w hw
  obtain ⟨u, rfl⟩ := hc w hw
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

theorem supportedPush {X Y : Type*} (j : Y → X) (c : Y →₀ ℂ) :
    ∀ w ∈ (mapDomain j c).support, w ∈ Set.range j := by
  intro w hw
  by_contra hn
  exact (mem_support_iff.mp hw) (mapDomain_of_notMem_range c w hn)

theorem formDistance (v : Extended → H) (x : Extended) (c : Extended →₀ ℂ) :
    (form (Matrix.gram ℂ v) (single x 1 - c) (single x 1 - c)).re =
      dist (v x) (linearCombination ℂ v c) ^ 2 := by
  rw [form_gram, map_sub, linearCombination_single, one_smul, dist_eq_norm]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (v x - linearCombination ℂ v c)

theorem oldSpanOfTotal (v : Extended → H) (h : Total (v ∘ old)) :
    OldSpan (Matrix.gram ℂ v) := by
  intro x ε hε
  obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp h (v x) ε hε
  refine ⟨mapDomain old c, supportedPush old c, ?_⟩
  dsimp only
  rw [formDistance, linearCombination_mapDomain]
  exact pow_lt_pow_left₀ hc dist_nonneg (by decide)

theorem totalOfOldSpan (v : Extended → H) (h : Total v) (hs : OldSpan (Matrix.gram ℂ v)) :
    Total (v ∘ old) := by
  rw [totalSpan]
  apply Dense.of_closure
  apply ((totalSpan _).mp h).mono
  rw [← Submodule.topologicalClosure_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  rw [Submodule.topologicalClosure_coe]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨c, hc, he⟩ := hs x ε hε
  dsimp only at he
  rw [formDistance] at he
  exact ⟨_, supportedCombination v old c hc, (sq_lt_sq₀ dist_nonneg hε.le).mp he⟩

theorem extendedTotal (L : Kernel Extended) (hs : OldSpan L.matrix) :
    Total (L.vector ∘ old) :=
  totalOfOldSpan L.vector L.total (by
    have hg : Matrix.gram ℂ L.vector = L.matrix := Matrix.ext L.inner_vector
    rwa [hg])

end QG.Recognition
