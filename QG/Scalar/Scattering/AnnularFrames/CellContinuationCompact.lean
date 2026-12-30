import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedPolynomialProjection

/-! Finite prefix control and compact incident lists in the original Hilbert norm. -/

noncomputable section

open Set Filter
open scoped Topology

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel

variable {H : Hilbert}

/-- The strong images of individual vectors over all allowed continuations. -/
def continuationImages {ι : Type*} (T : ι → Op H) (K : Set H.E) : Set H.E :=
  ⋃ i, T i '' K

/-- A finite menu can be chosen separately at each input and precision. -/
theorem continuation_pointwise_of_finite_prefix {ι : Type*} (T : ι → Op H)
    (h : ∀ (v : H.E) (ε : ℝ), 0 < ε →
      ∃ m : ℕ, ∃ R : Fin m → Op H, ∀ i, ∃ j, dist (T i v) (R j v) < ε) :
    ∀ v, TotallyBounded (range (fun i => T i v)) := by
  intro v
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨m, R, hR⟩ := h v ε hε
  refine ⟨range (fun j => R j v), finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hR i
  exact mem_iUnion₂.mpr ⟨_, ⟨j, rfl⟩, hj⟩

/-- A uniform Lipschitz bound and pointwise strong precompactness suffice
for a joint precompact image of all inputs in any precompact list. -/
theorem continuationImages_totallyBounded {ι : Type*} (T : ι → Op H)
    (hT : ∀ v, TotallyBounded (range (fun i => T i v)))
    {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C) (hC0 : 0 ≤ C)
    {K : Set H.E} (hK : TotallyBounded K) :
    TotallyBounded (continuationImages T K) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  let δ := (ε / 2) / (C + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨s, hs, hKs⟩ := Metric.totallyBounded_iff.mp hK δ hδ
  classical
  have hnet (v : s) : ∃ t : Set H.E, t.Finite ∧
      range (fun i => T i v) ⊆ ⋃ y ∈ t, Metric.ball y (ε / 2) :=
    Metric.totallyBounded_iff.mp (hT v) (ε / 2) (half_pos hε)
  choose t ht htcover using hnet
  let := hs.fintype
  refine ⟨⋃ v, t v, finite_iUnion ht, ?_⟩
  intro w hw
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.mp hw
  obtain ⟨u, hu, hdu⟩ := mem_iUnion₂.mp (hKs hv)
  let u' : s := ⟨u, hu⟩
  obtain ⟨z, hz, hdz⟩ := mem_iUnion₂.mp (htcover u' (mem_range_self i))
  refine mem_iUnion₂.mpr ⟨z, mem_iUnion.mpr ⟨u', hz⟩, ?_⟩
  have hdu' : dist v u < δ := hdu
  have hstep : dist (T i v) (T i u) ≤ ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖T i‖ * dist v u := by rw [dist_eq_norm]; exact (T i).le_opNorm _
      _ ≤ (C + 1) * δ := mul_le_mul ((hC i).trans (le_add_of_nonneg_right zero_le_one))
        hdu'.le dist_nonneg (by positivity)
      _ = ε / 2 := by
        rw [mul_comm, div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)]
  exact (dist_triangle _ (T i u) _).trans_lt (by
    have hdz' : dist (T i u) z < ε / 2 := hdz
    linarith)

/-- Compactness means compact closure of the actual joint image. -/
theorem continuationImages_compactClosure {ι : Type*} (T : ι → Op H)
    (hT : ∀ v, TotallyBounded (range (fun i => T i v)))
    {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C) (hC0 : 0 ≤ C)
    {K : Set H.E} (hK : TotallyBounded K) :
    IsCompact (closure (continuationImages T K)) :=
  (continuationImages_totallyBounded T hT hC hC0 hK).closure.isCompact_of_isClosed isClosed_closure

end QG.Scalar.Scattering.AnnularFrame
