import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellInternal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Complementary reads from the prescribed orthonormal coefficient axes. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedBasis

open MovingCellInternal (Allowed basis complement)

local notation "Label" => (Front.Fine × ℝ)

variable {H : Hilbert} {μ : Measure Label} {N : ℕ}
  (g : Bool × Allowed N → Lp H.E 2 μ) (hg : Orthonormal ℂ g)

include hg in
private theorem parity_orthonormal (parity : Bool) :
    Orthonormal ℂ (fun i => g (parity, i)) :=
  hg.comp (fun i => (parity, i)) (fun _ _ h => congrArg Prod.snd h)

/-- Synthesize either parity using the actual moving-cell complement coordinates. -/
def read (parity : Bool) : (complement N).E →ₗᵢ[ℂ] Lp H.E 2 μ :=
  (parity_orthonormal g hg parity).orthogonalFamily.linearIsometry.comp
    (basis N).repr.toLinearIsometry

@[simp] theorem read_basis (parity : Bool) (i : Allowed N) :
    read g hg parity (basis N i) = g (parity, i) := by
  change (parity_orthonormal g hg parity).orthogonalFamily.linearIsometry
    ((basis N).repr (basis N i)) = _
  rw [HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]

private theorem map_read_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (parity : Bool) (L : Lp H.E 2 μ →L[ℂ] E) (hL : ∀ i, L (g (parity, i)) = 0)
    (u : (complement N).E) : L (read g hg parity u) = 0 := by
  have hz : L.comp (read g hg parity).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext_on (s := Set.range (basis N))
    · intro v
      change v ∈ (Submodule.span ℂ (Set.range (basis N))).topologicalClosure
      rw [(basis N).dense_span]
      exact Submodule.mem_top
    · rintro _ ⟨i, rfl⟩
      change L (read g hg parity (basis N i)) = 0
      rw [read_basis]
      exact hL i
  exact DFunLike.congr_fun hz u

private theorem restrict_compl_eq_zero_iff {Z : Set Label} (hZ : MeasurableSet Z)
    (d : Lp H.E 2 μ) :
    LpToLpRestrictCLM Label H.E ℂ μ 2 Zᶜ d = 0 ↔ ∀ᵐ e ∂μ, d e ≠ 0 → e ∈ Z := by
  have hr := LpToLpRestrictCLM_coeFn ℂ Zᶜ d
  constructor
  · intro hz
    rw [hz] at hr
    have hzero : ∀ᵐ e ∂μ.restrict Zᶜ, d e = 0 :=
      hr.symm.trans (Lp.coeFn_zero H.E 2 (μ.restrict Zᶜ))
    filter_upwards [(ae_restrict_iff' hZ.compl).mp hzero] with e he hne
    exact Classical.byContradiction fun hnot => hne (he hnot)
  · intro hs
    have hzero : ∀ᵐ e ∂μ.restrict Zᶜ, d e = 0 := by
      apply (ae_restrict_iff' hZ.compl).mpr
      filter_upwards [hs] with e he hnot
      exact Classical.byContradiction fun hne => hnot (he hne)
    exact Lp.ext (hr.trans (EventuallyEq.trans hzero (Lp.coeFn_zero H.E 2 (μ.restrict Zᶜ)).symm))

/-- The support of every supplied axis extends to the completed read. -/
theorem read_support {Z : Set Label} (hZ : MeasurableSet Z)
    (hSupport : ∀ i, ∀ᵐ e ∂μ, g i e ≠ 0 → e ∈ Z)
    (parity : Bool) (u : (complement N).E) :
    ∀ᵐ e ∂μ, read g hg parity u e ≠ 0 → e ∈ Z := by
  apply (restrict_compl_eq_zero_iff hZ _).mp
  exact map_read_eq_zero g hg parity (LpToLpRestrictCLM Label H.E ℂ μ 2 Zᶜ)
    (fun i => (restrict_compl_eq_zero_iff hZ _).mpr (hSupport (parity, i))) u

/-- The two completed reads are orthogonal. -/
theorem read_orthogonal (u v : (complement N).E) :
    ⟪read g hg false u, read g hg true v⟫_ℂ = 0 := by
  have h (i : Allowed N) : ⟪g (false, i), read g hg true v⟫_ℂ = 0 :=
    map_read_eq_zero g hg true (innerSL ℂ (g (false, i)))
      (fun j => hg.2 (show (false, i) ≠ (true, j) by simp)) v
  exact inner_eq_zero_symm.mpr
    (map_read_eq_zero g hg false (innerSL ℂ (read g hg true v))
      (fun i => inner_eq_zero_symm.mp (h i)) u)

private theorem read_family :
    OrthogonalFamily ℂ (fun _ : Bool => (complement N).E) (read g hg) := by
  intro p q hp u v
  cases p <;> cases q
  · exact (hp rfl).elim
  · exact read_orthogonal g hg u v
  · exact inner_eq_zero_symm.mp (read_orthogonal g hg v u)
  · exact (hp rfl).elim

/-- The prescribed density on the event gives an exact sum of the two reads. -/
theorem full {Z : Set Label}
    (hDense : ∀ d : Lp H.E 2 μ, (∀ᵐ e ∂μ, d e ≠ 0 → e ∈ Z) →
      d ∈ closure (Submodule.span ℂ (Set.range g) : Set (Lp H.E 2 μ)))
    (d : Lp H.E 2 μ) (hd : ∀ᵐ e ∂μ, d e ≠ 0 → e ∈ Z) :
    ∃ u v, read g hg false u + read g hg true v = d := by
  let h := read_family g hg
  have hmem : d ∈ h.linearIsometry.toLinearMap.range := by
    rw [OrthogonalFamily.range_linearIsometry]
    refine Submodule.topologicalClosure_mono ?_ (hDense d hd)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, i⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem p ⟨basis N i, read_basis g hg p i⟩
  obtain ⟨v, hv⟩ := hmem
  change h.linearIsometry v = d at hv
  refine ⟨v false, v true, ?_⟩
  rwa [OrthogonalFamily.linearIsometry_apply, tsum_bool] at hv

end QG.Scalar.Binding.OccupiedBasis
