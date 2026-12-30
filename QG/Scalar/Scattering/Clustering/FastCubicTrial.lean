import QG.Scalar.Scattering.Clustering.FastCubicCartesian

/-! Permuted Cartesian packet labels on a common annulus. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- Read a Cartesian packet in the given leg and spin order. -/
def fastCubicTrial (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Sector n) : Sector n :=
  fun k i => cartesian c u (k ∘ σ) (i ∘ σ)

/-- One component bound works for all permutations of the Cartesian labels.
The rescaled nonzero components are supported on the stated annulus in
every leg, and every subsequence has a pointwise convergent refinement. -/
theorem fastCubic_trial {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF : SmoothPackets c F P) {δ R : ℝ} (hδ : 0 < δ)
    (hp : ∀ p ∈ P, ∀ j, ‖p j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R))
    (u : ℕ → Sector n) (hu : ∀ l, u l ∈ F) :
    ∃ B > (0 : ℝ), ∀ σ : Equiv.Perm (Fin n),
      let g := fun l => fastCubicTrial c σ (u l)
      (∀ l i, Measurable (fun k => g l k i)) ∧
      (∀ l k i, ‖g l k i‖ ≤ B) ∧
      (∀ l k i, g l k i ≠ 0 → ∀ b, ‖k b‖ ∈ Set.Icc δ R) ∧
      (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g' : Sector n,
        ∀ p i, Tendsto (fun l => g (s (r l)) p i) atTop (𝓝 (g' p i))) := by
  obtain ⟨B, hB, hBound, hCompact⟩ := fastCubic_cartesian hP hF (mul_pos c.quantum hδ)
    (fun p hp' b => (hp p hp' b).1)
  refine ⟨B, hB, fun σ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro l i
    have hArg : Measurable (fun k : Shell n => c.hbar • (k ∘ σ)) :=
      (measurable_const_smul c.hbar).comp (Boson.shell_perm_preserving σ).measurable
    have hJac : Measurable (fun p : Shell n => (jac c p : ℂ)) := by unfold jac; fun_prop
    exact (((hF.1 (u l) (hu l)).2.2 (i ∘ σ) 0).continuous.measurable.comp hArg).div
      (hJac.comp hArg)
  · intro l k i
    exact (hBound (u l) (hu l) (k ∘ σ) (i ∘ σ)).1
  · intro l k i hne b
    have hP' := (hBound (u l) (hu l) (k ∘ σ) (i ∘ σ)).2 hne
    have h := hp _ hP' (σ.symm b)
    simp only [Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, norm_smul,
      Real.norm_of_nonneg c.quantum.le] at h
    exact ⟨(mul_le_mul_iff_right₀ c.quantum).mp h.1, (mul_le_mul_iff_right₀ c.quantum).mp h.2⟩
  · intro s _
    obtain ⟨r, hr, g', hg'⟩ := hCompact (fun l => u (s l)) (fun l => hu (s l))
    exact ⟨r, hr, fun p i => g' (p ∘ σ) (i ∘ σ), fun p i => hg' (p ∘ σ) (i ∘ σ)⟩

/-- Compactness and the individual leg floors of a hard pair give one
annulus for both Cartesian packet supports. -/
theorem fastCubic_annulus (c : Constants) {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) :
    ∃ δ > (0 : ℝ), ∃ R > (0 : ℝ),
      (∀ p ∈ P, ∀ j, ‖p j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R)) ∧
      (∀ q ∈ Q, ∀ j, ‖q j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R)) := by
  obtain ⟨hP, hQ, d, hd, hLeft, hRight, _⟩ := h
  obtain ⟨U, hU⟩ := hP.isBounded.exists_norm_le
  obtain ⟨V, hV⟩ := hQ.isBounded.exists_norm_le
  let B := max 1 (max U V)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hUB : U ≤ B := (le_max_left U V).trans (le_max_right _ _)
  have hVB : V ≤ B := (le_max_right U V).trans (le_max_right _ _)
  have hScale (a : ℝ) : c.hbar * (a / c.hbar) = a := by field_simp [c.quantum.ne']
  refine ⟨d / c.hbar, div_pos hd c.quantum, B / c.hbar, div_pos hB c.quantum, ?_, ?_⟩
  · intro p hp j
    simp only [hScale, Set.mem_Icc]
    exact ⟨(hLeft p hp).1 j, (norm_le_pi_norm p j).trans ((hU p hp).trans hUB)⟩
  · intro q hq j
    simp only [hScale, Set.mem_Icc]
    exact ⟨(hRight q hq).1 j, (norm_le_pi_norm q j).trans ((hV q hq).trans hVB)⟩

end QG.Scalar.Scattering
