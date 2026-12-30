import QG.Scalar.Scattering.Clustering.FastCubicTrial
import QG.Scalar.Scattering.Collision.Generators.FullDatedHard
import QG.Scalar.Scattering.Products.OrderedProductMotion

/-! Ordered Cartesian trial labels on an annulus at every positive scale. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

/-- The shell support of the Cartesian trial scales linearly, and its sector
norm is uniformly bounded over the smooth family at every positive scale. -/
theorem datedFlight_trial {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF : SmoothPackets c F P) {δ R : ℝ} (hδ : 0 < δ)
    (hp : ∀ p ∈ P, ∀ j, ‖p j‖ ∈ Set.Icc (c.hbar * δ) (c.hbar * R)) :
    ∃ B ≥ (0 : ℝ), ∀ a > (0 : ℝ), ∀ u ∈ F,
      let U := cartesian c (rescalePacket a u)
      Ordered U ∧ normSector U ≤ B ∧
        ∀ k, U k ≠ 0 → ∀ j, ‖k j‖ ∈ Set.Icc (a * δ) (a * R) := by
  obtain ⟨B, hB, hNorm⟩ := smoothPackets_cartesian_norm_le hP (mul_pos c.quantum hδ)
    (fun p hmem j => (hp p hmem j).1) hF
  refine ⟨B, hB, fun a ha u hu => ⟨ordered_rescale c a ha u (hF.1 u hu).2.1,
    (ordered_rescale_norm c u ha).trans_le (hNorm u hu), ?_⟩⟩
  intro k hk j
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  rw [cartesian_rescale c a ha u] at hi
  have hmem : c.hbar • (a⁻¹ • k) ∈ P := by
    apply fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu (i := i)
    intro hz
    exact hi (by simp only [dilatedSector, cartesian, hz, zero_div, mul_zero, Pi.zero_apply])
  have hLeg := hp _ hmem j
  simp only [Set.mem_Icc, Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le,
    Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_eq_div] at hLeg ⊢
  rw [mul_comm a δ, mul_comm a R]
  exact ⟨(le_div_iff₀ ha).mp ((mul_le_mul_iff_right₀ c.quantum).mp hLeg.1),
    (div_le_iff₀ ha).mp ((mul_le_mul_iff_right₀ c.quantum).mp hLeg.2)⟩

end QG.Scalar.Scattering
