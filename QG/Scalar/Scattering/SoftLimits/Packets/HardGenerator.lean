import QG.Scalar.Scattering.SoftLimits.Packets.HardBlocks
import QG.Scalar.Scattering.SoftLimits.Packets.HardLift
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder

/-! Exact first variation on hard supports, for every degree above four.
The estimate for the full stationary transition uses only first graph norms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {r s : ℕ}

theorem prescribed_bracket_hard (p : Packets x) (A : CollisionData)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v → ∀ full,
      (∫ z, contraction (prescribedBlock A c full r s)
        (symmetrize (rescalePacket a u)) (symmetrize (rescalePacket a v)) z ∂p.measure r s) =
      if full then (a ^ (r+s-2) : ℝ) • bracketTree p u v else 0 := by
  have hμ := p.coarea r s hr hs
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  filter_upwards [prescribedBlock_hard A c hd h, self_mem_nhdsWithin]
    with a hblock ha u v hu hv full
  have ha' : 0 < a := ha
  let U := symmetrize (rescalePacket a u)
  let V := symmetrize (rescalePacket a v)
  let b : ℂ := if full then (Real.sqrt (s.factorial * r.factorial : ℝ) : ℂ)⁻¹ else 0
  have he : contraction (prescribedBlock A c full r s) U V =ᵐ[p.measure r s]
      fun z => b * contraction (treeEntry c) U V z := by
    filter_upwards [hμ.1, hL.ae (symmetrize_support (supported_rescale hu ha')),
      hR.ae (symmetrize_support (supported_rescale hv ha'))] with z hz h₁ h₂
    by_cases hU : U z.1 = 0
    · simp [contraction, hU]
    by_cases hV : V z.2 = 0
    · simp [contraction, hV]
    have hk := hblock z.1 z.2 (h₁ hU) (h₂ hV) hz.2.2 full
    simp only [contraction, Finset.mul_sum, hk]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases full <;> simp [b, div_eq_mul_inv]
    ring
  rw [integral_congr_ae he, integral_const_mul]
  cases full
  · exact zero_mul _
  · rw [ite_eq_left rfl, ← bracketTree_dilate p hr hs u v a ha', bracketTree, div_eq_inv_mul]
    rfl

/-- For every supported pair and every large enough sector cutoff, the
reference matrix element vanishes and the full one has the exact tree power. -/
theorem liftElement_trial_hard (p : Packets x) (A : CollisionData)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v → ∀ full N, r ≤ N → s ≤ N →
      liftElement p (prescribedBlock A c full) N (p.trial a u) (p.trial a v) =
        if full then (a ^ (r+s-2) : ℝ) • bracketTree p u v else 0 := by
  filter_upwards [prescribed_bracket_hard p A hr hs hd h, self_mem_nhdsWithin]
    with a he ha u v hu hv full N hrN hsN
  have ha' : 0 < a := ha
  exact (liftElement_hard p _ hr hs hrN hsN (hard_dilate h ha')
    (supported_rescale hu ha') (supported_rescale hv ha')).trans (he u v hu hv full)

theorem generator_trial_hard {full : Bool} (g : GeneratorLaw p A full)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      ∃ y, Graph x.K.operator (p.trial a u) y ∧
        ⟪p.trial a v, y⟫_ℂ = if full then (a ^ (r+s-2) : ℝ) • bracketTree p u v else 0 := by
  filter_upwards [prescribed_bracket_hard p A hr hs hd h, self_mem_nhdsWithin]
    with a he ha u v hu hv
  have ha' : 0 < a := ha
  obtain ⟨y, hy, hval⟩ := generator_hard g hr hs (hard_dilate h ha')
    (supported_rescale hu ha') (supported_rescale hv ha')
  exact ⟨y, hy, hval.trans (he u v hu hv full)⟩

theorem hardError_stationary_le {w : Field x} {f : Factors x} {z : Residues p f w}
    (m : Ends z) (g : GeneratorLaw p A true) (hr : 2 ≤ r) (hs : 2 ≤ s) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      ∃ y z, Graph x.K.operator (p.trial a u) y ∧ Graph x.K.operator (p.trial a v) z ∧
        ∀ i j, hardError m i j u v a none ≤ ‖y‖ * ‖z‖ := by
  filter_upwards [generator_trial_hard g hr hs hd h,
    generator_trial_hard g hs hr (by omega) (hard_swap h)] with a h₁ h₂ u v hu hv
  obtain ⟨y, hy, he⟩ := h₁ u v hu hv
  obtain ⟨z, hz, _⟩ := h₂ v u hv hu
  refine ⟨y, z, hy, hz, fun i j => ?_⟩
  have hrem := collision_remainder_le hy hz
  rw [he, ite_eq_left rfl, Complex.real_smul] at hrem
  exact hrem

end QG.Scalar.Scattering
