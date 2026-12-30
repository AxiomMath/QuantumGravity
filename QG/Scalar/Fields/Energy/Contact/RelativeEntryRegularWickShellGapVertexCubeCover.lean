import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCube

/-! The closed faces of a fixed finite subdivision fit inside frame chart cores. -/

noncomputable section

open Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option maxHeartbeats 1000000

private theorem wickVertexTemplateCorner_ring {N : ℕ} (hN : 0 < N) {i : Axis → ℤ}
    (hi : i ∈ wickVertexRingCubeKeys N) :
    let o : Axis → ℝ := fun a => (1 / (N : ℝ)) * i a
    1 ≤ ‖o‖ ∧ ‖o‖ ≤ 2 := by
  intro o
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hb, a, ha⟩ := mem_wickVertexRingCubeKeys.mp hi
  constructor
  · have h : 1 ≤ |o a| := by
      rcases ha with ha | ha
      · have hR : (i a : ℝ) < -(N : ℝ) := by exact_mod_cast ha
        have hp : o a < -1 := by
          change 1 / (N : ℝ) * i a < -1
          rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hN']
          linarith
        exact (by linarith : 1 ≤ -(o a)).trans (neg_le_abs _)
      · have hR : (N : ℝ) ≤ (i a : ℝ) := by exact_mod_cast ha
        have hp : 1 ≤ o a := by
          change 1 ≤ 1 / (N : ℝ) * i a
          rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hN']
          simpa using hR
        exact hp.trans (le_abs_self _)
    exact h.trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm o a)
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))).2
    intro a
    obtain ⟨hl, hu⟩ := hb a
    have hlR : -(2 * (N : ℝ)) ≤ (i a : ℝ) := by exact_mod_cast hl
    have huR : (i a : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hu.le
    change |1 / (N : ℝ) * i a| ≤ 2
    rw [abs_le, one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hN', div_le_iff₀ hN']
    exact ⟨by linarith, huR⟩

private theorem wickVertexClosedCube_near_corner {t : ℝ} (ht : 0 ≤ t)
    {i : Axis → ℤ} {k : Space3} (hk : k ∈ wickVertexClosedCube t i) :
    dist k.ofLp (fun a : Axis => t * (i a : ℝ)) ≤ t := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg ht).2
  intro a
  obtain ⟨hl, hu⟩ := hk a
  change |k a - t * i a| ≤ t
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- One finite integer subdivision works at every dyadic radial scale.
Each full closed template cell lies in a bump plateau from the finite
Cartesian-pole cover, even though row ownership is half-open. -/
theorem wickVertexCube_transverseSubdivision :
    ∃ (N : ℕ) (T : Finset WickVertexFramePatch), 0 < N ∧
      (∀ P ∈ T, ∃ a : Axis, P.pole = EuclideanSpace.single a 1) ∧
      ∀ i ∈ wickVertexRingCubeKeys N, ∃ P ∈ T,
        wickVertexClosedCube (1 / (N : ℝ)) i ⊆ ball P.center P.bump.rIn := by
  classical
  obtain ⟨T, hPole, hCover⟩ := wickVertexFramePatch_cubicalRing
  let K : Set (Axis → ℝ) := {x | 1 ≤ ‖x‖} ∩ closedBall 0 2
  have hK : IsCompact K := (isCompact_closedBall 0 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  let U (P : T) : Set (Axis → ℝ) :=
    (WithLp.toLp 2 : (Axis → ℝ) → Space3) ⁻¹' ball P.val.center P.val.bump.rIn
  have hU (P : T) : IsOpen (U P) :=
    isOpen_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ))
  have hKU : K ⊆ ⋃ P : T, U P := by
    intro x hx
    obtain ⟨P, hPT, hp⟩ := hCover (WithLp.toLp 2 x) hx.1
      (by simpa only [mem_closedBall, dist_zero_right] using hx.2)
    exact mem_iUnion.mpr ⟨⟨P, hPT⟩, hp⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hK hU hKU
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN' : 0 < (N : ℝ) := (div_pos zero_lt_one hδ).trans hN
  have hside : 1 / (N : ℝ) < δ := (div_lt_iff₀ hN').2
    (by simpa only [mul_comm] using (div_lt_iff₀ hδ).1 hN)
  refine ⟨N, T, by exact_mod_cast hN', hPole, ?_⟩
  intro i hi
  let o : Axis → ℝ := fun a => (1 / (N : ℝ)) * i a
  obtain ⟨ho₁, ho₂⟩ := wickVertexTemplateCorner_ring (by exact_mod_cast hN') hi
  obtain ⟨P, hP⟩ := hLeb o ⟨ho₁, by simpa only [mem_closedBall, dist_zero_right] using ho₂⟩
  refine ⟨P.val, P.property, fun k hk => ?_⟩
  exact hP ((wickVertexClosedCube_near_corner (by positivity) hk).trans_lt hside)

/-- Rescaling by the positive leg radius sends a closed template cell to
the closed physical cell, with the same integer corner. -/
theorem wickVertexClosedCube_smul_iff {s t : ℝ} (hs : 0 < s) (i : Axis → ℤ) (k : Space3) :
    s • k ∈ wickVertexClosedCube (s * t) i ↔ k ∈ wickVertexClosedCube t i := by
  change (∀ a, (s • k) a ∈ Icc ((s * t) * i a) ((s * t) * (i a + 1))) ↔ _
  simp only [mem_Icc, PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_le_mul_iff_right₀ hs]
  rfl

end QG.Scalar.Fields
