import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard

/-! Positive dilations of hard shell sets and supported packets. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

/-- The hard margin scales linearly for external legs and quadratically for virtualities. -/
theorem hard_dilate {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) {a : ℝ} (ha : 0 < a) :
    Hard ((fun k => a • k) '' P) ((fun l => a • l) '' Q) := by
  obtain ⟨hP, hQ, δ, hδ, hlegsP, hlegsQ, hblocks⟩ := h
  let ε := min (a * δ) (a ^ 2 * δ)
  have hε : 0 < ε := lt_min (mul_pos ha hδ) (mul_pos (sq_pos_of_pos ha) hδ)
  have hlegs {n : ℕ} (k : Shell n)
      (hk : (∀ i, δ ≤ ‖k i‖) ∧ δ ≤ invariantMass (total k)) :
      (∀ i, ε ≤ ‖(a • k) i‖) ∧ ε ≤ invariantMass (total (a • k)) := by
    constructor
    · intro i
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.le]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hk.1 i) ha.le)
    · rw [total_smul a ha.le, invariantMass_smul a ha.le]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hk.2 ha.le)
  refine ⟨hP.image (continuous_const_smul a), hQ.image (continuous_const_smul a), ε, hε,
    ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hlegs p (hlegsP p hp)
  · rintro _ ⟨q, hq, rfl⟩
    exact hlegs q (hlegsQ q hq)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hcons B hB
    rw [signedLegs_smul a ha.le, squareMass_smul, abs_mul, abs_of_nonneg (sq_nonneg a)]
    simp only [signedLegs_smul a ha.le, Pi.smul_apply, ← Finset.smul_sum] at hcons
    have hcons' : (∑ i, signedLegs p q i) = 0 :=
      (smul_eq_zero.mp hcons).resolve_left ha.ne'
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (hblocks p hp q hq hcons' B hB) (sq_nonneg a))

/-- A rescaled packet is ordered and vanishes almost everywhere outside the dilated support. -/
theorem supported_rescale {r : ℕ} {P : Set (Shell r)} {u : Sector r}
    (hu : supported P u) {a : ℝ} (ha : 0 < a) :
    supported ((fun k => a • k) '' P) (rescalePacket a u) := by
  have haInv := inv_ne_zero ha.ne'
  have hdilate := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell r)) haInv
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have hcomp : MemLp (fun k : Shell r => u (a⁻¹ • k) i) 2 volume := by
      apply MemLp.comp_of_map (g := fun k : Shell r => u k i) _
        (measurable_const_smul a⁻¹).aemeasurable
      rw [Measure.map_addHaar_smul volume haInv]
      exact (hu.1.1 i).smul_measure ENNReal.ofReal_ne_top
    exact hcomp.const_mul _
  · filter_upwards [hdilate.ae hu.1.2] with k hk i j
    exact Boson.screen_smul _ (screen_of_smul haInv (hk i j))
  · filter_upwards [hdilate.ae hu.2] with k hk hout
    have hk' : a⁻¹ • k ∉ P := by
      intro hmem
      refine hout ⟨a⁻¹ • k, hmem, ?_⟩
      change a • (a⁻¹ • k) = k
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    funext j
    simp only [rescalePacket, hk hk', Pi.zero_apply, mul_zero]

end QG.Scalar.Scattering
