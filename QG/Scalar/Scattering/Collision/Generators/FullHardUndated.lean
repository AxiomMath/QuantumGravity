import QG.Scalar.Scattering.Collision.Generators.FullHardStationary
import QG.Scalar.Scattering.Collision.Generators.FullHardQuartic

/-! A single logarithm exponent for each external degree of the undated theorem. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

include hreserve in
theorem hardError_undated_full
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {f : Factors h.fullSignedRealization} {w : Field h.fullSignedRealization}
    {z : Residues h.fullSignedPackets f w} (m : Ends z) (d : ℕ) (hd : 4 ≤ d) :
    ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
      ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
      ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
        Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v))
          (h.fullSignedPackets.measure r s) ∧
        hardError m none none u v a none ≤ B * a^d * (1+|Real.log a|)^b *
          normSector (cartesian c u) * normSector (cartesian c v) := by
  by_cases h4 : d = 4
  · subst d
    refine ⟨12, ?_⟩
    intro r s hr hs hrs U V hUV
    obtain rfl : r = 2 := by omega
    obtain rfl : s = 2 := by omega
    exact h.hardError_quartic hreserve hcharge m hUV
  have h5 : 5 ≤ d := by omega
  let J := {j : Fin (d+1) // 2 ≤ j.val ∧ 2 ≤ d-j.val}
  have hJ (j : J) : j.val.val+(d-j.val.val) = d := by
    have hj := j.val.isLt
    omega
  choose b hJprice using fun j : J =>
    h.hardError_higher hreserve (r := j.val.val) (s := d-j.val.val)
      j.property.1 j.property.2 (by rw [hJ j]; exact h5) m
  refine ⟨((∑ j : J, b j : ℕ) : ℝ), ?_⟩
  intro r s hr hs hrs U V hUV
  have hjs : s = d-r := by omega
  subst s
  let j : J := ⟨⟨r, by omega⟩, hr, by change 2 ≤ d-r; exact hs⟩
  have hj := @hJprice j
  dsimp only [j] at hj
  obtain ⟨B, hB, hprice⟩ := hj hUV
  have hb : (b j : ℝ) ≤ ((∑ j : J, b j : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨B, ?_⟩
  filter_upwards [hprice, self_mem_nhdsWithin] with a ha ha₀ u v hu hv
  obtain ⟨hi, hp⟩ := ha u v hu hv
  refine ⟨hi, (hp none none).trans ?_⟩
  have ha' : 0 < a := ha₀
  rw [hrs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (abs_nonneg _)) hb) (by positivity))
    (by unfold normSector; positivity)) (by unfold normSector; positivity)


end FullCollisionCoreBounds
end QG.Scalar.Scattering
