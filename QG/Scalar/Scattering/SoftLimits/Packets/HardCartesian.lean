import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Compact physical labels avoiding zero momenta give admissible Cartesian
sectors. No regularity beyond the ordered L² condition is needed. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

theorem ordered_cartesian_supported {n : ℕ} (c : Constants)
    {P : Set (Shell n)} (hP : IsCompact P) (hleg : ∀ p ∈ P, ∀ i, p i ≠ 0)
    {u : Sector n} (hu : supported P u) : Ordered (cartesian c u) := by
  have hcont : Continuous (fun k : Shell n => (jac c k : ℂ)) := by
    unfold jac
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun j _ =>
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_apply j).norm).div_const _))
  have hinv : ContinuousOn (fun k : Shell n => ‖(jac c k : ℂ)⁻¹‖) P := by
    refine (hcont.continuousOn.inv₀ ?_).norm
    intro k hk
    have hpos : 0 < jac c k := Finset.prod_pos fun j _ => Real.sqrt_pos.mpr
      (div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hleg k hk j))) (pow_pos c.quantum _))
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  obtain ⟨B, hB⟩ := hP.bddAbove_image hinv
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
  refine ⟨fun i => ?_, ?_⟩
  · have hcomp : MemLp (fun k : Shell n => u (c.hbar • k) i) 2 volume := by
      apply MemLp.comp_of_map (g := fun k : Shell n => u k i) _
        (measurable_const_smul c.hbar).aemeasurable
      rw [Measure.map_addHaar_smul volume c.quantum.ne']
      exact (hu.1.1 i).smul_measure ENNReal.ofReal_ne_top
    refine hcomp.of_le_mul (c := B) ?_ ?_
    · exact (hcomp.aemeasurable.div (hcont.measurable.comp
        (measurable_const_smul c.hbar)).aemeasurable).aestronglyMeasurable
    · filter_upwards [hscale.ae hu.2] with k hk
      by_cases hp : c.hbar • k ∈ P
      · rw [cartesian, div_eq_inv_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hB (Set.mem_image_of_mem _ hp)) (norm_nonneg _)
      simp [cartesian, hk hp]
  · filter_upwards [hscale.ae hu.1.2] with k hk i j
    have hs := screen_of_smul c.quantum.ne' (hk i j)
    have heq : (fun b => cartesian c u k (Function.update i j b)) =
        (jac c (c.hbar • k) : ℂ)⁻¹ • (fun b => u (c.hbar • k) (Function.update i j b)) := by
      funext b
      simp only [cartesian, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact Boson.screen_smul _ hs

theorem hard_cartesian {r s : ℕ} (c : Constants) {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) {u : Sector r} {v : Sector s} (hu : supported P u) (hv : supported Q v) :
    Ordered (cartesian c u) ∧ Ordered (cartesian c v) := by
  obtain ⟨hP, hQ, δ, hδ, hp, hq, _⟩ := h
  exact ⟨ordered_cartesian_supported c hP
    (fun p h i => norm_pos_iff.mp (hδ.trans_le ((hp p h).1 i))) hu,
    ordered_cartesian_supported c hQ
    (fun q h j => norm_pos_iff.mp (hδ.trans_le ((hq q h).1 j))) hv⟩

end QG.Scalar.Scattering
