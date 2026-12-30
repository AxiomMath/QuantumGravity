import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Radial.OccupationRadialReturnNorm
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Lebesgue wave-vector disintegration at fixed physical spatial momentum.
The factor from the last wave vector is independent of occupation. -/

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)

private theorem atSpatial_eq_snoc (c : Constants) (P : Space3) {n : ℕ} (q : Shell n) :
    atSpatial c P q = Fin.snoc q (c.hbar⁻¹ • P - ∑ i, q i) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [atSpatial]
  · simp [atSpatial]

theorem measurable_atSpatial (c : Constants) (n : ℕ) :
    Measurable (fun z : Space3 × Shell n => atSpatial c z.1 z.2) := by
  simp_rw [atSpatial_eq_snoc]
  let g (z : Space3 × Shell n) := (z.2, c.hbar⁻¹ • z.1 - ∑ i, z.2 i)
  have hs : Measurable (fun z : Space3 × Shell n => ∑ i, z.2 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  have hh : Measurable (fun z : Space3 × Shell n => c.hbar⁻¹ • z.1) :=
    (measurable_const_smul c.hbar⁻¹).comp measurable_fst
  have hg : Measurable g := measurable_snd.prodMk (hh.sub hs)
  exact (measurable_shell_snoc n).comp hg

theorem total_atSpatial (c : Constants) (P : Space3) {n : ℕ} (q : Shell n) :
    (total (c.hbar • atSpatial c P q)).2 = P := by
  rw [atSpatial_eq_snoc]
  simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply]
  simp only [← Finset.smul_sum, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel, smul_inv_smul₀ c.quantum.ne']

/-- The final wave vector contributes `hbar⁻³`, since the disintegration
variable is physical momentum. -/
theorem lintegral_atSpatial (c : Constants) (n : ℕ) {F : Shell (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k) = ENNReal.ofReal ((c.hbar ^ 3)⁻¹) *
      ∫⁻ P : Space3, ∫⁻ q : Shell n, F (atSpatial c P q) := by
  let f (z : Shell n × Space3) := F (Fin.snoc z.1 z.2)
  have hf : Measurable f := hF.comp (measurable_shell_snoc n)
  rw [← (shell_snoc_volume_preserving n).lintegral_comp hF, lintegral_prod _ hf.aemeasurable]
  have hm := hF.comp (measurable_atSpatial c n)
  rw [lintegral_lintegral_swap (f := fun P q => F (atSpatial c P q)) hm.aemeasurable]
  have hR : Measurable (fun q : Shell n => ∫⁻ P : Space3, F (atSpatial c P q)) :=
    (hm.comp measurable_swap).lintegral_prod_right'
  rw [← lintegral_const_mul'' _ hR.aemeasurable]
  refine lintegral_congr fun q => ?_
  let G := fun r : Space3 => F (Fin.snoc q r)
  have hG : Measurable G := hf.comp (measurable_const.prodMk measurable_id)
  let H := fun r : Space3 => G (r - ∑ i, q i)
  have hH : Measurable H := hG.comp (measurable_id.sub measurable_const)
  simp_rw [atSpatial_eq_snoc]
  change (∫⁻ r, G r) = ENNReal.ofReal ((c.hbar ^ 3)⁻¹) * ∫⁻ P, H (c.hbar⁻¹ • P)
  rw [← lintegral_map hH (measurable_const_smul _), Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne'),
    lintegral_smul_measure, smul_eq_mul, show Module.finrank ℝ Space3 = 3 from by simp [Space3],
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg c.quantum.le _), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg c.quantum.le _)),
    inv_mul_cancel₀ (pow_ne_zero _ c.quantum.ne'), ENNReal.ofReal_one, one_mul]
  exact (lintegral_add_right_eq_self (μ := (volume : Measure Space3)) (f := G) (-(∑ i,q i))).symm

end QG.Scalar.Scattering
