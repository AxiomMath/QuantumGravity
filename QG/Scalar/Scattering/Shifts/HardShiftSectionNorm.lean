import QG.Scalar.Scattering.Shifts.HardShiftSectionAction
import QG.Scalar.Scattering.Shifts.HardShiftCartesianBound
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading

/-! The spin-summed Cartesian price and strong limits of the ordered
shift, with the same phase and normalization as the canonical raising map. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem sectorDiag_ofReal {n : ℕ} {f : Sector n} (hf : ∀ i, MemLp (fun k => f k i) 2 volume) :
    ENNReal.ofReal ((sectorInner f f).re) =
      ∑ i : Spins n, ∫⁻ k, ENNReal.ofReal (‖f k i‖^2) := by
  have h (i : Spins n) := (hf i).integrable_norm_pow (p := 2) (by decide)
  rw [sectorInner_diag_re, integral_finsetSum _ (fun i _ => h i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg ‖f _ i‖)]
  exact Finset.sum_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (h i) (ae_of_all _ fun _ => sq_nonneg _)

private theorem sectorDiag_ofReal' {n : ℕ} {f : Sector n} (hf : ∀ i, MemLp (fun k => f k i) 2 volume) :
    ENNReal.ofReal ((sectorInner f f).re) =
      ∫⁻ k, ∑ i : Spins n, ENNReal.ofReal (‖f k i‖^2) := by
  have h (i : Spins n) : AEMeasurable (fun k => ENNReal.ofReal (‖f k i‖^2))
      (volume : Measure (Shell n)) :=
    ((hf i).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  rw [sectorDiag_ofReal hf, lintegral_finsetSum' Finset.univ (fun i _ => h i)]

def hardShiftCartesianPrice (c : Constants) (D : ℝ) : ℝ :=
  (Fintype.card (Spins 3) : ℝ) * (hardShiftSectionPrice c D).toReal

theorem hardShiftCartesianPrice_nonneg (c : Constants) (D : ℝ) :
    0 ≤ hardShiftCartesianPrice c D := by unfold hardShiftCartesianPrice; positivity

theorem hardShiftFreeMarked_cartesian_diag_le (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (hvalid : ∀ j, MemLp (fun k => cartesian c u k j) 2 volume) (t : ℝ) :
    let f := cartesian c (hardShiftFreeMarked c B D t u)
    let w := cartesian c u
    (sectorInner f f).re ≤ hardShiftCartesianPrice c D * (sectorInner w w).re := by
  dsimp only
  have hf := (hardShiftFreeMarked_cartesian_ordered c hB hsmall hD hDc hu hs hfin t).1
  have h (i : Spins 3) := hardShiftFreeMarked_cartesian_component_sq_le c hB hsmall hD hDc hu hs i t
  simp_rw [← sectorDiag_ofReal' hvalid] at h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hardShiftCartesianPrice_nonneg c D)
    (sectorInner_diag_nonneg _))).mp
  rw [sectorDiag_ofReal hf, ENNReal.ofReal_mul (hardShiftCartesianPrice_nonneg c D),
    hardShiftCartesianPrice, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (hardShiftSectionPrice_lt_top c D).ne]
  calc
    _ ≤ ∑ _i : Spins 3, hardShiftSectionPrice c D * ENNReal.ofReal ((sectorInner (cartesian c u)
        (cartesian c u)).re) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem hardShiftFreeMarked_cartesian_diag_tendsto (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤) :
    Tendsto (fun t =>
      let f := cartesian c (hardShiftFreeMarked c B D t u)
      (sectorInner f f).re) (cocompact ℝ) (𝓝 0) := by
  have ht := tendsto_finsetSum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    hardShiftFreeMarked_cartesian_sq_tendsto c hB hsmall hD hDc hu hs hfin i)
  have h : Tendsto (fun t => ENNReal.ofReal ((sectorInner (cartesian c (hardShiftFreeMarked c B D t u))
        (cartesian c (hardShiftFreeMarked c B D t u))).re)) (cocompact ℝ) (𝓝 0) := by
    simp_rw [sectorDiag_ofReal
      (hardShiftFreeMarked_cartesian_ordered c hB hsmall hD hDc hu hs hfin _).1]
    simpa only [Finset.sum_const_zero] using ht
  have h' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (sectorInner_diag_nonneg _)] using h'

end QG.Scalar.Scattering
