import QG.Boson.Removal.Modes
import QG.Boson.Cone
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Regular

/-! Separated hard spectators on the original Cartesian momentum lists. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {a l : ℕ}

/-- The active slots share the opposite of the total spectator transfer.
All coordinates are original Fock wave numbers. -/
def hardSpectatorDisplacement (a : ℕ) (q : Shell l) : Shell ((a+1)+l) :=
  Fin.append (fun _ => -((a+1 : ℕ) : ℝ)⁻¹ • ∑ j, q j) q

/-- Cartesian transfer with the original spin list retained. -/
def hardSpectatorShift (a : ℕ) (q : Shell l) (p : Modes ((a+1)+l)) :
    Modes ((a+1)+l) :=
  (p.1 + hardSpectatorDisplacement a q, p.2)

private theorem hardSpectatorDisplacement_sum (a : ℕ) (q : Shell l) :
    (∑ i, hardSpectatorDisplacement a q i) = 0 := by
  have ha : ((a : ℝ)+1) ≠ 0 := by positivity
  simp [hardSpectatorDisplacement, Fin.sum_univ_add, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ ha]

private theorem hardSpectatorDisplacement_normSum (a : ℕ) (q : Shell l) :
    (∑ i, ‖hardSpectatorDisplacement a q i‖) ≤ 2 * ∑ j, ‖q j‖ := by
  have ha : 0 < (((a+1 : ℕ) : ℝ)) := by positivity
  simp only [hardSpectatorDisplacement, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_smul,
    norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← mul_assoc, mul_inv_cancel₀ ha.ne',
    one_mul, two_mul]
  exact add_le_add_left (norm_sum_le Finset.univ q) _

theorem hardSpectatorShift_preserving (a : ℕ) (q : Shell l) :
    MeasurePreserving (hardSpectatorShift a q) (dm ((a+1)+l)) (dm ((a+1)+l)) :=
  (measurePreserving_add_right (volume : Measure (Shell ((a+1)+l)))
    (hardSpectatorDisplacement a q)).prod
    (MeasurePreserving.id _)

/-- All active relative wave numbers are invariant. -/
theorem hardSpectatorShift_relative (q : Shell l) (p : Modes ((a+1)+l)) (i j : Fin (a+1)) :
    (hardSpectatorShift a q p).1 (Fin.castAdd l i) -
      (hardSpectatorShift a q p).1 (Fin.castAdd l j) =
    p.1 (Fin.castAdd l i) - p.1 (Fin.castAdd l j) := by
  simp only [hardSpectatorShift, Pi.add_apply, hardSpectatorDisplacement, Fin.append_left]
  abel

/-- The full physical spatial charge, including spectators, is unchanged. -/
theorem hardSpectatorShift_momentum (h : ℝ) (q : Shell l) (p : Modes ((a+1)+l)) :
    (freeTotal h (hardSpectatorShift a q p).1).2 = (freeTotal h p.1).2 := by
  rw [freeTotal_space, freeTotal_space, ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [hardSpectatorShift, Pi.add_apply, Finset.sum_add_distrib,
    hardSpectatorDisplacement_sum, add_zero]

/-- The exact full energy transfer is bounded using only the spectator
transfers, independently of the active and spectator momenta. -/
theorem hardSpectatorShift_energy (h : ℝ) (q : Shell l) (p : Modes ((a+1)+l)) :
    |(freeTotal h (hardSpectatorShift a q p).1).1 - (freeTotal h p.1).1| ≤
      2 * |h| * ∑ j, ‖q j‖ := by
  simp only [freeTotal_time, ← Finset.mul_sum, ← mul_sub, abs_mul]
  have hE : |(∑ i, ‖(hardSpectatorShift a q p).1 i‖) - ∑ i, ‖p.1 i‖| ≤
      ∑ i, ‖hardSpectatorDisplacement a q i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    simp [hardSpectatorShift]
  calc
    _ ≤ |h| * (2 * ∑ j, ‖q j‖) :=
      mul_le_mul_of_nonneg_left (hE.trans (hardSpectatorDisplacement_normSum a q)) (abs_nonneg _)
    _ = _ := by ring

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The translation is an isometry on the original labelled Lebesgue–spin
carrier. The map acts before the Bose symmetrizers. -/
def hardSpectatorTranslate (a : ℕ) (q : Shell l) :
    Lp ℂ 2 (dm ((a+1)+l)) →ₗᵢ[ℂ] Lp ℂ 2 (dm ((a+1)+l)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (hardSpectatorShift a q) (hardSpectatorShift_preserving a q)

theorem hardSpectatorTranslate_ae (a : ℕ) (q : Shell l) (u : Lp ℂ 2 (dm ((a+1)+l))) :
    ⇑(hardSpectatorTranslate a q u) =ᵐ[dm ((a+1)+l)] u ∘ hardSpectatorShift a q :=
  Lp.coeFn_compMeasurePreserving u (hardSpectatorShift_preserving a q)

private theorem hardSpectatorDisplacement_continuous (a l : ℕ) :
    Continuous (hardSpectatorDisplacement (l := l) a) := by
  apply continuous_pi
  intro i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (a+1) ⊕ Fin l ≃ Fin ((a+1)+l)).surjective i
  cases i with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, hardSpectatorDisplacement, Fin.append_left]
    have hsum : Continuous (fun q : Shell l => ∑ j, q j) :=
      continuous_finsetSum Finset.univ fun (j : Fin l) _ => continuous_apply j
    have hc : Continuous (fun _ : Shell l => -((a+1 : ℕ) : ℝ)⁻¹) := continuous_const
    exact hc.smul hsum
  | inr i =>
    simp only [finSumFinEquiv_apply_right, hardSpectatorDisplacement, Fin.append_right]
    exact continuous_apply i

theorem continuous_hardSpectatorTranslate (a : ℕ) (u : Lp ℂ 2 (dm ((a+1)+l))) :
    Continuous (fun q : Shell l => hardSpectatorTranslate a q u) := by
  have : BorelSpace Component := DiscreteMeasurableSpace.toBorelSpace
  have : IsLocallyFiniteMeasure (dm ((a+1)+l)) := by
    unfold dm
    infer_instance
  have : DiscreteTopology Component := inferInstance
  have : (dm ((a+1)+l)).Regular := by
    apply Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure
  let f (q : Shell l) : C(Modes ((a+1)+l), Modes ((a+1)+l)) :=
    ⟨hardSpectatorShift a q, (continuous_fst.add continuous_const).prodMk continuous_snd⟩
  have hf : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry (f := f)
      ((continuous_snd.fst.add ((hardSpectatorDisplacement_continuous a l).comp continuous_fst)).prodMk
        continuous_snd.snd)
  exact continuous_const.compMeasurePreservingLp hf (hardSpectatorShift_preserving a) (by norm_num)

end QG.Scalar.Fields
