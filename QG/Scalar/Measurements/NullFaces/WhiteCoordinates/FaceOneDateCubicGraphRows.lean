import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import QG.Scalar.Laboratory.Resets.FockEnergyRows
import QG.Spectral.Powers
import Mathlib.Algebra.Order.Chebyshev

/-! A full higher Fock graph from count-weighted, single-removal rows. -/

noncomputable section

open MeasureTheory Filter QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 1500000

/-- Jensen on each shell, adding one slot of weight one to include the vacuum. -/
theorem oneDateShiftedEnergy_pow_le (m : ℕ) (hm : 0 < m) {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (1 + ∑ i, w i) ^ (2 * m) ≤
      (1 + (n : ℝ)) ^ (2 * m) * (1 + ∑ i, w i ^ (2 * m)) := by
  let f : Fin (n + 1) → ℝ := Fin.snoc w 1
  have hf (i : Fin (n+1)) : 0 ≤ f i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [f]
    · simpa [f] using hw j
  have he : 2 * m - 1 + 1 = 2 * m := by omega
  have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin (n+1))))
    (f := f) (fun i _ => hf i) (2*m-1)
  rw [he, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  have h₁ : ∑ i, f i = 1 + ∑ i, w i := by
    rw [Fin.sum_univ_castSucc]
    simp [f, add_comm]
  have h₂ : ∑ i, f i ^ (2 * m) = 1 + ∑ i, w i ^ (2 * m) := by
    rw [Fin.sum_univ_castSucc]
    simp [f, add_comm]
  rw [h₁, h₂, add_comm (n : ℝ) 1] at h
  have hBase : (1 : ℝ) ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hTail : 0 ≤ 1 + ∑ i, w i ^ (2 * m) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => pow_nonneg (hw i) _)
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hBase (Nat.sub_le (2 * m) 1)) hTail)

variable {H : Hilbert} {h : ℝ}

/-- A squared budget made from one count moment and only one weighted
removed particle at a time. The row weight uses the outgoing occupation
before removal and hence also counts the full spectator. -/
def oneDateCubicRemovalBudget (S : Sectors H) (w : Space3 → ℝ)
    (m : ℕ) (v : H.E) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal ((1 + (n : ℝ)) ^ (2 * m)) *
    ∫⁻ p : Modes n, ENNReal.ofReal (‖S.wave n v p.1 p.2‖ ^ 2) ∂dm n) +
  (∑' n : ℕ, ENNReal.ofReal ((2 + (n : ℝ)) ^ (2 * m)) *
    ∫⁻ p : Modes 1 × Modes n, ENNReal.ofReal (w (p.1.1 0) ^ (2 * m)) *
      ENNReal.ofReal (‖raw (S.wave (1 + n) v) p.1 p.2‖ ^ 2) ∂(dm 1).prod (dm n))

/-- Count-weighted one-body removal bounds imply the maximal integer graph
of the full additive physical spectrum. The sole estimate in this step
is the shellwise power inequality, and the price is exactly the square
root of the specified row budget. -/
theorem oneDateStepPower_of_removalBudget (F : Fock H h) {w : Space3 → ℝ} (hw : Measurable w)
    (hw₀ : ∀ k, 0 ≤ w k) (m : ℕ) (hm : 0 < m) (v : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hRows : oneDateCubicRemovalBudget (faceFockSectors F) w m v ≤ ENNReal.ofReal C) :
    (faceStepEnergy F hw).graphBound m v (Real.sqrt C) := by
  let S := faceFockSectors F
  let Q := faceStepEnergyShell w hw
  let A := faceStepEnergy F hw
  let g := powerSymbol (m : ℝ)
  have hg := powerMeas (m : ℝ)
  apply (sharpCutBound A hg v (Real.sqrt C)).mpr
  intro L
  let u := A.bounded (cut g L) v
  let mass (n : ℕ) := ∫ p : Modes n, ‖S.wave n u p.1 p.2‖ ^ 2 ∂dm n
  have hsum : HasSum mass (‖u‖ ^ 2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (Complex.hasSum_re (S.inner u u)).congr_fun fun n => sector_integral_sq (S.valid n u)
  let e (n : ℕ) (p : Modes n) := ENNReal.ofReal (‖S.wave n v p.1 p.2‖ ^ 2)
  let a (n : ℕ) := ENNReal.ofReal ((1 + (n : ℝ)) ^ (2 * m))
  let W := fun k : Space3 => ENNReal.ofReal (w k ^ (2*m))
  have hW : Measurable W := (hw.pow_const _).ennreal_ofReal
  let first (n : ℕ) := ∫⁻ p : Modes n, e n p ∂dm n
  let second (n : ℕ) := ∫⁻ p : Modes n, (∑ i, W (p.1 i)) * e n p ∂dm n
  have hMass (n : ℕ) : ENNReal.ofReal (mass n) ≤ a n * first n + a n * second n := by
    unfold mass first second
    rw [ofReal_integral_eq_lintegral_ofReal
      ((sector_memLp (S.valid n u)).integrable_norm_pow (by decide))
      (ae_of_all _ fun _ => sq_nonneg _)]
    have hmeas : AEMeasurable (e n) (dm n) :=
      (((sector_memLp (S.valid n v)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
    rw [← mul_add]
    rw [← lintegral_add_left' (μ := dm n) hmeas]
    rw [← lintegral_const_mul' (μ := dm n) _ _ (by dsimp [a]; finiteness)]
    apply lintegral_mono_ae
    have hWave : ∀ᵐ p : Modes n ∂dm n,
        S.wave n u p.1 = cut g L (Q.value n p.1) • S.wave n v p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Q.spectral_bounded S (cutBB hg L) n v)
    filter_upwards [hWave] with p hp
    change S.wave n u p.1 = _ at hp
    rw [congrFun hp p.2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    change ENNReal.ofReal (‖cut g L (Q.value n p.1)‖ ^ 2) * e n p ≤
      a n * (e n p + (∑ i, W (p.1 i)) * e n p)
    have hAdd : e n p + (∑ i, W (p.1 i)) * e n p =
        (1 + ∑ i, W (p.1 i)) * e n p := by rw [add_mul, one_mul]
    rw [hAdd, ← mul_assoc]
    apply mul_le_mul' ?_ le_rfl
    have hNonneg : 0 ≤ 1 + ∑ i, w (p.1 i) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hw₀ (p.1 i))
    have hNonnegPow : 0 ≤ ∑ i, w (p.1 i) ^ (2 * m) :=
      Finset.sum_nonneg fun i _ => pow_nonneg (hw₀ (p.1 i)) _
    have hSym : ‖cut g L (Q.value n p.1)‖ ^ 2 ≤ (1 + ∑ i, w (p.1 i)) ^ (2 * m) := by
      by_cases hL : Q.value n p.1 ∈ band g L
      · rw [cut, Set.indicator_of_mem hL]
        change ‖powerSymbol (m : ℝ) (∑ i, w (p.1 i))‖ ^ 2 ≤ _
        rw [powerSymbol, Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg
          (pow_nonneg hNonneg _), ← pow_mul, Nat.mul_comm]
      · rw [cut, Set.indicator_of_notMem hL, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact pow_nonneg hNonneg _
    apply (ENNReal.ofReal_le_ofReal (hSym.trans (oneDateShiftedEnergy_pow_le m hm
      (fun i => w (p.1 i)) (fun i => hw₀ (p.1 i))))).trans_eq
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hNonnegPow,
      ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hw₀ (p.1 i)) _)]
  have hTotal : ENNReal.ofReal (‖u‖ ^ 2) ≤ oneDateCubicRemovalBudget S w m v := by
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => integral_nonneg fun _ => sq_nonneg _) hsum.summable]
    apply (ENNReal.tsum_le_tsum hMass).trans_eq
    rw [ENNReal.tsum_add]
    unfold oneDateCubicRemovalBudget
    congr 1
    rw [tsum_eq_zero_add' ENNReal.summable, show second 0 = 0 by simp [second], mul_zero, zero_add]
    apply tsum_congr
    intro n
    have hRows := weighted_removed_row_lintegral hW (S.valid (1 + n) v)
    rw [Nat.add_comm n 1]
    change a (1 + n) * second (1 + n) = _
    rw [show second (1 + n) = _ from hRows]
    have ha : a (1 + n) = ENNReal.ofReal ((2 + (n : ℝ)) ^ (2*m)) := by
      unfold a
      rw [Nat.cast_add, Nat.cast_one]
      congr 2
      ring
    rw [ha]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hC]
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hTotal.trans hRows)

end QG.Scalar.Laboratory
