import QG.Scalar.Laboratory.Communication.WorkingSpace.RowLift
import QG.Scalar.Laboratory.Communication.Offers.StageRates

/-! A rapid comparison between placed physical and ordinary rows. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

private theorem rapidCost_absorb {j N : ℕ} (hj : 4 ≤ j) :
    100 * rapidCost j (N+4) ≤ rapidCost j N := by
  have hj4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := lt_of_lt_of_le (by norm_num) hj4
  have h : (100 : ℝ) ≤ (j : ℝ)^4 :=
    (by norm_num : (100 : ℝ) ≤ 4^4).trans (pow_le_pow_left₀ (by norm_num) hj4 _)
  simp only [rapidCost, ← ENNReal.ofReal_ofNat (n := 100),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right h (zpow_pos hj0 _).le).trans_eq ?_
  rw [← zpow_natCast, ← zpow_add₀ hj0.ne']
  congr 1
  push_cast
  ring

private theorem pullOp_pullOp_symm {H : Hilbert} (U : Unitary H H) (Q : Op H) :
    pullOp U.symm (pullOp U Q) = Q := by
  apply ContinuousLinearMap.ext
  intro z
  change U (U.symm (Q (U (U.symm z)))) = Q z
  rw [U.apply_symm_apply, U.apply_symm_apply]

private theorem bandLift_comp_eq {c : Constants} {x : Realized c}
    {T : x.H.E →L[ℂ] FrameSpace x.H} {t : ℝ} {j : ℕ} {u : ℕ → Forty → x.H.E}
    (hu : ∀ i, MemLp (u i) 2 volume) {R Q : Op x.H} (h : R = Q)
    (hf : ∀ i, MemLp (Q ∘ u i) 2 volume) :
    bandLift T t j (fun i => R.comp_memLp' (hu i)) = bandLift T t j hf := by
  subst R
  rfl

/-- At a fixed graph order and polynomial price the entire placed column
comparison survives an inserted row, uniformly over its date, band, and
complete density list. The threshold depends only on the rates and orders. -/
theorem uniform_row_columnComparison (m n D N : ℕ) {δ : ℕ → ℝ} (hδ : RapidError δ) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} (S : Sectors x.H)
      {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H}
      (_ : BandReader x S j T) (t : ℝ) (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E)
      (W W' Q : Op x.H),
      BandCommutes S (lowRegion x) (pullOp x.J W') → ‖W'‖ ≤ 1 →
      ColumnComparison U t v u (rapidCost j (N+4)) →
      FrameEstimate U.labels U.P u (rapidCost j (N+4)) →
      FrameEstimate U.labels U.P (fun i X => Q (u i X)) (rapidCost j (N+4)) →
      ColumnGraph x S m v (ENNReal.ofReal ((j : ℝ)^D)) →
      UnitGraph S j n u (ENNReal.ofReal (j : ℝ)) →
      RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) m (δ j) W W' →
      RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) n (δ j) W'
        (pullOp (S.scaling (physicalS j)) Q) →
      ColumnComparison U t (fun i => W (v i)) (fun i X => Q (u i X)) (rapidCost j N) := by
  have hPhysicalRate := (hδ.sq.mul_right (PolynomialPrice.monomial D)).bound (N+4)
  have hOrdinaryRate := (hδ.sq.mul_right (PolynomialPrice.monomial 1)).bound (N+4)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hPhysicalRate, hOrdinaryRate,
    RapidError.invScale.bound (N+4)] with j hj hp ho hScale
  intro c x S w ι A ε U T hT t v u W W' Q hCommutes hW' hPre hFrame hFrameOut hPhysical hOrdinary hd he
  let E := rapidCost j (N+4)
  have hS : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hPlacement : ENNReal.ofReal ((physicalS j)^(-4 : ℤ)) ≤ E := by
    apply ENNReal.ofReal_le_ofReal
    refine (zpow_le_zpow_right₀ hS (by norm_num : (-4 : ℤ) ≤ -1)).trans ?_
    rw [zpow_neg_one]
    exact hScale
  have hBand : bandLoss j E ≤ 4 * E := by
    unfold bandLoss
    exact (mul_le_mul_right (add_le_add le_rfl hPlacement) 2).trans_eq (by ring)
  have hInput : centreColumnError (x.J.symm ∘ v) (bandLift T t j hFrame.finite) ≤ 10 * E :=
    (hT.lift_comparison ((by decide : 2 ≤ 4).trans hj) hFrame hPre).trans
      ((mul_le_mul_right (add_le_add le_rfl hBand) 2).trans_eq (by ring))
  have hRow := hT.row_centreColumnError_le hCommutes hFrame.finite hInput hPhysical hOrdinary hd he
  have hP : ENNReal.ofReal ((δ j)^2) * ENNReal.ofReal ((j : ℝ)^D) ≤ E := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hp
  have hO : ENNReal.ofReal ((δ j)^2) * ENNReal.ofReal (j : ℝ) ≤ E := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [pow_one] using ho)
  have hMiddle : ENNReal.ofReal (‖W'‖^2) * (10 * E) ≤ 10 * E := by
    have h : ENNReal.ofReal (‖W'‖^2) ≤ 1 := by
      simpa only [one_pow, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) hW' 2)
    exact (mul_le_mul_left h (10 * E)).trans_eq (one_mul _)
  have hOut : centreColumnError (x.J.symm ∘ W ∘ v) (bandLift T t j hFrameOut.finite) ≤ 46 * E := by
    refine le_trans ?_ ((mul_le_mul_right (add_le_add hP
      (mul_le_mul_right (add_le_add hMiddle hO) 2)) 2).trans_eq (by ring))
    rw [← bandLift_comp_eq hFrame.finite (pullOp_pullOp_symm (S.scaling (physicalS j)) Q)
      hFrameOut.finite]
    exact hRow
  have hResult := hT.compare hFrameOut hOut
  intro b hb
  refine (hResult b hb).trans (le_trans ?_ (rapidCost_absorb hj))
  exact (mul_le_mul_right (add_le_add le_rfl hBand) 2).trans_eq (by ring)

theorem eventually_row_columnComparison {c : Constants} {x : Realized c}
    (S : Sectors x.H) (m n D N : ℕ) {δ : ℕ → ℝ} (hδ : RapidError δ) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H}
      (_ : BandReader x S j T) (t : ℝ) (v : ℕ → x.H.E) (u : ℕ → Forty → x.H.E)
      (W W' Q : Op x.H),
      BandCommutes S (lowRegion x) (pullOp x.J W') → ‖W'‖ ≤ 1 →
      ColumnComparison U t v u (rapidCost j (N+4)) →
      FrameEstimate U.labels U.P u (rapidCost j (N+4)) →
      FrameEstimate U.labels U.P (fun i X => Q (u i X)) (rapidCost j (N+4)) →
      ColumnGraph x S m v (ENNReal.ofReal ((j : ℝ)^D)) →
      UnitGraph S j n u (ENNReal.ofReal (j : ℝ)) →
      RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) m (δ j) W W' →
      RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) n (δ j) W'
        (pullOp (S.scaling (physicalS j)) Q) →
      ColumnComparison U t (fun i => W (v i)) (fun i X => Q (u i X)) (rapidCost j N) := by
  filter_upwards [uniform_row_columnComparison m n D N hδ] with j hj
  exact hj (x := x) S

end QG.Scalar.Measurements.Laboratory
