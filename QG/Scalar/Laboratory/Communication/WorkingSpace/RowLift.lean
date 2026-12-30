import QG.Scalar.Laboratory.Communication.Apertures.BandRow
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference
import QG.Scalar.Laboratory.Communication.Controllers.UnitTails

/-! The three square-column costs for an inserted laboratory row. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {j m n : ℕ}
  {T : x.H.E →L[ℂ] FrameSpace x.H} {a : ℝ}
  {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}

private theorem physical_row_error {W W' : Op x.H} {d : ℝ} {B : ℝ≥0∞}
    (hGraph : ColumnGraph x S m v B)
    (hDiff : RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) m d W W') :
    centreColumnError (x.J.symm ∘ W ∘ v) (x.J.symm ∘ W' ∘ v) ≤
      ENNReal.ofReal (d^2) * B := by
  obtain ⟨y, hy, hB⟩ := hGraph
  refine le_trans ?_ (mul_le_mul_right hB _)
  unfold centreColumnError
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have h := hDiff ((physicalSpectrum_graphBound_iff x S m (v i) ‖y i‖).mpr
    ⟨y i, hy i, le_rfl⟩)
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)

private theorem carry_row_error (W' : Op x.H) (p q : ℕ → x.H.E) :
    centreColumnError (pullOp x.J W' ∘ p) (pullOp x.J W' ∘ q) ≤
      ENNReal.ofReal (‖W'‖^2) * centreColumnError p q := by
  unfold centreColumnError
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  change ENNReal.ofReal (‖x.J.symm (W' (x.J (p i))) - x.J.symm (W' (x.J (q i)))‖^2) ≤ _
  rw [← map_sub, x.J.symm.norm_map, ← map_sub, ← map_sub, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← x.J.norm_map (p i - q i)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (W'.le_opNorm _) 2)

private theorem ordinary_row_error (hT : BandReader x S j T)
    {W' Q : Op x.H} {e : ℝ} {C : ℝ≥0∞}
    (hu : ∀ i, MemLp (u i) 2 volume) (hGraph : UnitGraph S j n u C)
    (hDiff : RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) n e W' Q) :
    centreColumnError (bandLift T a j (fun i => (pullOp x.J W').comp_memLp' (hu i)))
      (bandLift T a j (fun i => (pullOp (S.scaling (physicalS j)).symm Q).comp_memLp' (hu i))) ≤
      ENNReal.ofReal (e^2) * C := by
  obtain ⟨g, hg, hC⟩ := hGraph
  refine (hT.bandLift_centreColumnError_le _ _).trans (le_trans ?_ (mul_le_mul_right hC _))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  unfold sectionMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hg i).mono fun X hX => ?_)
  have h := hDiff hX
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at h
  change ENNReal.ofReal
    (‖x.J.symm (W' (x.J (u i X))) -
      S.scaling (physicalS j) (Q ((S.scaling (physicalS j)).symm (u i X)))‖^2) ≤ _
  rw [← x.J.norm_map (_ - _), map_sub, x.J.apply_symm_apply,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- Compare an actual physical row with the dilated ordinary row on the
same date and band. The middle row supplies the exterior commutation.
The budgets are squared discrepancy and squared graph prices. -/
theorem BandReader.row_centreColumnError_le (hT : BandReader x S j T)
    {W W' Q : Op x.H} {d e : ℝ} {A B C : ℝ≥0∞}
    (hCommutes : BandCommutes S (lowRegion x) (pullOp x.J W'))
    (hu : ∀ i, MemLp (u i) 2 volume)
    (hInput : centreColumnError (x.J.symm ∘ v) (bandLift T a j hu) ≤ A)
    (hPhysical : ColumnGraph x S m v B) (hOrdinary : UnitGraph S j n u C)
    (hPhysicalDiff :
      RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) m d W W')
    (hOrdinaryDiff :
      RowDifference (S.jointEnergy c.hbar 1) ((S.scaling (physicalS j)).trans x.J) n e W' Q) :
    centreColumnError (x.J.symm ∘ W ∘ v)
      (bandLift T a j (fun i => (pullOp (S.scaling (physicalS j)).symm Q).comp_memLp' (hu i))) ≤
      2 * (ENNReal.ofReal (d^2) * B +
        2 * (ENNReal.ofReal (‖W'‖^2) * A + ENNReal.ofReal (e^2) * C)) := by
  let R := pullOp x.J W'
  let p := x.J.symm ∘ W' ∘ v
  let q := R ∘ bandLift T a j hu
  have hp : p = R ∘ (x.J.symm ∘ v) := by
    funext i
    change x.J.symm (W' (v i)) = x.J.symm (W' (x.J (x.J.symm (v i))))
    rw [x.J.apply_symm_apply]
  have hq : q = bandLift T a j (fun i => R.comp_memLp' (hu i)) := by
    funext i
    exact hT.bandLift_insert hCommutes hu i
  have hMiddle : centreColumnError p q ≤ ENNReal.ofReal (‖W'‖^2) * A := by
    rw [hp]
    exact (carry_row_error W' (x.J.symm ∘ v) (bandLift T a j hu)).trans
      (mul_le_mul_right hInput _)
  refine (centreColumnError_le _ p _).trans (mul_le_mul_right (add_le_add
    (physical_row_error hPhysical hPhysicalDiff) ?_) _)
  refine (centreColumnError_le p q _).trans (mul_le_mul_right (add_le_add hMiddle ?_) _)
  rw [hq]
  exact ordinary_row_error hT hu hOrdinary hOrdinaryDiff

end QG.Scalar.Measurements.Laboratory
