import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPhysical
import QG.Scalar.Laboratory.Resets.ResetScaledCylinder

/-! Pull back the physical Wick cubic on the real white Hilbert space. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory

open private whiteCutCLM from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandCuts

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem stationWickPull_parseval (b : HilbertBasis ℕ ℝ E) (f : E →L[ℝ] ℝ) :
    HasSum (fun i => f (b i) ^ 2) (‖f‖ ^ 2) := by
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hn : ‖v‖ = ‖f‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map f
  have h := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq, hn] at h
  apply h.congr_fun
  intro i
  have hEval : ⟪v, b i⟫_ℝ = f (b i) := InnerProductSpace.toDual_symm_apply
  rw [show ⟪b i, v⟫_ℝ = f (b i) from (real_inner_comm _ _).trans hEval, hEval, pow_two]

private theorem stationWickPull_last (b : HilbertBasis ℕ ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (V : E →L[ℝ] E)
    (hB : Summable (fun p : ℕ × ℕ => B (b p.1) (b p.2) ^ 2)) :
    Summable (fun p : ℕ × ℕ => B (b p.1) (V (b p.2)) ^ 2) ∧
      (∑' p : ℕ × ℕ, B (b p.1) (V (b p.2)) ^ 2) ≤
        ‖V‖ ^ 2 * ∑' p : ℕ × ℕ, B (b p.1) (b p.2) ^ 2 := by
  let f (p : ℕ × ℕ) := B (b p.1) (b p.2) ^ 2
  let g (p : ℕ × ℕ) := B (b p.1) (V (b p.2)) ^ 2
  have hRow (i : ℕ) : HasSum (fun j => g (i, j)) (‖(B (b i)).comp V‖ ^ 2) :=
    stationWickPull_parseval b ((B (b i)).comp V)
  have hLe (i : ℕ) : (∑' j, g (i, j)) ≤ ‖V‖ ^ 2 * ∑' j, f (i, j) := by
    rw [(hRow i).tsum_eq, (stationWickPull_parseval b (B (b i))).tsum_eq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le (B (b i)) V) 2
    rwa [mul_pow, mul_comm (‖B (b i)‖ ^ 2) (‖V‖ ^ 2)] at h
  have hRows : Summable (fun i => ∑' j, g (i, j)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hLe
      (hB.prod.mul_left (‖V‖ ^ 2))
  have hG : Summable g :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => (hRow i).summable, hRows⟩
  refine ⟨hG, ?_⟩
  rw [hG.tsum_prod' hG.prod_factor, hB.tsum_prod' hB.prod_factor, ← tsum_mul_left]
  exact hRows.tsum_le_tsum hLe (hB.prod.mul_left (‖V‖ ^ 2))

private theorem stationWickPull_pair (b : HilbertBasis ℕ ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (V : E →L[ℝ] E)
    (hB : Summable (fun p : ℕ × ℕ => B (b p.1) (b p.2) ^ 2)) :
    Summable (fun p : ℕ × ℕ => B (V (b p.1)) (V (b p.2)) ^ 2) ∧
      (∑' p : ℕ × ℕ, B (V (b p.1)) (V (b p.2)) ^ 2) ≤
        ‖V‖ ^ 4 * ∑' p : ℕ × ℕ, B (b p.1) (b p.2) ^ 2 := by
  let f (p : ℕ × ℕ) := B (b p.1) (b p.2) ^ 2
  let g (p : ℕ × ℕ) := B (V (b p.1)) (b p.2) ^ 2
  let swap := Equiv.prodComm ℕ ℕ
  have hF : Summable f := hB
  have hFlip := stationWickPull_last b B.flip V (swap.summable_iff.mpr hF)
  have hG : Summable g := swap.summable_iff.mp hFlip.1
  have hBound : (∑' p, g p) ≤ ‖V‖ ^ 2 * ∑' p, f p := by
    calc
      _ = ∑' p, g (swap p) := (swap.tsum_eq g).symm
      _ ≤ ‖V‖ ^ 2 * ∑' p, f (swap p) := hFlip.2
      _ = _ := congrArg (‖V‖ ^ 2 * ·) (swap.tsum_eq f)
  have hBoth := stationWickPull_last b (B.comp V) V hG
  refine ⟨hBoth.1, hBoth.2.trans ?_⟩
  calc
    _ ≤ ‖V‖ ^ 2 * (‖V‖ ^ 2 * ∑' p, f p) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ = _ := by ring

end Hilbert

/-- The two basis contractions of a fixed first slot cost at most
the original squared sum times the fourth power of the read map's norm. -/
theorem stationWickPull_hs {c : Constants} (A : Shear c)
    (V : realFrameSpace →L[ℝ] realFrameSpace) (b : WhiteBasis) (u : realFrameSpace) :
    Summable (fun ij : ℕ × ℕ => A.A (V u) (V (b ij.1)) (V (b ij.2)) ^ 2) ∧
      (∑' ij : ℕ × ℕ, A.A (V u) (V (b ij.1)) (V (b ij.2)) ^ 2) ≤
        ‖V‖ ^ 4 * ∑' ij : ℕ × ℕ, A.A (V u) (b ij.1) (b ij.2) ^ 2 :=
  stationWickPull_pair b (A.A (V u)) V (A.hs b (V u)).1

private def stationWickPull_trilinear (B : WhiteTrilinear)
    (V : realFrameSpace →L[ℝ] realFrameSpace) : WhiteTrilinear :=
  let E := realFrameSpace
  let H := E →L[ℝ] ℝ
  let pre := (ContinuousLinearMap.compL ℝ E E ℝ).flip V
  ((ContinuousLinearMap.compL ℝ E H H) pre).comp (B.bilinearComp V V)

/-- Pulling back all three white slots preserves the Wick cubic structure. -/
def stationWickPull {c : Constants} (A : Shear c)
    (V : realFrameSpace →L[ℝ] realFrameSpace) : FaceWickCubic where
  A := stationWickPull_trilinear A.A V
  swap₁ u v w := A.swap₁ (V u) (V v) (V w)
  swap₂ u v w := A.swap₂ (V u) (V v) (V w)
  cost := ‖V‖ ^ 6 * (contractionCost A.C / 2 ^ A.cut.first)
  hs b u := by
    obtain ⟨hS, hMass⟩ := stationWickPull_hs A V b u
    refine ⟨hS, hMass.trans ?_⟩
    let C := contractionCost A.C / (2 : ℝ) ^ A.cut.first
    have hC : 0 ≤ C := div_nonneg (contractionCost_nonneg _) (by positivity)
    calc
      _ ≤ ‖V‖ ^ 4 * (C * ‖V u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (A.hs b (V u)).2 (by positivity)
      _ ≤ ‖V‖ ^ 4 * (C * (‖V‖ * ‖u‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm u) 2) hC) (by positivity)
      _ = _ := by change _ = (‖V‖ ^ 6 * C) * ‖u‖ ^ 2; ring

theorem stationWickPull_eval {c : Constants} (A : Shear c)
    (V : realFrameSpace →L[ℝ] realFrameSpace) (u v w : realFrameSpace) :
    (stationWickPull A V).A u v w = A.A (V u) (V v) (V w) :=
  rfl

private theorem stationWickPull_energyMeasurable (c : Constants) :
    Measurable (fun k : Space3 => c.hbar * ‖k‖) :=
  measurable_const.mul continuous_norm.measurable

private theorem stationWickPull_energyEven (c : Constants) (k : Space3) :
    c.hbar * ‖-k‖ = c.hbar * ‖k‖ := by rw [norm_neg]

private def stationWickPull_highMap (c : Constants) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    realFrameSpace →L[ℝ] realFrameSpace :=
  (resetDilateIso hL).toLinearIsometry.toContinuousLinearMap.comp
    (whiteCutCLM {k | R < c.hbar * ‖k‖}
      (measurableSet_lt measurable_const (stationWickPull_energyMeasurable c))
      (fun k => by change R < c.hbar * ‖-k‖ ↔ R < c.hbar * ‖k‖; rw [norm_neg]))

/-- The dilated physical Wick cubic with all three white slots cut above R. -/
def stationWickPull_high {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (R : ℝ) : FaceWickCubic :=
  stationWickPull A (stationWickPull_highMap c hL R)

theorem stationWickPull_high_eval {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (R : ℝ) (u v w : realFrameSpace) :
    let h := fun k : Space3 => c.hbar * ‖k‖
    let hm : Measurable h := stationWickPull_energyMeasurable c
    let he : ∀ k, h (-k) = h k := stationWickPull_energyEven c
    let V := fun z => resetDilateReal hL (faceHighBandWhite hm he R z)
    (stationWickPull_high A hL R).A u v w = A.A (V u) (V v) (V w) :=
  rfl

/-- The same physical dilation on all legs, with the momentum cut removed. -/
def stationWickPull_uncut {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L) :
    FaceWickCubic :=
  stationWickPull A (resetDilateIso hL).toLinearIsometry.toContinuousLinearMap

theorem stationWickPull_uncut_eval {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (u v w : realFrameSpace) :
    (stationWickPull_uncut A hL).A u v w =
      A.A (resetDilateReal hL u) (resetDilateReal hL v) (resetDilateReal hL w) :=
  rfl

end QG.Scalar.Measurements.Stations
