import QG.Scalar.Laboratory.Communication.WorkingSpace.PositionMoment
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference

/-! Transfer of squared column comparisons at the installed centres to the
original position-weighted comparisons along signed waits. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ContinuousLinearMap
open ScalarModel.Lab (Envelopes Forty centres packet)
open Canonical.Timing (StockBand lowWait)
open QG.Scalar.Laboratory.LabTriangle.PositionPacket
open private lowWait_shift_le lowWait_dialExp from QG.Scalar.Laboratory.Communication.WorkingSpace.FlightDifference

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

theorem lowWait_at_centres (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (a : ℝ) :
    lowWait U centres a = exp ((-(a / physicalS j) : ℝ) • (Complex.I • U.d)) := by
  have hcut := QG.Scalar.Laboratory.LabTriangle.cutoff_one_near_centres.self_of_nhds
  rw [lowWait_dialExp U hB, dialAt, hcut, QG.Scalar.Laboratory.LabTriangle.moved_centres, adjoint_one]
  simp

private theorem weighted_centre_bound (E : Envelopes) (j : ℕ)
    (τ : State x.H) (f : ℕ → Forty → x.H.E) (v : ℕ → x.H.E) {K : ℝ}
    (hK : ∀ i X, ‖f i X - f i centres‖ ≤ K * ‖X - centres‖ * ‖τ.vec i‖) :
    (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet E j X‖ ^ 2 * ‖f i X - v i‖ ^ 2)) ≤
      2 * (∑' i, ENNReal.ofReal (‖f i centres - v i‖ ^ 2)) +
        ENNReal.ofReal (2 * K ^ 2 * E.ξ ^ 2 * momentBound E 2) := by
  let D (X : Forty) := ‖packet E j X‖ ^ 2
  let M (X : Forty) := D X * ‖X - centres‖ ^ 2
  let I := ∫⁻ X, ENNReal.ofReal (M X)
  let R (i : ℕ) := ‖f i centres - v i‖ ^ 2
  let W (i : ℕ) := ‖τ.vec i‖ ^ 2
  have hD : AEMeasurable (fun X => ENNReal.ofReal (D X)) volume :=
    (density_integrable E j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hM : AEMeasurable (fun X => ENNReal.ofReal (M X)) volume :=
    (packet_position_secondMoment E j).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hC (i : ℕ) : (∫⁻ X, ENNReal.ofReal (D X * ‖f i X - v i‖ ^ 2)) ≤
      2 * ENNReal.ofReal (R i) + (ENNReal.ofReal (2 * K ^ 2) * I) * ENNReal.ofReal (W i) := by
    let k (X : Forty) := K * ‖X - centres‖ * ‖τ.vec i‖
    have hl (X : Forty) : ‖f i X - v i‖ ≤ ‖f i centres - v i‖ + k X := by
      rw [add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f i centres) _).trans (add_le_add (hK i X) le_rfl)
    have hsq (X : Forty) : ‖f i X - v i‖ ^ 2 ≤ 2 * R i + 2 * k X ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hl X) 2).trans ?_
      dsimp only [R]
      nlinarith only [sq_nonneg (‖f i centres - v i‖ - k X)]
    have hb (X : Forty) : ENNReal.ofReal (D X * ‖f i X - v i‖ ^ 2) ≤
        (2 * ENNReal.ofReal (R i)) * ENNReal.ofReal (D X) +
          (ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (W i)) * ENNReal.ofReal (M X) := by
      have hd : 0 ≤ D X := sq_nonneg _
      have hr : 0 ≤ R i := sq_nonneg _
      have hw : 0 ≤ W i := sq_nonneg _
      calc
        _ ≤ ENNReal.ofReal (D X * (2 * R i + 2 * k X ^ 2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsq X) hd)
        _ = _ := by
          rw [show D X * (2 * R i + 2 * k X ^ 2) =
              (2 * R i) * D X + ((2 * K ^ 2) * W i) * M X by
                dsimp only [k, W, M]
                ring,
            ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hr) hd)
              (mul_nonneg (mul_nonneg (by positivity) hw) (mul_nonneg hd (sq_nonneg _))),
            ENNReal.ofReal_mul (mul_nonneg (by norm_num) hr),
            ENNReal.ofReal_mul (mul_nonneg (by positivity) hw),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K ^ 2)]
    refine (lintegral_mono hb).trans_eq ?_

    have hm : AEMeasurable (fun X => 2 * ENNReal.ofReal (R i) * ENNReal.ofReal (D X)) volume :=
      aemeasurable_const.mul hD
    have hdensity : (∫⁻ X, ENNReal.ofReal (D X)) = 1 := packet_density_lintegral E j
    rw [lintegral_add_left' hm, lintegral_const_mul'' _ hD, lintegral_const_mul'' _ hM, hdensity, mul_one]
    congr 1
    exact mul_right_comm _ _ _
  calc
    _ ≤ ∑' i, (2 * ENNReal.ofReal (R i) +
        (ENNReal.ofReal (2 * K ^ 2) * I) * ENNReal.ofReal (W i)) := ENNReal.tsum_le_tsum hC
    _ = 2 * (∑' i, ENNReal.ofReal (R i)) + ENNReal.ofReal (2 * K ^ 2) * I := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) τ.trace_one.summable,
        τ.trace_one.tsum_eq, ENNReal.ofReal_one, mul_one]
    _ ≤ _ := by
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K ^ 2)]
      gcongr
      exact packet_position_lintegral_le E j

/-- Any bounded row of norm at most one may be inserted between the two
signed waits. The error is uniform in the targets and the row. -/
theorem centred_opened_columns_le (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a b L₀ : ℝ} (ha : |a| ≤ 5 * physicalS j) (hb : |b| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (Q : Op x.H) (hQ : ‖Q‖ ≤ 1) (τ : State x.H) (v : ℕ → x.H.E) :
    (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 *
      ‖lowWait U X b (Q (lowWait U X a (τ.vec i))) - v i‖ ^ 2)) ≤
      2 * (∑' i, ENNReal.ofReal
        (‖lowWait U centres b (Q (lowWait U centres a (τ.vec i))) - v i‖ ^ 2)) +
      ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) := by
  let f (i : ℕ) (X : Forty) := lowWait U X b (Q (lowWait U X a (τ.vec i)))
  have hs {t : ℝ} (ht : |t| ≤ 5 * physicalS j) (X : Forty) :
      ‖lowWait U X t - lowWait U centres t‖ ≤ 5 * |L₀| * ‖X - centres‖ := by
    simpa only [add_comm centres, sub_add_cancel] using lowWait_shift_le U hB ht hL centres (X - centres)
  have hq (z : x.H.E) : ‖Q z‖ ≤ ‖z‖ :=
    (Q.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
  have hf (i : ℕ) (X : Forty) : ‖f i X - f i centres‖ ≤
      (10 * |L₀|) * ‖X - centres‖ * ‖τ.vec i‖ := by
    let z := lowWait U centres a (τ.vec i)
    let y := lowWait U X a (τ.vec i)
    let B := lowWait U X b
    let C := lowWait U centres b
    change ‖B (Q y) - C (Q z)‖ ≤ _
    have ha' : ‖y - z‖ ≤ (5 * |L₀| * ‖X - centres‖) * ‖τ.vec i‖ := by
      dsimp only [y, z]
      rw [← sub_apply]
      exact ((lowWait U X a - lowWait U centres a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hs ha X) (norm_nonneg _))
    have hb' : ‖B (Q z) - C (Q z)‖ ≤ (5 * |L₀| * ‖X - centres‖) * ‖τ.vec i‖ := by
      rw [← sub_apply]
      have hz := (hq z).trans_eq (QG.Scalar.Laboratory.labLowWait_norm U centres a _)
      refine ((B - C).le_opNorm _).trans (mul_le_mul (hs hb X) hz (norm_nonneg _) (by positivity))
    calc
      _ ≤ ‖B (Q y) - B (Q z)‖ + ‖B (Q z) - C (Q z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (5 * |L₀| * ‖X - centres‖) * ‖τ.vec i‖ +
          (5 * |L₀| * ‖X - centres‖) * ‖τ.vec i‖ := by
        rw [← map_sub B, QG.Scalar.Laboratory.labLowWait_norm U X b, ← map_sub Q]
        exact add_le_add ((hq _).trans ha') hb'
      _ = _ := by ring
  have h := weighted_centre_bound U.E j τ f v hf
  rw [show (2 : ℝ) * (10 * |L₀|) ^ 2 = 200 * L₀ ^ 2 by rw [mul_pow, sq_abs]; ring] at h
  exact h

theorem centred_pre_columns_le (U : StockBand A j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    {a L₀ : ℝ} (ha : |a| ≤ 5 * physicalS j)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (τ : State x.H) (v : ℕ → x.H.E) :
    (∑' i, ∫⁻ X, ENNReal.ofReal (‖packet U.E j X‖ ^ 2 *
      ‖lowWait U X a (τ.vec i) - v i‖ ^ 2)) ≤
      2 * (∑' i, ENNReal.ofReal (‖lowWait U centres a (τ.vec i) - v i‖ ^ 2)) +
        ENNReal.ofReal (200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2) := by
  have h0 : |(0 : ℝ)| ≤ 5 * physicalS j := by rw [abs_zero]; unfold physicalS; positivity
  have he (X : Forty) : lowWait U X 0 = 1 := by simp [lowWait]
  have hId (u : x.H.E) : (1 : Op x.H) u = u := rfl
  have hOne : ‖(1 : Op x.H)‖ ≤ 1 :=
    (opNorm_le_iff zero_le_one).mpr (fun u => by rw [hId, one_mul])
  simpa only [he, hId] using centred_opened_columns_le U hB ha h0 hL 1 hOne τ v

end QG.Scalar.Measurements.Laboratory
