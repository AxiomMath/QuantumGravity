import QG.Scalar.Laboratory.Communication.Offers.CircleProfiles
import QG.Scalar.Laboratory.Dials.LabCircleInitial
import QG.Scalar.Laboratory.Dials.LabCircleSignedWait
import QG.Scalar.Laboratory.Dials.LabCircleOpening
import QG.Scalar.Laboratory.Dials.LabCircleLiftNorm

/-! Column comparisons on the fixed normalized circle. -/

noncomputable section

open AddCircle MeasureTheory Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing QG.Scalar.Laboratory
open ScalarModel.Lab (Ordinary Means Step Frequency)
open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison

set_option autoImplicit false

local instance circleOpenedCostPeriod : Fact ((0 : ℝ) < 16) := ⟨by norm_num⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {dates : List (ℝ × ℝ)} {C : Circle D 1 ε y g dates} {r : ℕ}

abbrev circleWait (d : Op x.H) (hd : IsSelfAdjoint d) (a : ℝ) : Unitary x.H x.H :=
  faceClippedUnitary ((-1 : ℝ) • d) (labCircle_rescale_selfAdjoint hd _) a

abbrev circlePreLift (P : Trajectory C) (B : DialBank x r) (s : Preset) (a : ℝ) (v : x.H.E) :
    x.H.E :=
  liftPacket B C s a (fun θ => P.U θ a v)

abbrev circlePostLift (P : Trajectory C) (B : DialBank x r) (s : Preset) (t a : ℝ)
    (R : Op x.H) (v : x.H.E) : x.H.E :=
  liftPacket B C s a (fun θ => P.U θ a (circleOpenedSeed P t R v θ))

abbrev circleHaar (F : C(AddCircle (16 : ℝ), x.H.E)) :=
  ContinuousMap.toLp 2 (@haarAddCircle 16 _) ℂ F

abbrev circleFourierMiss (r : ℕ) (F : C(AddCircle (16 : ℝ), x.H.E)) : ℝ :=
  ‖labVectorFourierCut (Finset.Icc (-(r : ℤ)) (r : ℤ)) (circleHaar F) - circleHaar F‖

abbrev circleStockMiss (Q : Op x.H) (F : C(AddCircle (16 : ℝ), x.H.E)) : ℝ :=
  ‖circleHaar F - Q.compLp (circleHaar F)‖

/-- Each signed leg has length at most five on the unit-time circle.
The opening itself contributes at most sixteen projection errors. -/
def circleColumnRate (C : Circle D 1 ε y g dates) : ℝ := 160 * ‖labCirclePotentialMap C‖ + 16

theorem circleColumnRate_nonneg (C : Circle D 1 ε y g dates) : 0 ≤ circleColumnRate C := by
  unfold circleColumnRate
  positivity

private theorem circleDate_sub_abs_le (a b : CircleDate) : |(b : ℝ) - a| ≤ 5 := by
  have ha := a.property
  have hb := b.property
  simp only [mem_Icc, mul_one] at ha hb
  exact abs_le.mpr ⟨by linarith only [hb.1, ha.2], by linarith only [ha.1, hb.2]⟩

private theorem circleWait_lift_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (d : Op x.H) (hd : IsSelfAdjoint d) (hBlock : blockClock B C d s)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) {δ : ℝ} (hδ : 0 ≤ δ)
    {u : ℝ → x.H.E} (hu : Continuous u)
    (hFourier : ∀ a : CircleDate, circleFourierMiss r (labCircleProfileMap P one_pos hu a) ≤ δ)
    (hStock : ∀ a : CircleDate, circleStockMiss B.Q (labCircleProfileMap P one_pos hu a) ≤ δ)
    (a b : CircleDate) :
    ‖circleWait d hd (b - a) (liftPacket B C s a (fun θ => P.U θ a (u θ))) -
        liftPacket B C s b (fun θ => P.U θ b (u θ))‖ ≤ 80 * ‖labCirclePotentialMap C‖ * δ := by
  have h := labCircle_liftPacket_signed_of_stock P one_pos s hu hFourier
    B d hBlock hd hStock a b a.property b.property
  rw [inv_one, one_mul] at h
  refine h.trans ?_
  have hw' : 0 < C.weight r := lt_of_lt_of_le (by norm_num) hw
  rw [div_le_iff₀ hw']
  calc
    _ ≤ 8 * ‖labCirclePotentialMap C‖ * δ * 5 :=
      mul_le_mul_of_nonneg_left (circleDate_sub_abs_le a b) (by positivity)
    _ = (80 * ‖labCirclePotentialMap C‖ * δ) * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

private theorem op_apply_norm_le {R : Op x.H} (hR : ‖R‖ ≤ 1) (v : x.H.E) :
    ‖R v‖ ≤ ‖v‖ :=
  (R.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hR)

private def entranceDate : CircleDate := ⟨-1, by norm_num [CircleDate]⟩

private theorem circlePreWait_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (d : Op x.H) (hd : IsSelfAdjoint d) (hBlock : blockClock B C d s)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) {δ : ℝ} (hδ : 0 ≤ δ) (v u : x.H.E)
    (hFourier : ∀ a : CircleDate, circleFourierMiss r (circlePreProfile P v a) ≤ δ)
    (hStock : ∀ a : CircleDate, circleStockMiss B.Q (circlePreProfile P v a) ≤ δ)
    (a : CircleDate) :
    ‖circleWait d hd (a + 1) u - circlePreLift P B s a v‖ ≤
      ‖u - startClock B C s v‖ + 80 * ‖labCirclePotentialMap C‖ * δ := by
  have h := circleWait_lift_le P B s d hd hBlock hw hδ (u := fun _ => v)
    continuous_const hFourier hStock entranceDate a
  change ‖circleWait d hd ((a : ℝ) - (-1)) (circlePreLift P B s (-1) v) -
    circlePreLift P B s a v‖ ≤ _ at h
  have hInit : circlePreLift P B s (-1) v = startClock B C s v :=
    labCircle_liftPacket_initial P one_pos B s v
  rw [sub_neg_eq_add, hInit] at h
  let W := circleWait d hd ((a : ℝ) + 1)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W (startClock B C s v)) _).trans (by
    rw [← map_sub W, W.norm_map]
    exact add_le_add le_rfl h)

/-- The pair of defects for the incoming and reached stock profiles pays for
the intervening actual opening on the same uncompressed columns. -/
theorem circle_opening_column_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) {δ : ℝ} (v : x.H.E)
    (R : Op x.H) (hR : ‖R‖ ≤ 1) (t : CircleDate)
    {K : Hilbert} (E : Iso K x.H) (V : Frequency r → Iso K x.H)
    (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    (hComm : ∀ k, Commute R (labUncompressedColumn E V k))
    (hColumn : ∀ k z, B.V s k z = labUncompressedColumn E V k (B.Q z))
    (hPre : circleStockMiss B.Q (circlePreProfile P v t) ≤ δ)
    (hPost : circleStockMiss B.Q (circlePostProfile P v R t t) ≤ δ) :
    ‖R (circlePreLift P B s t v) - circlePostLift P B s t t R v‖ ≤ 16 * δ := by
  have hw' : 0 < C.weight r := lt_of_lt_of_le (by norm_num) hw
  have hOpen (θ : ℝ) : P.U θ t (circleOpenedSeed P t R v θ) = R (P.U θ t v) :=
    (P.U θ t).apply_symm_apply _
  have h := labCircleLiftPacket_opening_le P one_pos t continuous_const
    (circleOpenedSeed_continuous P t R v) R hOpen B s hw' E V hV hComm hColumn
  refine h.trans ?_
  have hRate : 4 / C.weight r ≤ (8 : ℝ) := by rw [div_le_iff₀ hw']; linarith
  have hDef : ‖R‖ * circleStockMiss B.Q (circlePreProfile P v t) +
      circleStockMiss B.Q (circlePostProfile P v R t t) ≤ 2 * δ := by
    rw [two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hR).trans hPre) hPost
  exact (mul_le_mul hRate hDef (by positivity) (by norm_num)).trans_eq (by ring)

theorem circle_pre_column_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (d : Op x.H) (hd : IsSelfAdjoint d) (hBlock : blockClock B C d s)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) {δ : ℝ} (hδ : 0 ≤ δ) (v u : x.H.E)
    (hFourier : ∀ a : CircleDate, circleFourierMiss r (circlePreProfile P v a) ≤ δ)
    (hStock : ∀ a : CircleDate, circleStockMiss B.Q (circlePreProfile P v a) ≤ δ) (a : CircleDate) :
    ‖circleWait d hd (a + 1) u - circlePreLift P B s a v‖ ≤
      ‖u - startClock B C s v‖ + circleColumnRate C * δ := by
  refine (circlePreWait_le P B s d hd hBlock hw hδ v u hFourier hStock a).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by
    unfold circleColumnRate
    linarith only [norm_nonneg (labCirclePotentialMap C)]) hδ)

theorem circle_post_column_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (d : Op x.H) (hd : IsSelfAdjoint d) (hBlock : blockClock B C d s)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) {δ : ℝ} (hδ : 0 ≤ δ) (v u : x.H.E)
    (R : Op x.H) (hR : ‖R‖ ≤ 1) (t a : CircleDate)
    {K : Hilbert} (E : Iso K x.H) (V : Frequency r → Iso K x.H)
    (hV : OrthogonalFamily ℂ (fun _ => K.E) V)
    (hComm : ∀ k, Commute R (labUncompressedColumn E V k))
    (hColumn : ∀ k z, B.V s k z = labUncompressedColumn E V k (B.Q z))
    (hPreF : ∀ a : CircleDate, circleFourierMiss r (circlePreProfile P v a) ≤ δ)
    (hPreS : ∀ a : CircleDate, circleStockMiss B.Q (circlePreProfile P v a) ≤ δ)
    (hPostF : ∀ a : CircleDate, circleFourierMiss r (circlePostProfile P v R t a) ≤ δ)
    (hPostS : ∀ a : CircleDate, circleStockMiss B.Q (circlePostProfile P v R t a) ≤ δ) :
    ‖circleWait d hd (a - t) (R (circleWait d hd (t + 1) u)) - circlePostLift P B s t a R v‖ ≤
      ‖u - startClock B C s v‖ + circleColumnRate C * δ := by
  let W := circleWait d hd ((a : ℝ) - t)
  let p := circlePreLift P B s t v
  let q := circlePostLift P B s t t R v
  let z := circlePostLift P B s t a R v
  let v₀ := circleWait d hd ((t : ℝ) + 1) u
  have hp := circlePreWait_le P B s d hd hBlock hw hδ v u hPreF hPreS t
  have hq := circle_opening_column_le P B s hw v R hR t E V hV hComm hColumn (hPreS t) (hPostS t)
  have hz := circleWait_lift_le P B s d hd hBlock hw hδ
    (circleOpenedSeed_continuous P t R v) hPostF hPostS t a
  change ‖W (R v₀) - z‖ ≤ _
  calc
    _ ≤ ‖W (R v₀) - W (R p)‖ + ‖W (R p) - z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖v₀ - p‖ + (‖R p - q‖ + ‖W q - z‖) := by
      have h₁ : ‖W (R v₀) - W (R p)‖ ≤ ‖v₀ - p‖ := by
        rw [← map_sub W, W.norm_map, ← map_sub R]
        exact op_apply_norm_le hR _
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (W (R p)) (W q) z
      rw [← map_sub W, W.norm_map] at h₂
      exact add_le_add h₁ h₂
    _ ≤ _ := by
      refine (add_le_add hp (add_le_add hq hz)).trans_eq ?_
      unfold circleColumnRate
      ring

theorem circlePreLift_norm_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) (a : CircleDate) (v : x.H.E) :
    ‖circlePreLift P B s a v‖ ≤ 2 * ‖v‖ := by
  have hw' : 0 < C.weight r := lt_of_lt_of_le (by norm_num) hw
  refine (labCircleLiftPacket_norm_le P one_pos a continuous_const (norm_nonneg v)
    (fun _ _ => le_rfl) B s hw').trans ?_
  rw [div_le_iff₀ hw']
  calc
    ‖v‖ = (2 * ‖v‖) * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem circlePostLift_norm_le (P : Trajectory C) (B : DialBank x r) (s : Preset)
    (hw : (1 / 2 : ℝ) ≤ C.weight r) (t a : CircleDate) (R : Op x.H) (hR : ‖R‖ ≤ 1) (v : x.H.E) :
    ‖circlePostLift P B s t a R v‖ ≤ 2 * ‖v‖ := by
  have hw' : 0 < C.weight r := lt_of_lt_of_le (by norm_num) hw
  have hSeed (θ : ℝ) : ‖circleOpenedSeed P t R v θ‖ ≤ ‖v‖ := by
    rw [circleOpenedSeed, (P.U θ t).symm.norm_map]
    exact (op_apply_norm_le hR _).trans_eq ((P.U θ t).norm_map _)
  refine (labCircleLiftPacket_norm_le P one_pos a (circleOpenedSeed_continuous P t R v)
    (norm_nonneg v) (fun θ _ => hSeed θ) B s hw').trans ?_
  rw [div_le_iff₀ hw']
  calc
    ‖v‖ = (2 * ‖v‖) * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end QG.Scalar.Measurements.Laboratory
