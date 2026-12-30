import QG.Scalar.Laboratory.Communication.Offers.LinkReadout
import QG.Scalar.Laboratory.Controls.LabHoldingCut

/-! Privacy on the full installed read ball from the dated columns at
the physical holding station. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Witness Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}
variable (E : Equipment w S n) (install : Program → State x.H)

local notation "App" => E.apparatus install

include E in
/-- The entire read ball is disjoint from the support ball of the
quarter-chain holding rails. -/
theorem holdingRails_disjoint (s : Program) (hLong : s.trial = .long) :
    Disjoint (Metric.ball (c.length • readPoint s S) (cell S n * c.length))
      (Metric.ball ((((n / 4 : ℕ) : ℝ) * link S n * c.length) • axis 2)
        (0.4 * (c.length * cell S n))) := by
  let i : Fin (n + 1) := ⟨n / 4, by omega⟩
  have hne : (Sum.inl (Fin.last n) : StageCenter n) ≠ Sum.inl i := by
    intro h
    have hVal := congrArg Fin.val (Sum.inl.inj h)
    change n = n / 4 at hVal
    have hn := E.hn
    omega
  have hGap := StageLayout.center_separated E.hn c S E.hd hne
  have hRead : StageLayout.center c S (.inl (Fin.last n)) = c.length • readPoint s S := by
    rw [StageLayout.center_last E.positive]
    simp [readPoint, hLong]
  have hHolding : StageLayout.center c S (.inl i) =
      (((n / 4 : ℕ) : ℝ) * link S n * c.length) • axis 2 := by
    simp only [StageLayout.center, gridPoint, smul_smul, i]
    rw [mul_comm c.length]
  apply Metric.ball_disjoint_ball
  rw [← hRead, ← hHolding]
  exact le_trans (by rw [mul_comm (cell S n)]; linarith only [E.hd]) hGap

/-- The hypothesis for the unreached branch of `terminalTest` follows
from the physical quarter-chain comparison at the same read date. -/
theorem holdingPrivacy_of_dated_columns (s : Program) (hLong : s.trial = .long)
    (t a δ : ℝ) (σ : State x.H)
    (h : E.StationColumnComparison install s t a δ (n / 4) σ) :
    RestrictedPrivacy (((App).openAt s t).localOutput (a - t))
      (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) δ allowed := by
  obtain ⟨P, V, hP, hBlank, hWait, hError⟩ := h
  have hLocated := (E.addressed install).2.1 (n / 4) (by omega)
  refine QG.Scalar.Laboratory.labOpening_dated_privacy_of_holding_rails (App).modes ((App).openAt s t) s S n (a - t) δ
    ((App).station (n / 4)) (E.station_live install _) hP σ hBlank (E.addressed install).1
    ?_ (E.holdingRails_disjoint s hLong) V hWait hError
  rintro _ ⟨⟨b, k⟩, rfl⟩
  exact (hLocated.2 b k).1

end QG.Scalar.Measurements.Laboratory.Equipment
