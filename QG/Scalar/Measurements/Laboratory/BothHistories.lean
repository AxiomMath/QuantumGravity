import QG.Scalar.Measurements.Laboratory.MeasuredHistory
import QG.Scalar.Laboratory.Controls.CarrierProperClocks
import QG.Scalar.Laboratory.Controls.LabReachedTrialComparison

/-! Apply the fixed-frame estimates to each of the two selected signed
flights. Both closed histories include the marked opening. -/

noncomputable section

open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.AppliedStress

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {R : Smoothing} {B C d S ε t : ℝ}

private theorem rows_of_flight (hRows : SplitSupply x R B)
    (hB : 0 ≤ B) (hC : B ≤ C) {a b : ℝ} (hab : a ≤ b)
    (hd : 0 < d) {Z : Development} {I : Set ℝ} {q : Four}
    (hDates : MapsTo (fun u : ℝ => (S*c.length)⁻¹*u) (Icc a b) I)
    (hSlab : Canonical.Lab.GlobalSlab c Z I S C ε)
    (hFlight : Canonical.Lab.Flight c Z I q) (hε : ε ≤ 3/16) :
    Nonempty (MeasuredRows x R C d (Icc a b) (fun p => Z.1 ((S*c.length)⁻¹ • p))) := by
  have h := hRows d hd a b hab (fun p => Z.1 ((S*c.length)⁻¹ • p))
  apply Nonempty.map (fun D => MeasuredRows.increase D hB hC)
  apply h
  · intro i j p hp
    have hz : ContinuousAt (fun z : Four => Z.1 z i j) ((S*c.length)⁻¹ • p) :=
      (hFlight.metric _ (hDates hp) i j 0).continuousAt
    exact (hz.comp (f := fun p : Four => (S*c.length)⁻¹ • p) (by fun_prop)).continuousWithinAt
  · intro p hp
    obtain ⟨_, _, hDef, _, _, _, hNear, _⟩ := hSlab ((S*c.length)⁻¹ • p) (hDates hp)
    exact ⟨hDef, fun i j => (hNear i j).1.trans hε⟩

/-- Only the start, allowed marginal, actual field passage and last
date of a programme enter the two histories. -/
def mainShot {w : Field x} {ι : Type} [Fintype ι] (T : Installation w ι)
    (s : Program) (S : ℝ) (n : ℕ) (t : ℝ) : Canonical.Timing.TrialShot x :=
  ⟨Register ScalarModel.Lab.Letter, allowed, T.install s, t,
    terminal s S n .second + window S n, (T.openAt s t).localOutput⟩

/-- Reduce both comparisons to the same price estimate on the actual
physical field. `mainShot` gives `LabStressOnCarrierPair` definitionally.
The extra proper-clock waits are signed and need no extension of the
operational interval. -/
theorem bothHistories (shot : Canonical.Timing.TrialShot x)
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hRows : SplitSupply x R B) (hB : 0 ≤ B) (hC : B ≤ C)
    {m n : ℕ} {K P Q : ℝ} (hCost : PriceTransport x m K)
    (hS : 0 < S) (hn : 0 < n) (ht : cell S n ≤ t + S ∧ t ≤ 3*S)
    (hε : S^(-1+ε) ≤ 3/16)
    (hWidth : 2 ≤ cell S n*c.length/1000) (hW : 0 ≤ K * P)
    (hPrice : (cell S n)^2 * stressEnvelope c (cell S n) C (K * P) ≤ S^(-1+ε))
    {u v : CarrierData} {Z Z' : ℝ → Development}
    (hPair : Canonical.CarrierEstimates c S Q C ε (t/S) u v Z Z')
    (hPaid : shot.stop ≤ 4*S ∧
      (∀ a ∈ Icc (-S) t, ∃ σ, Reduced (waitMap x ((a+S)*c.length)) shot.start σ ∧
        statePrice x m σ ≤ ENNReal.ofReal (P^2)) ∧
      ∀ input ∈ shot.admitted, ∀ a ∈ Icc t shot.stop, ∃ σ,
        Reduced (shot.field (a-t)) input σ ∧ statePrice x m σ ≤ ENNReal.ofReal (P^2)) :
    QG.Scalar.Laboratory.LabStressOnTrialPair R n S C ε t shot Z Z' := by
  obtain ⟨_, _, _, _, _, hSlabs⟩ := hPair.2.2
  have hClocks := QG.Scalar.Laboratory.carrier_proper_clocks R hS hn ht.1 ht.2 (hε.trans (by norm_num)) hPair
    (fun θ p hp => by
      obtain ⟨_, _, first, _, _⟩ := (hSlabs θ).2.2.2.1
      exact (first.metric p hp 0 0 0).continuousAt.continuousWithinAt)
    (fun θ p hp => by
      obtain ⟨_, _, _, second, _⟩ := (hSlabs θ).2.2.2.1
      exact (second.metric p hp 0 0 0).continuousAt.continuousWithinAt)
  intro θ
  obtain ⟨before, _, after, ⟨_, _, first, second, _⟩, _⟩ := hSlabs θ
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hb : 0 < S*c.length := mul_pos hS hl
  have hd : 0 < cell S n*c.length := by linarith
  have hLo : -(S*c.length) ≤ t*c.length := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [ht.1, pos_of_mul_pos_left hd hl.le]) hl.le
  have hHi : t*c.length ≤ 3*(S*c.length) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.2 hl.le
  have hBefore : MapsTo (fun a : ℝ => (S*c.length)⁻¹*a) (Icc (-(S*c.length)) (t*c.length))
      (Icc (-2 : ℝ) 5) := by
    intro a ha
    change -2 ≤ (S*c.length)⁻¹*a ∧ (S*c.length)⁻¹*a ≤ 5
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hb).mpr (by linarith [ha.1]), (div_le_iff₀ hb).mpr (by linarith [ha.2])⟩
  have hAfter : MapsTo (fun a : ℝ => (S*c.length)⁻¹*a) (Icc (t*c.length) (4*(S*c.length)))
      (Icc (t/S) 5) := by
    intro a ha
    change t/S ≤ (S*c.length)⁻¹*a ∧ (S*c.length)⁻¹*a ≤ 5
    rw [inv_mul_eq_div]
    have he : t/S*(S*c.length) = t*c.length := by field_simp
    exact ⟨(le_div_iff₀ hb).mpr (he ▸ ha.1), (div_le_iff₀ hb).mpr (by linarith [ha.2])⟩
  obtain ⟨D⟩ := rows_of_flight hRows hB hC hLo hd hBefore before first hε
  obtain ⟨E⟩ := rows_of_flight hRows hB hC (by linarith) hd hAfter after second hε
  obtain ⟨A, hA, hFirst⟩ := measuredHistory D (fun p hp => ((hClocks θ).1 p hp).some)
    hOrders F hF hCost (hB.trans hC) hWidth hW hPrice
  obtain ⟨A', hA', hSecond⟩ := measuredHistory E (fun p hp => ((hClocks θ).2 p hp).some)
    hOrders F hF hCost (hB.trans hC) hWidth hW hPrice
  refine ⟨A, A', hA, hA', ?_, ?_⟩
  · intro a ha
    obtain ⟨σ, hσ, hPaid⟩ := hPaid.2.1 a ha
    have hDate : a*c.length ∈ Icc (-(S*c.length)) (t*c.length) :=
      ⟨by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right ha.1 hl.le,
        mul_le_mul_of_nonneg_right ha.2 hl.le⟩
    exact ⟨σ, hσ, hDate, hFirst a hDate σ hPaid⟩
  · intro input hInput a ha
    obtain ⟨σ, hσ, hCost⟩ := hPaid.2.2 input hInput a ha
    have hDate : a*c.length ∈ Icc (t*c.length) (4*(S*c.length)) :=
      ⟨mul_le_mul_of_nonneg_right ha.1 hl.le,
        by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha.2.trans hPaid.1) hl.le⟩
    exact ⟨σ, hσ, hDate, hSecond a hDate σ hCost⟩

end QG.Scalar.Measurements.Laboratory
