import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardBand
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

/-! The centered hard packet can vary over its entire support without
triggering any copy-false row or price cut when the filling and marker
clear the displayed margins. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open private bandSum_append num_append momentum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

variable {c : Constants} {b : Radius} {p : Body.Calibration b}

set_option maxHeartbeats 450000 in
/-- The literal copy-false hard row admits the whole centered packet at
every allowed filling and marker. The error margins are additive in
momentum and in the hard total, and the price depends only on the filling. -/
theorem row_of_filling_and_hard {l : ℕ} {q : Space3} {y : Shell l} {k : Shell 8}
    {a t δ s α : ℝ} {U : Set ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (ht : 0 < t) (hs : 0 < s) (hs₂ : s ≤ 2) (hdil : |s - 1| ≤ 16 * δ / t)
    (hk : profile c t δ (s⁻¹ • k) ≠ 0)
    (hlo : a / 25 ≤ t / 8 - 4 * δ) (hhi : t / 8 + 4 * δ ≤ a / 3)
    (hY : ∀ i, frequency c (y i) ∈ Body.filling a ∧ frequency c (y i) ∉ Body.low a ∧
      frequency c (y i) ∉ Body.hardBand a ∧ ¬ Body.secondMarker a (frequency c (y i)))
    (hK : ∀ e ∈ Body.hardBand a, e ∉ Body.low a ∧ e ∉ Body.filling a ∧ ¬ Body.secondMarker a e)
    (hq : ‖q‖ ≤ a ^ (-7 / 8 : ℝ))
    (hcount : ((l + 8 : ℕ) : ℝ) + 3 ≤ a ^ 5)
    (hmom : ‖q + Body.momentum c y‖ + 8 * δ ≤ a ^ (1 / 16 : ℝ))
    (hprice : Body.charge p true (a * Body.energy c y) = α)
    (hround : |α - a| ≤ 8 * a ^ (3 / 4 : ℝ))
    (hclose : |t - α| + 32 * δ ≤ a ^ (1 / 10 : ℝ)) (hU : α ∈ U) :
    Body.row p c a false true q (Fin.append y k) (vacancyScalarSpin (l + 8)) ∧
      Body.price p c a true (Fin.append y k) = α ∧
      Body.price p c a true (Fin.append y k) ∈ U := by
  obtain ⟨hrad, htotal, hp⟩ := dilated_support hδ ht hs hs₂ hdil hk
  have hband (i : Fin 8) : frequency c (k i) ∈ Body.hardBand a := by
    have hr := abs_lt.mp (hrad i)
    exact ⟨by linarith only [hlo, hr.1], by linarith only [hhi, hr.2]⟩
  have hys0 (i : Fin l) : frequency c (y i) ∉ Body.low a := (hY i).2.1
  have hks0 (i : Fin 8) : frequency c (k i) ∉ Body.low a := (hK _ (hband i)).1
  have hys1 (i : Fin l) : frequency c (y i) ∉ Body.hardBand a := (hY i).2.2.1
  have hks1 (i : Fin 8) : frequency c (k i) ∉ Body.filling a := (hK _ (hband i)).2.1
  have hysec (i : Fin l) : ¬ Body.secondMarker a (frequency c (y i)) := (hY i).2.2.2
  have hksec (i : Fin 8) : ¬ Body.secondMarker a (frequency c (k i)) := (hK _ (hband i)).2.2
  have hl : Body.bandSum c (Fin.append y k) (Body.low a) = 0 := by
    rw [bandSum_append]
    simp [Body.bandSum, hys0, hks0]
  have hf : Body.bandSum c (Fin.append y k) (Body.filling a) = Body.energy c y := by
    rw [bandSum_append]
    simp [Body.bandSum, Body.energy, hks1, fun i => (hY i).1]
  have he : Body.bandSum c (Fin.append y k) (Body.hardBand a) = Body.energy c k := by
    rw [bandSum_append]
    simp [Body.bandSum, Body.energy, hys1, hband]
  have hd : Body.num c (Fin.append y k) (Body.hardBand a) = 8 := by
    rw [num_append]
    simp [Body.num, hys1, hband]
  have he0 : Body.num c (Fin.append y k) {e | Body.secondMarker a e} = 0 := by
    rw [num_append]
    simp [Body.num, hysec, hksec]
  have hF : Body.price p c a true (Fin.append y k) = α := by
    simpa [Body.price, hl, hf] using hprice
  have hP : ‖q + c.length • ∑ i, Fin.append y k i‖ ≤ a ^ (1 / 16 : ℝ) := by
    change ‖q + Body.momentum c (Fin.append y k)‖ ≤ a ^ (1 / 16 : ℝ)
    rw [momentum_append, ← add_assoc]
    have hkMom : ‖Body.momentum c k‖ ≤ 8 * δ := hp.le
    calc
      _ ≤ ‖q + Body.momentum c y‖ + ‖Body.momentum c k‖ :=
        norm_add_le (q + Body.momentum c y) (Body.momentum c k)
      _ ≤ ‖q + Body.momentum c y‖ + 8 * δ := add_le_add le_rfl hkMom
      _ ≤ _ := hmom
  have hD : |Body.energy c k - α| ≤ a ^ (1 / 10 : ℝ) := by
    rw [show Body.energy c k - α = (Body.energy c k - t) + (t - α) by ring]
    calc
      _ ≤ |Body.energy c k - t| + |t - α| := abs_add_le _ _
      _ ≤ 32 * δ + |t - α| := add_le_add htotal.le le_rfl
      _ ≤ _ := by rwa [add_comm]
  refine ⟨?_, hF, by rwa [hF]⟩
  unfold Body.row
  simp only [Bool.false_eq_true, ↓reduceIte, hl, he0, hd, he, hF, sub_zero,
    true_or, false_and, or_false, true_and]
  refine ⟨hq, hcount, hP, hround, ?_, div_nonneg ha.le (by norm_num), hD⟩
  intro i
  refine Fin.addCases (m := l) (n := 8) (fun j => ?_) (fun j => ?_) i
  · exact Or.inr (Or.inl (by simpa only [Fin.append_left] using (hY j).1))
  · exact Or.inr (Or.inr ⟨rfl, by simpa only [Fin.append_right] using hband j⟩)

end QG.Scalar.Records.SmoothOutgoingHard
