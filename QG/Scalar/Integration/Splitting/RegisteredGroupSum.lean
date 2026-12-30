import QG.Scalar.Integration.Splitting.RegisteredGroupUncut
import QG.Scalar.Integration.Splitting.RegisteredGroupCount

/-! The guarded dated-shell actions pass to the fixed-count colour row. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private groupFamilies_limit from QG.Scalar.Integration.Splitting.RegisteredGroupCount

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem groupRow_action {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert}
    (hB : ∀ i, NewtonColourMask c (B i)) (h : NewtonColourAt w U B keep K)
    (n : ℕ) (out : Bool)
    (hMask : ∀ i, FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (B i))
    (hShell : ∀ D ≥ (0 : ℝ), ∀ i,
      FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
        (w.datedShell completedSectors (U D) i * ColourSeries.groupInput c)) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (K n * ColourSeries.groupInput c) := by
  refine groupRow_uncut hB h n out ?_
  intro D hD P
  let E : Spectrum completedHilbert := (base c).F.number
  let Q : Op completedHilbert := E.P (Iic (n : ℝ))
  let M : Op completedHilbert := E.P (Iic 4)
  let G := ColourSeries.groupInput c
  let S := w.datedShell completedSectors (U D)
  have hCount : Commute Q M := by
    change E.P (Iic (n : ℝ)) * E.P (Iic (4 : ℝ)) =
      E.P (Iic (4 : ℝ)) * E.P (Iic (n : ℝ))
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic,
      ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_comm]
  have hQG : Commute Q G := (Commute.one_right Q).sub_right hCount
  have hBG (i : ℕ) : Commute (B i) G :=
    (Commute.one_right (B i)).sub_right ((hB i).number (measurableSet_Iic (a := (4 : ℝ))))
  have hQ : FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) Q :=
    groupFamilies_number (base c) n out
  have hSum : HasSum (fun i => if keep i then B i * S i * B i * Q else 0) (P * K n * P) :=
    h.window D hD n
  refine groupFamilies_limit (hSum.mul_right G) fun s =>
    FieldAction.sum s _ fun i _ => ?_
  by_cases hi : keep i
  · rw [ite_eq_left hi]
    have hMove : (B i * S i * B i * Q) * G = B i * (S i * G) * B i * Q := by
      calc
        _ = B i * S i * (B i * (Q * G)) := by simp only [mul_assoc]
        _ = _ := by
          rw [hQG.eq, ← mul_assoc (B i) G, (hBG i).eq]
          simp only [mul_assoc]
    rw [hMove]
    exact (((hMask i).mul (hShell D hD i)).mul (hMask i)).mul hQ
  · rw [ite_eq_right hi, zero_mul]
    intro u _
    change (fun _ : ℝ => (0 : completedHilbert.E)) ∈ _
    exact (fieldClose out (groupFamilies (base c))).zero_mem

end QG.Scalar.Integration.RegisteredSplitting
