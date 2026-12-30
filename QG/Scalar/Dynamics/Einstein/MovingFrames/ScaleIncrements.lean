import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleAlgebra

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Subtracting the identity from the ordered product retains the
probe weight of the individual increments. -/
theorem response_scale_increments {H : Hilbert} (E : Spectrum H) (s : ResponseScale)
    (a : TestsAtMarks) (A : History × Label → ℕ → ℝ → Op H)
    (h : ∀ p ∈ a, ScaleJet E s s.R s.probe s.probe (A p) (A p)) :
    let B (n : ℕ) (t : ℝ) : Op H := (a.map fun p => 1 + A p n t).prod - 1
    ScaleJet E s s.R s.probe s.probe B B := by
  have hRate : ∀ᶠ n in atTop, 0 ≤ s.R n :=
    s.band.mono fun _ hn => zero_le_one.trans hn.1
  have hProbe : ∀ᶠ n in atTop, 0 ≤ s.probe n :=
    s.probe_bounds.mono fun _ hn => hn.1
  have hSq : s.probe * s.probe ≤ᶠ[atTop] s.probe :=
    s.probe_bounds.mono fun _ hn => mul_le_of_le_one_right hn.1 hn.2
  induction a with
  | nil =>
    simp only [List.map_nil, List.prod_nil, sub_self]
    apply ScaleJet.constant hRate hProbe
    intro q u v hq
    have hPrice : ∀ᶠ n in atTop, 0 ≤ (s.probe * q) n := by
      filter_upwards [hProbe, hq.actual.1] with n hn hqn
      exact mul_nonneg hn hqn
    simpa only [zero_apply] using ScalePair.same (ScaleColumn.zero E s hPrice)
  | cons p l ih =>
    let J (n : ℕ) (t : ℝ) : Op H := (l.map fun q => 1 + A q n t).prod - 1
    have hJ : ScaleJet E s s.R s.probe s.probe J J :=
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hI := h p List.mem_cons_self
    have hRestored : ScaleJet E s s.R 1 s.probe
        (fun n t => 1 + A p n t) (fun n t => 1 + A p n t) := by
      apply ScaleJet.restore (q := fun _ => 1) (.of_forall fun _ => norm_one.le)
      simpa only [one_smul, add_sub_cancel_left] using hI
    have hProduct : ScaleJet E s s.R s.probe s.probe
        (fun n t => (1 + A p n t) * J n t) (fun n t => (1 + A p n t) * J n t) := by
      simpa only [one_mul] using hRestored.mul hJ hSq (by rw [one_mul]) hSq
    have hOrdered (n : ℕ) (t : ℝ) :
        A p n t + (1 + A p n t) * J n t =
          ((p :: l).map fun q => 1 + A q n t).prod - 1 := by
      simp only [J, List.map_cons, List.prod_cons, mul_sub, mul_one]
      abel
    exact (hI.add hProduct).congr (.of_forall fun n => funext (hOrdered n))
      (.of_forall fun n => funext (hOrdered n))

end QG.Scalar.Fields
