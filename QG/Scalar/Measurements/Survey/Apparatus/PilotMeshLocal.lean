import QG.Scalar.Measurements.Survey.Apparatus.PilotAutonomousDuhamel
import QG.Scalar.Measurements.Survey.Apparatus.PilotArmSubinterval

/-! Direct comparison on one mesh interval at the original physical times. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Canonical.Stations QG.Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

private theorem pilotNorm_integral_bound {s t C : ℝ} (hst : s ≤ t)
    {f : ℝ → x.H.E} (hf : IntervalIntegrable f volume s t)
    (hb : ∀ r ∈ Icc s t, ‖f r‖ ≤ C) :
    ‖∫ r in s..t, f r‖ ≤ C * (t - s) := by
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  have h := intervalIntegral.integral_mono_on hst hf.norm intervalIntegrable_const hb
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

private theorem pilotNorm_schrödinger_factor (v : x.H.E) :
    ‖(-Complex.I/(c.hbar : ℂ)) • v‖ = ‖v‖ / c.hbar := by
  rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg c.quantum.le]
  ring

/-- The normalized statement of one frozen Hamiltonian's Duhamel law. -/
def PilotFrozenDuhamel (V : Op x.H) (B : Spectrum x.H) : Prop :=
  ∀ t v, let U := QG.Oscillator.waitUnitary c.hbar B
    U t v = x.wait t v + (-Complex.I/c.hbar) •
      (∫ r in 0..t, x.wait (t-r) (V (U r v)))

theorem pilotFrozenDuhamel_exists (V : Op x.H) (hV : 0 ≤ V) :
    ∃ B : Spectrum x.H, B.nonnegative ∧
      (∀ v w, Graph B.operator v w ↔ Graph x.D.energy.operator v (w - V v)) ∧
      PilotFrozenDuhamel V B := by
  obtain ⟨B, hB, hGraph, hEq⟩ := pilotAutonomous_duhamel x.D.energy x.D.positive V hV
  refine ⟨B, hB, hGraph, fun t v => ?_⟩
  simpa only [pilotWait_eq] using hEq c.hbar c.quantum t v

set_option maxHeartbeats 2000000 in
private theorem pilotFrozen_shifted {V : Op x.H} {B : Spectrum x.H}
    (h : PilotFrozenDuhamel V B) (s t : ℝ) (v : x.H.E) :
    let U := QG.Oscillator.waitUnitary c.hbar B
    let f := fun r => x.wait (t-r) (V (U (r-s) v))
    IntervalIntegrable f volume s t ∧
      U (t-s) v = x.wait (t-s) v + (-Complex.I/c.hbar) • (∫ r in s..t, f r) := by
  let U := QG.Oscillator.waitUnitary c.hbar B
  let f (r : ℝ) := x.wait (t-r) (V (U (r-s) v))
  have hu : Continuous (fun r : ℝ => U (r-s) v) :=
    (pilotSpectralWait_joint B c.hbar).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hf : Continuous f := by
    have hc := (pilotSpectralWait_joint x.D.energy c.hbar).comp
      ((continuous_const (y := t) |>.sub continuous_id).prodMk (V.continuous.comp hu))
    exact hc.congr fun r => (pilotWait_eq _ _).symm
  have hComp (r : ℝ) : f (r+s) = x.wait (t-s-r) (V (U r v)) := by
    dsimp only [f]
    rw [add_sub_cancel_right, show t-(r+s) = t-s-r by ring]
  have hInt := intervalIntegral.integral_comp_add_right (a := 0) (b := t-s) f s
  simp_rw [hComp, zero_add, sub_add_cancel] at hInt
  refine ⟨hf.intervalIntegrable s t, ?_⟩
  change U (t-s) v = x.wait (t-s) v + (-Complex.I/c.hbar) • (∫ r in s..t, f r)
  rw [← hInt]
  exact h (t-s) v

/-- The local defect of freezing the force includes its oscillation and
one extra interval length. No graph regularity of the force is used. -/
theorem pilotArm_frozen_error (a : Arm w L) (j : Fin a.P) {s t M δ ε : ℝ}
    (hs : s ∈ Icc (L*a.start) (L*a.stop)) (ht : t ∈ Icc (L*a.start) (L*a.stop))
    (hst : s ≤ t) (hδ : t-s ≤ δ) (hM : 0 ≤ M) (_hε : 0 ≤ ε)
    (hBound : ∀ r ∈ Icc s t, ‖a.H j r‖ ≤ M)
    (hOsc : ∀ r ∈ Icc s t, ‖a.H j r - a.H j s‖ ≤ ε)
    {B : Spectrum x.H} (hFrozen : PilotFrozenDuhamel (a.H j s) B) (v : x.H.E) :
    let U := QG.Oscillator.waitUnitary c.hbar B
    ‖a.U j t v - U (t-s) (a.U j s v)‖ ≤
      (‖v‖ * (ε + 2*M^2*δ/c.hbar) / c.hbar) * (t-s) := by
  let U := QG.Oscillator.waitUnitary c.hbar B
  let V := a.H j s
  let z := a.U j s v
  have hz : ‖z‖ = ‖v‖ := (a.U j s).norm_map v
  have hV : ‖V‖ ≤ M := hBound s ⟨le_rfl, hst⟩
  have hDates (r : ℝ) (hr : r ∈ Icc s t) : r ∈ Icc (L*a.start) (L*a.stop) :=
    ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hnear (r : ℝ) (hr : r ∈ Icc s t) :
      ‖a.U j r v - U (r-s) z‖ ≤ 2*M*‖v‖*(r-s)/c.hbar := by
    obtain ⟨hI, hEq⟩ := pilotArm_subinterval a j hs (hDates r hr) v
    obtain ⟨hI', hEq'⟩ := pilotFrozen_shifted hFrozen s r z
    let f (u : ℝ) := x.wait (r-u) (a.H j u (a.U j u v))
    let g (u : ℝ) := x.wait (r-u) (V (U (u-s) z))
    change a.U j r v = x.wait (r-s) z + _ • (∫ u in s..r, f u) at hEq
    change U (r-s) z = x.wait (r-s) z + _ • (∫ u in s..r, g u) at hEq'
    have hf (u : ℝ) (hu : u ∈ Icc s r) : ‖f u‖ ≤ M*‖v‖ := by
      dsimp only [f]
      rw [(x.wait _).norm_map]
      exact ((a.H j u).le_opNorm _).trans (by rw [(a.U j u).norm_map]; gcongr; exact hBound _ ⟨hu.1, hu.2.trans hr.2⟩)
    have hg (u : ℝ) (_ : u ∈ Icc s r) : ‖g u‖ ≤ M*‖v‖ := by
      dsimp only [g]
      rw [(x.wait _).norm_map]
      exact (V.le_opNorm _).trans (by rw [(U _).norm_map, hz]; gcongr)
    rw [hEq, hEq', add_sub_add_left_eq_sub, ← smul_sub, pilotNorm_schrödinger_factor]
    apply (div_le_div_iff_of_pos_right c.quantum).2
    exact (norm_sub_le _ _).trans ((add_le_add
      (pilotNorm_integral_bound hr.1 hI hf) (pilotNorm_integral_bound hr.1 hI' hg)).trans_eq (by ring))
  obtain ⟨hI, hEq⟩ := pilotArm_subinterval a j hs ht v
  obtain ⟨hI', hEq'⟩ := pilotFrozen_shifted hFrozen s t z
  let f (r : ℝ) := x.wait (t-r) (a.H j r (a.U j r v))
  let g (r : ℝ) := x.wait (t-r) (V (U (r-s) z))
  change a.U j t v = x.wait (t-s) z + _ • (∫ r in s..t, f r) at hEq
  change U (t-s) z = x.wait (t-s) z + _ • (∫ r in s..t, g r) at hEq'
  have hf (r : ℝ) (hr : r ∈ Icc s t) : ‖f r-g r‖ ≤ ‖v‖ * (ε+2*M^2*δ/c.hbar) := by
    dsimp only [f, g]
    rw [← map_sub, (x.wait _).norm_map]
    have hSplit : a.H j r (a.U j r v) - V (U (r-s) z) =
        (a.H j r - V) (a.U j r v) + V (a.U j r v - U (r-s) z) := by
      rw [sub_apply, map_sub]
      abel
    rw [hSplit]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ ε*‖v‖ + M*(2*M*‖v‖*(r-s)/c.hbar) := by
        refine add_le_add ?_ ?_
        · refine ((a.H j r - V).le_opNorm _).trans ?_
          rw [(a.U j r).norm_map]
          exact mul_le_mul_of_nonneg_right (hOsc r hr) (norm_nonneg _)
        · exact (V.le_opNorm _).trans
            (mul_le_mul hV (hnear r hr) (norm_nonneg _) hM)
      _ ≤ ε*‖v‖ + M*(2*M*‖v‖*δ/c.hbar) := by
        have hWidth : r-s ≤ δ := (sub_le_sub_right hr.2 s).trans hδ
        have hProduct := mul_le_mul_of_nonneg_left hWidth
          (show 0 ≤ 2*M*‖v‖ by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right c.quantum).2 hProduct) hM) _
      _ = _ := by ring
  change ‖a.U j t v - U (t-s) z‖ ≤ _
  rw [hEq, hEq', add_sub_add_left_eq_sub, ← smul_sub, ← intervalIntegral.integral_sub hI hI',
    pilotNorm_schrödinger_factor]
  exact ((div_le_div_iff_of_pos_right c.quantum).2
    (pilotNorm_integral_bound hst (hI.sub hI') hf)).trans_eq (by ring)

end QG.Scalar.Laboratory.NativePilotAdmission
