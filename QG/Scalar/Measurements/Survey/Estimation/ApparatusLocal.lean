import QG.Scalar.Measurements.Survey.Apparatus.PilotMeshLocal
import QG.Scalar.Integration.Operations.Admission

/-! Local comparison of the physical apparatus propagator with an autonomous
step of its bounded perturbation. -/

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.Stations QG.Recognition
open QG.Scalar.Integration (apparatus_free_add apparatus_free_zero)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {P : Apparatus x}

private theorem norm_integral_bound {K : Hilbert} {s t C : ℝ} (hst : s ≤ t)
    {f : ℝ → K.E} (hf : IntervalIntegrable f volume s t)
    (hb : ∀ r ∈ Icc s t, ‖f r‖ ≤ C) :
    ‖∫ r in s..t, f r‖ ≤ C * (t - s) := by
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans ?_
  have h := intervalIntegral.integral_mono_on hst hf.norm intervalIntegrable_const hb
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

private theorem norm_schrodinger_factor {K : Hilbert} (v : K.E) :
    ‖(-Complex.I/(c.hbar : ℂ)) • v‖ = ‖v‖ / c.hbar := by
  rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg c.quantum.le]
  ring

/-- The original apparatus propagation satisfies Duhamel between any two
physical dates in the prescribed interval. -/
private theorem apparatus_subinterval {V : ℝ → Op P.H} {U : ℝ → Unitary P.H P.H}
    {a b s t : ℝ} (evolved : Evolved P V a b U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (v : P.H.E) :
    let f := fun r => P.free (t-r) (V r (U r v))
    IntervalIntegrable f volume s t ∧
      U t v = P.free (t-s) (U s v) + (-Complex.I/c.hbar) • (∫ r in s..t, f r) := by
  let d := a
  let f₀ (r : ℝ) := P.free (d-r) (V r (U r v))
  let W := unitaryOp (P.free (t-d))
  obtain ⟨hsI, hsEq⟩ := evolved.2.2 s hs v
  obtain ⟨htI, htEq⟩ := evolved.2.2 t ht v
  change IntervalIntegrable f₀ volume d s at hsI
  change IntervalIntegrable f₀ volume d t at htI
  have hI : IntervalIntegrable f₀ volume s t := hsI.symm.trans htI
  have hAt (r : ℝ) : W (f₀ r) = P.free (t-r) (V r (U r v)) := by
    change P.free (t-d) (P.free (d-r) _) = _
    rw [apparatus_free_add, show t-d+(d-r) = t-r by ring]
  have hF : P.free (d-t) (U t v) = P.free (d-s) (U s v) +
      (-Complex.I/c.hbar) • ∫ r in s..t, f₀ r := by
    change P.free (d-t) (U t v) = v + _ • ∫ r in d..t, f₀ r at htEq
    change P.free (d-s) (U s v) = v + _ • ∫ r in d..s, f₀ r at hsEq
    rw [htEq, hsEq, ← intervalIntegral.integral_interval_sub_left htI hsI, smul_sub]
    abel
  have hMapped := congrArg W hF
  rw [map_add, map_smul, ← W.intervalIntegral_comp_comm hI] at hMapped
  simp only [hAt] at hMapped
  change P.free (t-d) (P.free (d-t) (U t v)) =
    P.free (t-d) (P.free (d-s) (U s v)) + _ at hMapped
  rw [apparatus_free_add, apparatus_free_add, show t-d+(d-t) = 0 by ring,
    show t-d+(d-s) = t-s by ring, apparatus_free_zero] at hMapped
  exact ⟨⟨by simpa only [MeasureTheory.IntegrableOn, Function.comp_def, hAt] using W.integrable_comp hI.1,
    by simpa only [MeasureTheory.IntegrableOn, Function.comp_def, hAt] using W.integrable_comp hI.2⟩, hMapped⟩

private theorem apparatusFree_apply {A : Spectrum P.H}
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t)) (t : ℝ) (v : P.H.E) :
    P.free t v = QG.Oscillator.waitUnitary c.hbar A t v :=
  (DFunLike.congr_fun (hFree t) v).symm

/-- Duhamel's law for the exact autonomous spectrum of one frozen drive. -/
def ApparatusFrozenDuhamel (P : Apparatus x) (V : Op P.H) (B : Spectrum P.H) : Prop :=
  ∀ t v, let U := QG.Oscillator.waitUnitary c.hbar B
    U t v = P.free t v + (-Complex.I / c.hbar) •
      (∫ r in 0..t, P.free (t - r) (V (U r v)))

theorem apparatusFrozenDuhamel_exists (A : Spectrum P.H) (hA : A.nonnegative)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    (V : Op P.H) (hV : 0 ≤ V) :
    ∃ B : Spectrum P.H, B.nonnegative ∧
      (∀ v w, Graph B.operator v w ↔ Graph A.operator v (w - V v)) ∧
      ApparatusFrozenDuhamel P V B := by
  obtain ⟨B, hB, hGraph, hEq⟩ := pilotAutonomous_duhamel A hA V hV
  exact ⟨B, hB, hGraph, fun t v => by simpa only [apparatusFree_apply hFree] using hEq c.hbar c.quantum t v⟩

set_option maxHeartbeats 2000000 in
private theorem apparatusFrozen_shifted {A B : Spectrum P.H} {V : Op P.H}
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    (h : ApparatusFrozenDuhamel P V B) (s t : ℝ) (v : P.H.E) :
    let U := QG.Oscillator.waitUnitary c.hbar B
    let f := fun r => P.free (t-r) (V (U (r-s) v))
    IntervalIntegrable f volume s t ∧
      U (t-s) v = P.free (t-s) v + (-Complex.I/c.hbar) • (∫ r in s..t, f r) := by
  let U := QG.Oscillator.waitUnitary c.hbar B
  let f (r : ℝ) := P.free (t-r) (V (U (r-s) v))
  have hu : Continuous (fun r : ℝ => U (r-s) v) :=
    (pilotSpectralWait_joint B c.hbar).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hf : Continuous f := by
    have hc := (pilotSpectralWait_joint A c.hbar).comp
      ((continuous_const (y := t) |>.sub continuous_id).prodMk (V.continuous.comp hu))
    exact hc.congr fun r => (apparatusFree_apply hFree _ _).symm
  have hComp (r : ℝ) : f (r+s) = P.free (t-s-r) (V (U r v)) := by
    dsimp only [f]
    rw [add_sub_cancel_right, show t-(r+s) = t-s-r by ring]
  have hInt := intervalIntegral.integral_comp_add_right (a := 0) (b := t-s) f s
  simp_rw [hComp, zero_add, sub_add_cancel] at hInt
  refine ⟨hf.intervalIntegrable s t, ?_⟩
  change U (t-s) v = P.free (t-s) v + (-Complex.I/c.hbar) • (∫ r in s..t, f r)
  rw [← hInt]
  exact h (t-s) v

/-- The local defect of freezing the force includes its oscillation and
one extra interval length. No graph regularity of the force is used. -/
theorem apparatus_frozen_error {A B : Spectrum P.H} {F : ℝ → Op P.H} {Φ : ℝ → Unitary P.H P.H}
    {a b s t M δ ε : ℝ} (evolved : Evolved P F a b Φ)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) (hδ : t-s ≤ δ) (hM : 0 ≤ M)
    (hBound : ∀ r ∈ Icc s t, ‖F r‖ ≤ M)
    (hOsc : ∀ r ∈ Icc s t, ‖F r - F s‖ ≤ ε)
    (hFrozen : ApparatusFrozenDuhamel P (F s) B) (v : P.H.E) :
    let U := QG.Oscillator.waitUnitary c.hbar B
    ‖Φ t v - U (t-s) (Φ s v)‖ ≤
      (‖v‖ * (ε + 2*M^2*δ/c.hbar) / c.hbar) * (t-s) := by
  let U := QG.Oscillator.waitUnitary c.hbar B
  let V := F s
  let z := Φ s v
  have hz : ‖z‖ = ‖v‖ := (Φ s).norm_map v
  have hV : ‖V‖ ≤ M := hBound s ⟨le_rfl, hst⟩
  have hDates (r : ℝ) (hr : r ∈ Icc s t) : r ∈ Icc a b :=
    ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hnear (r : ℝ) (hr : r ∈ Icc s t) :
      ‖Φ r v - U (r-s) z‖ ≤ 2*M*‖v‖*(r-s)/c.hbar := by
    obtain ⟨hI, hEq⟩ := apparatus_subinterval evolved hs (hDates r hr) v
    obtain ⟨hI', hEq'⟩ := apparatusFrozen_shifted hFree hFrozen s r z
    let f (u : ℝ) := P.free (r-u) (F u (Φ u v))
    let g (u : ℝ) := P.free (r-u) (V (U (u-s) z))
    change Φ r v = P.free (r-s) z + _ • (∫ u in s..r, f u) at hEq
    change U (r-s) z = P.free (r-s) z + _ • (∫ u in s..r, g u) at hEq'
    have hf (u : ℝ) (hu : u ∈ Icc s r) : ‖f u‖ ≤ M*‖v‖ := by
      dsimp only [f]
      rw [(P.free _).norm_map]
      exact ((F u).le_opNorm _).trans (by rw [(Φ u).norm_map]; gcongr; exact hBound _ ⟨hu.1, hu.2.trans hr.2⟩)
    have hg (u : ℝ) (_ : u ∈ Icc s r) : ‖g u‖ ≤ M*‖v‖ := by
      dsimp only [g]
      rw [(P.free _).norm_map]
      exact (V.le_opNorm _).trans (by rw [(U _).norm_map, hz]; gcongr)
    rw [hEq, hEq', add_sub_add_left_eq_sub, ← smul_sub, norm_schrodinger_factor (c := c)]
    apply (div_le_div_iff_of_pos_right c.quantum).2
    exact (norm_sub_le _ _).trans ((add_le_add
      (norm_integral_bound hr.1 hI hf) (norm_integral_bound hr.1 hI' hg)).trans_eq (by ring))
  obtain ⟨hI, hEq⟩ := apparatus_subinterval evolved hs ht v
  obtain ⟨hI', hEq'⟩ := apparatusFrozen_shifted hFree hFrozen s t z
  let f (r : ℝ) := P.free (t-r) (F r (Φ r v))
  let g (r : ℝ) := P.free (t-r) (V (U (r-s) z))
  change Φ t v = P.free (t-s) z + _ • (∫ r in s..t, f r) at hEq
  change U (t-s) z = P.free (t-s) z + _ • (∫ r in s..t, g r) at hEq'
  have hf (r : ℝ) (hr : r ∈ Icc s t) : ‖f r-g r‖ ≤ ‖v‖ * (ε+2*M^2*δ/c.hbar) := by
    dsimp only [f, g]
    rw [← map_sub, (P.free _).norm_map]
    have hSplit : F r (Φ r v) - V (U (r-s) z) =
        (F r - V) (Φ r v) + V (Φ r v - U (r-s) z) := by
      rw [sub_apply, map_sub]
      abel
    rw [hSplit]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ ε*‖v‖ + M*(2*M*‖v‖*(r-s)/c.hbar) := by
        refine add_le_add ?_ ?_
        · refine ((F r - V).le_opNorm _).trans ?_
          rw [(Φ r).norm_map]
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
  change ‖Φ t v - U (t-s) z‖ ≤ _
  rw [hEq, hEq', add_sub_add_left_eq_sub, ← smul_sub, ← intervalIntegral.integral_sub hI hI',
    norm_schrodinger_factor (c := c)]
  exact ((div_le_div_iff_of_pos_right c.quantum).2
    (norm_integral_bound hst (hI.sub hI') hf)).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
