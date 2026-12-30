import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchange
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOne
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStrip

/-! Exact restoration of the undivided exchange sample. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift Fields

open private softMark_cartesian_dilate from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation
open private softMarkOne_incident_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkOne
open private softMarkGap_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkGap
open private softMarkStrip_cis_mul from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStrip

private theorem softMarkInsert_apply (a : ℝ) (k : Shell 1) (w : Shell 3) :
    softMarkInsert a k w = ![a • w 0, a • w 1, a^6 • k 0, a • w 2] := by
  funext j
  fin_cases j <;> rfl

theorem softMarkSlot_insert (c : Constants) (a : ℝ) (k : Shell 1) (w : Shell 3) :
    softMarkSlot c (softMarkInsert a k w) =
      softShiftShell a (c.hbar • firstTwo w) (c.hbar • k 0) := by
  rw [softMarkSlot, softMarkInsert_apply, softShiftShell_apply]
  funext j
  fin_cases j
  · exact smul_comm c.hbar a (w 0)
  · exact smul_comm c.hbar a (w 1)
  · exact smul_comm c.hbar (a^6) (k 0)

theorem softMarkLegs_insert (c : Constants) {a : ℝ} (ha : 0 < a) (k : Shell 1) (w : Shell 3)
    (i : Fin 2) (z : Sample) :
    softMarkLegs c (softMarkInsert a k w) i z =
      a • softMarkReturn c a (softMarkSlot c (softMarkInsert a k w)) (w 2) i z := by
  rw [softMarkLegs, softMarkReturn]
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Pi.smul_apply, softMarkInsert_apply]
    rfl
  | cast j =>
    simp only [Fin.snoc_castSucc, Pi.smul_apply]
    rw [smul_comm a c.hbar⁻¹, smul_smul a, mul_inv_cancel₀ ha.ne', one_smul]

private theorem softMarkSplitValue_smul (c : Constants) (D : RareGapCut) (X : SoftMarkArrow)
    (π : Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 2)) (m : Spins 2) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (t : ℝ) (u : Sector 2) (v : Shell 3) :
    softMarkSplitValue c D X π σ m j a t u (a • v) =
      cis ((a*t) * softMarkSplitGap (v ∘ π)) *
        (X.value c D j 1 (a • ((v ∘ π) 0, (v ∘ π) 1)) *
          (((a : ℂ)^3)⁻¹ * cartesian c u (fastTreeIncident (v ∘ π) ∘ σ) m)) := by
  have hPerm : (a • v) ∘ π = a • (v ∘ π) := rfl
  rw [softMarkSplitValue, hPerm, softMarkGap_smul ha.le, softMarkOne_incident_smul,
    softMark_cartesian_dilate c ha]
  rw [mul_left_comm t a, ← mul_assoc a t]
  rfl

private theorem softMarkOuter_turn (c : Constants) (D : RareGapCut) (Y : SoftMarkArrow)
    (j : ℕ) {a : ℝ} (ha : 0 < a) (s χ : ℝ) (b : Bool) (q : Shell 2) (p : Space3) :
    softMarkOuter c D Y j a s χ (a • q 0) (a • (softMarkTurn b q p).1) =
      (χ : ℂ) * (a : ℂ)^12 *
        (cis ((a*s) * (‖q 0‖ - (‖p‖ + ‖q 0-p‖))) *
          Y.value c D j 1 (a • softMarkTurn b q p)) := by
  let e := softMarkTurn b q p
  have hSnd : a • q 0 - a • e.1 = a • e.2 := by
    change a • q 0 - a • e.1 = a • (q 0 - e.1)
    exact (smul_sub _ _ _).symm
  have hSum : ‖e.1‖ + ‖e.2‖ = ‖p‖ + ‖q 0-p‖ := by
    cases b
    · simp only [e, softMarkTurn, Bool.false_eq_true, ite_false]
    · simp only [e, softMarkTurn, ite_true, sub_sub_cancel, add_comm]
  have hPhase : s * (‖a • q 0‖ - (‖a • e.1‖ + ‖a • e.2‖)) =
      (a*s) * (‖q 0‖ - (‖p‖ + ‖q 0-p‖)) := by
    simp only [norm_smul, Real.norm_of_nonneg ha.le, ← mul_add, hSum]
    ring
  unfold softMarkOuter
  change (χ : ℂ) * (a : ℂ)^12 *
      (cis (s * (‖a • q 0‖ - (‖a • e.1‖ + ‖a • q 0 - a • e.1‖))) *
        Y.value c D j 1 (a • e.1, a • q 0 - a • e.1)) = _
  rw [hSnd, hPhase]
  rfl

private theorem softMarkExchangeRaw_phase (A : SoftMarkExchange) (c : Constants) {a : ℝ}
    (ha : 0 < a) (t s d : ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) :
    cis (A.phase c a t s d x p z) =
      (cis ((a*s) * (‖x.2 0‖ - (‖p‖ + ‖x.2 0-p‖))) *
        cis ((a*t) * softMarkSplitGap (A.source c a x p z))) *
        hardShiftFreePhase c d (A.row c a x p) A.emitter z := by
  let k := A.row c a x p
  let Δ := energy k - (shifted c k A.emitter z.1).1
  have hDate : (a*d) * (a⁻¹ * Δ) = d * Δ := by
    calc
      _ = (a * a⁻¹) * (d * Δ) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]
  rw [hardShiftFreePhase, softMarkStrip_cis_mul, softMarkStrip_cis_mul]
  congr 1
  unfold SoftMarkExchange.phase softMarkSampleGap
  change (a*t) * softMarkSplitGap (A.source c a x p z) + (a*d) * (a⁻¹ * Δ) / c.hbar +
      a*s * (‖x.2 0‖ - (‖p‖ + ‖x.2 0-p‖)) = _
  rw [hDate]
  ring

private theorem softMarkExchangeRaw_product {a r : ℂ} (ha : a ≠ 0) (hr : r*r = a)
    (cut joinPhase splitPhase joinValue splitValue mark packet : ℂ) :
    cut * a^12 * (joinPhase * joinValue) *
      (mark * (splitPhase * (splitValue * ((a^3)⁻¹ * packet)))) =
    (joinPhase * splitPhase) *
      (cut * (r * splitValue) * (r * joinValue) * (a^8 * mark) * packet) := by
  have hPow : a^12 * (a^3)⁻¹ = a^8 * (r*r) := by
    rw [hr, ← pow_succ]
    calc
      _ = (a^9 * a^3) * (a^3)⁻¹ := by rw [← pow_add]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
  calc
    _ = (a^12 * (a^3)⁻¹) *
        (cut * joinPhase * joinValue * mark * splitPhase * splitValue * packet) := by ring
    _ = _ := by rw [hPow]; ring

theorem SoftMarkExchange.raw (A : SoftMarkExchange) (c : Constants) (D : RareGapCut)
    (B : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) (t s d : ℝ) (u : Sector 2)
    (χ : Shell 1 × Shell 2 → ℝ) (x : Shell 1 × Shell 2) (p : Space3) (z : Sample) :
    A.sample c D B j a t s d u χ x p z =
      softMarkProbe c B d A.emitter A.output A.spin
        (softMarkSplitValue c D A.split A.order A.pair A.input j a t u)
        (softMarkOuter c D A.join j a s (χ x) (a • x.2 0) (a • (softMarkTurn A.turn x.2 p).1))
        (softMarkInsert a x.1 (A.post x.2 p)) z := by
  let w := A.post x.2 p
  let k := A.row c a x p
  let v := softMarkReturn c a k (w 2) A.emitter z
  have hSlot : softMarkSlot c (softMarkInsert a x.1 w) = k := softMarkSlot_insert c a x.1 w
  have hLegs : softMarkLegs c (softMarkInsert a x.1 w) A.emitter z = a • v := by
    rw [softMarkLegs_insert c ha, hSlot]
  have hr : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ha.le]
  have hProd := softMarkExchangeRaw_product (Complex.ofReal_ne_zero.mpr ha.ne') hr
    (χ x : ℂ) (cis ((a*s) * (‖x.2 0‖ - (‖p‖ + ‖x.2 0-p‖))))
    (cis ((a*t) * softMarkSplitGap (v ∘ A.order)))
    (A.join.value c D j 1 (a • softMarkTurn A.turn x.2 p))
    (A.split.value c D j 1 (a • ((v ∘ A.order) 0, (v ∘ A.order) 1)))
    (softMarkEntryFactor c B d k A.emitter A.output A.spin z)
    (cartesian c u (fastTreeIncident (v ∘ A.order) ∘ A.pair) A.input)
  rw [softMarkRate_phase] at hProd
  rw [softMarkProbe, hSlot, hLegs, softMarkOuter_turn _ _ _ _ ha,
    softMarkSplitValue_smul _ _ _ _ _ _ _ ha, hProd]
  rw [SoftMarkExchange.sample, softMarkExchangeRaw_phase A c ha]
  have hSource : A.source c a x p z = v ∘ A.order := rfl
  have hRow : A.row c a x p = k := rfl
  simp only [SoftMarkExchange.amplitude, SoftMarkArrow.scaled, hSource, hRow]
  ring

end QG.Scalar.Scattering
