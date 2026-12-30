import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLoweringRetained

/-! The max-TT strip supplies the carrying-price comparison for both signed impulses. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false

open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

variable {c : Constants} {x : Realized c}
variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
variable (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
variable (top : ℝ) (order : ResponseRetainedRow ≃ ℕ)
variable (a : Shear c) (B : WhiteBasis) {δ R L : ℝ}
variable (hδ : 0 < δ) (hR : 0 ≤ R) (hL : 0 < L) {f : Amp} (hf : Amplitude f)
variable (hBand : ∀ k, ¬ (δ ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (t : ℝ)

local notation "row" => responseRetainedVector S C R₀ patch top order
local notation "V" => a.W S B (dilate L ((L*t) • f))
set_option quotPrecheck false in
local notation "ρ" => fun i : ResponseRetainedRow => r i.2.1
set_option quotPrecheck false in
local notation "dyad" => fun i : ResponseRetainedRow => (2 : ℝ)^i.2.2

include hF hδ hR hL hf hBand in
/-- Both signed impulses have the retained square comparison on any chosen
catalogue with exact branch and old-dyad support. The carrying condition uses
the max-TT strip on each incident row. -/
theorem sharp_shift_lowering_signed_impulse {ι κ : Type*} [Countable ι]
    (inRow : ι ↪ ResponseRetainedRow) (outRow : κ ↪ ResponseRetainedRow)
    {D s q : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hIn : ∀ i, (inRow i).1 = 2 → Real.exp 1 ≤ ρ (inRow i))
    (hOut : ∀ k, (outRow k).1 = 2 → Real.exp 1 ≤ ρ (outRow k))
    (hActive : ∀ i, (inRow i).1 = 2 → ∀ p ∈ impulseAnnulus δ R L,
      ∀ e ∈ ttWindow C (ρ (inRow i)), frequency c p < e)
    (hBranch : ∀ i k v, (inRow i).1 ≠ (outRow k).1 →
      row (V (row v (inRow i))) (outRow k) = 0 ∧ row ((V).symm (row v (inRow i))) (outRow k) = 0)
    (hDyad : ∀ i k v, (inRow i).1 ≠ 2 → (outRow k).1 ≠ 2 →
      D * dyad (inRow i) < dyad (outRow k) →
      row (V (row v (inRow i))) (outRow k) = 0 ∧ row ((V).symm (row v (inRow i))) (outRow k) = 0)
    (v : x.H.E) (hPrice : Summable (fun i => ((ρ (inRow i)+s)^q)^2 * ‖row v (inRow i)‖^2))
    (sign : Bool) :
    let U := if sign then V else (V).symm
    let z := ∑' i, row v (inRow i)
    let M := max ((C^2*D) ^ (3 / 5 : ℝ)) (C^4)
    let g := fun k => ((ρ (outRow k)+s)^q)^2 * ‖row (U z) (outRow k)‖^2
    Summable g ∧ (∑' k, g k) ≤
      (M^q)^2 * ∑' i, ((ρ (inRow i)+s)^q)^2 * ‖row v (inRow i)‖^2 := by
  intro U z M g
  refine sharp_shift_lowering_retained S C R₀ patch top order inRow outRow
    (unitaryOp U) (fun u => (U.norm_map u).le) hC hD hs hq ?_ ?_ ?_ v hPrice
  · intro i k y hb
    cases sign
    · exact (hBranch i k y hb).2
    · exact (hBranch i k y hb).1
  · intro i k y hi hk hd
    cases sign
    · exact (hDyad i k y hi hk hd).2
    · exact (hDyad i k y hi hk hd).1
  · intro i k y hi hk hPrice
    have hApart : ¬ (ρ (inRow i) ≤ C^4 * ρ (outRow k) ∧ ρ (outRow k) ≤ C^4 * ρ (inRow i)) :=
      fun h => (not_lt_of_ge h.2) hPrice
    have hZero := shifted_impulse_retained_carry_separated S hF C R₀ patch top order a B
      hδ hR hL hf hBand t y hi hk hC (hIn i hi) (hOut k hk) hApart (hActive i hi)
    cases sign
    · exact hZero.2
    · exact hZero.1

end QG.Scalar.Dynamics.Radiation
