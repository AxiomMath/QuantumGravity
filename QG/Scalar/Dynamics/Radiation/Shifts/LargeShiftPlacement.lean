import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow
import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement

/-! The principal placement fixes columns outside the low-face enclosures. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

theorem shiftLowTest_principal (c : Constants) {K : ℝ} (hK : 20 ≤ K)
    (w : ℝ → ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    {s : Schedule} {a J : ℝ} {n : ℕ} {k : Shell n} (σ : Spins n)
    (h : Guard.sharp c s a J k) : ShiftLowTest c K w patch n k σ := by
  have hD : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
  have hBounds := guardA_bounds c k
  have hA : 0 ≤ Guard.A c k := (mul_nonneg (by norm_num) hD).trans hBounds.1
  have hB : Guard.B c k ≤ (Guard.A c k)^(3/4 : ℝ) := by linarith only [h.2.1]
  exact Or.inr (Or.inl (calc
    _ ≤ (Guard.A c k)^(3/4 : ℝ) := hB
    _ ≤ (Body.energy c k)^(3/4 : ℝ) := Real.rpow_le_rpow hA hBounds.2.1 (by norm_num)
    _ ≤ K*(Body.energy c k)^(3/4 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hD _) (by linarith)))

theorem shift_placement_fixed {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
    {d : Canonical.BH.HighClock x f J} (E : FieldPrincipalEnclosure d) {K : ℝ} (hK : 20 ≤ K)
    (w : ℝ → ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (hGenerators : ∀ v ∈ E.generators, Supported x v (ShiftLowTest c K w patch))
    (v : x.H.E) (hv : Supported x v (fun n k σ => ¬ ShiftLowTest c K w patch n k σ)) :
    f.placement v = v := by
  apply E.rest v
  · apply sharp_principal_projection_zero d.data.guard
    intro n
    filter_upwards [hv n] with k hk σ hσ hGuard
    exact hk σ hσ (shiftLowTest_principal c hK w patch σ hGuard)
  · apply projection_annihilates_of_inner E.project
    apply inner_eq_zero_of_wave_disjoint
    intro n
    have hSpan (σ : Spins n) : ∀ᵐ k ∂volume,
        x.F.wave n (E.R v) k σ ≠ 0 → ShiftLowTest c K w patch n k σ :=
      fieldCut_span_support (x := x) σ (fun k => ShiftLowTest c K w patch n k σ)
        (fun u hu => (hGenerators u hu n).mono fun _ hk => hk σ) (E.span v)
    filter_upwards [hv n, ae_all_iff.mpr hSpan] with k hk hs σ hσ
    by_contra hne
    exact hk σ hσ (hs σ hne)

end QG.Scalar.Dynamics.Radiation
