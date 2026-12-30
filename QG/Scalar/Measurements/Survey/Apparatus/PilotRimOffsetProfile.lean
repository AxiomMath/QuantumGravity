import QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

/-! Variation of a registered positive rim offset profile at the physical date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition
open ScalarModel.Stations (Record)
open private integral_abs_deriv_affine from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {f : TT} {y p : Space3}

/-- The original offset can be registered as a profile on the unit interval.
The constants of the positive bump pieces are included in that profile. -/
def RimOffsetProfile (a : Arm w L) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ tsupport g ⊆ Ioo 0 1 ∧
    a.offset = fun t => (c.hbar / L * a.P / (a.stop - a.start)) *
      g ((t - L * a.start) / (L * (a.stop - a.start)))

/-- The profile law gives the exact interval variation of the literal
scalar offset, as well as its two zero switch values. -/
theorem pilotRim_offsetProfile (hL : 0 < L) {a : Arm w L} {g : ℝ → ℝ}
    (profile : RimOffsetProfile a g) :
    ContDiff ℝ 1 a.offset ∧ (a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0) ∧
    (∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|) =
      (c.hbar / L * ((a.P : ℝ) / (a.stop - a.start))) * ∫ u in (0 : ℝ)..1, |deriv g u| := by
  obtain ⟨hg, hSupport, hLaw⟩ := profile
  let τ := a.stop - a.start
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hδ : 0 < L * τ := mul_pos hL hτ
  have hStop : L * a.stop = L * a.start + L * τ := by dsimp [τ]; ring
  have hZero : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hSupport h).1))
  have hOne : g 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hSupport h).2))
  rw [hLaw]
  change ContDiff ℝ 1 (fun t => (c.hbar / L * a.P / τ) * g ((t - L * a.start) / (L * τ))) ∧
    _ ∧ _
  refine ⟨contDiff_const.mul (hg.comp (by fun_prop)), ?_, ?_⟩
  · rw [hStop]
    simp [τ, hZero, hOne, hδ.ne']
  · rw [hStop, integral_abs_deriv_affine hg _ _ _ hδ, abs_of_nonneg]
    · ring
    · exact div_nonneg (mul_nonneg (div_nonneg c.quantum.le hL.le) (Nat.cast_nonneg _)) hτ.le

/-- A registered rim profile pays for the entire stationary saturated
switch using the actual rounded register level and scheduled duration. -/
theorem pilotRim_profile_switch_and_variation (hL : 0 < L)
    (site : T.sites i r = .rim f y p) {g : ℝ → ℝ}
    (profile : RimOffsetProfile (T.arms i r) g) {M : ℝ}
    (hM : ∀ s, |T.design.saturation s| ≤ M) (j : Fin (T.arms i r).P) :
    let a := T.arms i r
    SwitchTrace (a.H j) (L * a.start) (L * a.stop) ∧
      (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤
        c.hbar / L * ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))) *
          ((∫ s in (0 : ℝ)..1, |deriv g s|) + M * ∫ s in (0 : ℝ)..1, |deriv T.h₀ s|) := by
  let a := T.arms i r
  let J := ∫ s in (0 : ℝ)..1, |deriv g s|
  let D := ∫ s in (0 : ℝ)..1, |deriv T.h₀ s|
  let R := (N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  obtain ⟨hSmooth, hEnds, hVar⟩ := pilotRim_offsetProfile hL profile
  refine ⟨pilotRim_switchTrace hL i r site j hSmooth hEnds, ?_⟩
  change (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤
    c.hbar / L * R * (J + M * D)
  calc
    _ ≤ (∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|) +
        (c.hbar / L * M * D) * R :=
      pilotRim_fullDriveVariation hL i r site j hSmooth hM
    _ = (c.hbar / L * ((a.P : ℝ) / (a.stop - a.start))) * J + (c.hbar / L * M * D) * R := by
      rw [hVar]
    _ ≤ (c.hbar / L * R) * J + (c.hbar / L * M * D) * R := by
      gcongr
      · exact div_nonneg c.quantum.le hL.le
      · exact pilotRim_levels_per_duration i r site
    _ = _ := by ring

end QG.Scalar.Laboratory.NativePilotAdmission
