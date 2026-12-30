import QG.Scalar.Measurements.Survey.Apparatus.PilotRimBumpTrain

/-! The literal rim-offset registration supplies a physical variation allowance. -/

noncomputable section
open MeasureTheory Set
open scoped Classical Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness
open ScalarModel.Stations (Record)
open private grazingShapeVariation from QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {h₀ : ℝ → ℝ}

/-- The original physical offset must be registered as the sum of the positive
pieces with the common coefficient, physical energy scale and time dilation. -/
def RimLiteralOffset (a : Arm w L) (train : RimBumpTrain h₀) (k : ℝ) : Prop :=
  let τ := a.stop - a.start
  a.offset = fun t => (c.hbar / L * ((a.P : ℝ) / τ)) *
    (k * ∑ j, train.bump j ((t / L - a.start) / τ))

theorem RimLiteralOffset.toProfile (hL : 0 < L) {a : Arm w L}
    {train : RimBumpTrain h₀} {k : ℝ} (literal : RimLiteralOffset a train k) :
    RimOffsetProfile a (train.offsetProfile k) := by
  refine ⟨train.offsetProfile_smooth k, train.offsetProfile_support k, ?_⟩
  rw [show a.offset = _ from literal]
  funext t
  have hτ : a.stop - a.start ≠ 0 := (sub_pos.mpr a.forward).ne'
  have hArg : (t / L - a.start) / (a.stop - a.start) =
      (t - L * a.start) / (L * (a.stop - a.start)) := by
    field_simp [hL.ne', hτ]
  rw [hArg]
  simp only [RimBumpTrain.offsetProfile]
  ring

/-- Smoothness, exact switch endpoints and exact scalar variation in physical
time for the original offset of the arm. -/
theorem pilotRim_literalOffset (hL : 0 < L) {a : Arm w L} {train : RimBumpTrain h₀}
    {k : ℝ} (literal : RimLiteralOffset a train k) :
    ContDiff ℝ 1 a.offset ∧ (a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0) ∧
    (∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|) =
      (c.hbar / L * ((a.P : ℝ) / (a.stop - a.start))) *
        (|k| * ∑ j, train.pieceVariation j) := by
  simpa only [train.offsetProfile_variation] using pilotRim_offsetProfile hL (literal.toProfile hL)

/-- The literal offset and stationary saturation satisfy the physical rim
allowance with the same coefficient for every prefix of this arm. -/
theorem pilotRim_literal_variation (hL : 0 < L) {i : Fin 6} {r : Record}
    {f : TT} {y p : Space3} (site : T.sites i r = .rim f y p)
    {train : RimBumpTrain T.h₀} {k B : ℝ}
    (literal : RimLiteralOffset (T.arms i r) train k) (hB : ∀ s, |T.design.saturation s| ≤ B) :
    let a := T.arms i r
    ∃ M : ℝ, (∀ s, |T.design.saturation s| ≤ M) ∧
      ContDiff ℝ 1 a.offset ∧ (a.offset (L * a.start) = 0 ∧ a.offset (L * a.stop) = 0) ∧
      (∫ t in (L * a.start)..(L * a.stop), |deriv a.offset t|) +
        (c.hbar / L * M * (∫ u in (0 : ℝ)..1, |deriv T.h₀ u|)) *
          ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))) ≤
        (c.hbar / L * ((N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0)))) *
          ((|k| * ∑ j, train.pieceVariation j) + B * ∑ j, |train.weight j| * train.pieceVariation j) := by
  let a := T.arms i r
  let R := (N : ℝ) ^ 4 / T.design.rimX (decide (i ≠ 0))
  let J := |k| * ∑ j, train.pieceVariation j
  let D := ∑ j, |train.weight j| * train.pieceVariation j
  have hJ : 0 ≤ J := by
    dsimp [J]
    exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _)
  obtain ⟨hSmooth, hEnds, hVar⟩ := pilotRim_literalOffset hL literal
  refine ⟨B, hB, hSmooth, hEnds, ?_⟩
  rw [hVar, train.pulse_variation]
  calc
    c.hbar / L * ((a.P : ℝ) / (a.stop - a.start)) * J + (c.hbar / L * B * D) * R
        ≤ c.hbar / L * R * J + (c.hbar / L * B * D) * R := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pilotRim_levels_per_duration i r site)
          (div_nonneg c.quantum.le hL.le)) hJ) le_rfl
    _ = c.hbar / L * R * (J + B * D) := by ring

/-- The six-arm coefficients with the rim integrals evaluated on the fixed
bump train and the original grazing allowance. -/
def pilotLiteralNormalizedVariation (T : PilotPlan w P N L C) (train : RimBumpTrain T.h₀)
    (B : ℝ) (M D carrier : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i.val < 2 then
    ((|T.design.offset i| * ∑ j, train.pieceVariation j) +
      B * ∑ j, |train.weight j| * train.pieceVariation j) / T.design.rimX (decide (i ≠ 0))
  else
    2 * ((T.design.offset i + M i) * grazingShapeVariation T i + D i * carrier i)

private theorem pilotNormalizedVariation_eq_literal (train : RimBumpTrain T.h₀)
    (B : ℝ) (M D carrier : Fin 6 → ℝ) (i : Fin 6) :
    pilotNormalizedVariation T (fun i => train.offsetProfile (T.design.offset i)) B M D carrier i =
      pilotLiteralNormalizedVariation T train B M D carrier i := by
  simp only [pilotNormalizedVariation, pilotLiteralNormalizedVariation,
    train.offsetProfile_variation, train.pulse_variation]

/-- The literal rim law and grazing compression jets price the original six
authorized arms when the explicit normalized sum fits the installed budget. -/
theorem pilotPrice_of_literal_rim_variation (hL : 0 < L) (hb : 0 < b) (hN : 0 < N)
    (ρ : State x.H) {base : ℝ} (incoming : MeanBound ρ x.D.energy base)
    (train : RimBumpTrain T.h₀) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (M D carrier : Fin 6 → ℝ) (hM : ∀ i, 0 ≤ M i) (hD : ∀ i, 0 ≤ D i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (budget : b * ∑ i, pilotLiteralNormalizedVariation T train B M D carrier i ≤ C)
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimLiteralOffset (T.arms i r.val) train (T.design.offset i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (M i) (D i))) :
    PilotPrice T ρ base := by
  refine pilotPrice_of_normalized_variation hL hb hN ρ incoming
    (fun i => train.offsetProfile (T.design.offset i)) hB M D carrier hM hD hκ₀ hκ
    ?_ (fun i r hr _ _ _ hs => (rim i r hr hs).toProfile hL) grazing
  simpa only [pilotNormalizedVariation_eq_literal] using budget

end QG.Scalar.Laboratory.NativePilotAdmission
