import QG.Scalar.Measurements.Survey.Apparatus.PilotRimOffsetProfile
import QG.Scalar.Measurements.Survey.Apparatus.PilotPhysicalVariation

/-! The six original physical allowances and their numerical coefficient test. -/

noncomputable section
open MeasureTheory Set
open scoped Classical Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness
open ScalarModel.Stations (Record)
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

private def grazingShapeVariation (T : PilotPlan w P N L C) (i : Fin 6) : ℝ :=
  (∫ s, |deriv (T.design.bump i) s|) / T.design.width i

private theorem grazingShapeVariation_nonneg (i : Fin 6) : 0 ≤ grazingShapeVariation T i :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (T.design.widthPositive i).le

/-- Strip the common factor ħ N⁴/L from each allowance. The grazing term
retains both offset and generator variation and the actual carrier cap. -/
def pilotNormalizedVariation (T : PilotPlan w P N L C) (profile : Fin 6 → ℝ → ℝ)
    (saturationBound : ℝ) (M D carrier : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i.val < 2 then
    ((∫ s in (0 : ℝ)..1, |deriv (profile i) s|) +
      saturationBound * ∫ s in (0 : ℝ)..1, |deriv T.h₀ s|) / T.design.rimX (decide (i ≠ 0))
  else
    2 * ((T.design.offset i + M i) * grazingShapeVariation T i + D i * carrier i)

private theorem grazingLevels_le_scales (hN : 0 < N) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date F) {κ : ℝ}
    (hκ : T.K i ≤ κ * (N : ℝ) ^ (9/4 : ℝ)) :
    let a := T.arms i r
    (a.P : ℝ) * N ≤ (N : ℝ) ^ 4 ∧ (a.P : ℝ) * T.K i ≤ κ * (N : ℝ) ^ 4 := by
  let a := T.arms i r
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP := (grazingScale_data i r site).2.1
  have hFloor : (a.P : ℝ) ≤ (N : ℝ) ^ (7 / 4 : ℝ) :=
    hP.symm ▸ Nat.floor_le (Real.rpow_nonneg hN₀.le _)
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCarrier, _⟩
  have hK₀ : 0 ≤ T.K i := hCarrier ▸ norm_nonneg _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (N : ℝ) ^ (7/4 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hFloor hN₀.le
      _ = (N : ℝ) ^ (11/4 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN₀]
        congr 1
        norm_num
      _ ≤ (N : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
      _ = _ := by norm_cast
  · calc
      _ ≤ (N : ℝ) ^ (7/4 : ℝ) * (κ * (N : ℝ) ^ (9/4 : ℝ)) :=
        mul_le_mul hFloor hκ hK₀ (Real.rpow_nonneg hN₀.le _)
      _ = κ * (N : ℝ) ^ 4 := by
        rw [mul_left_comm, ← Real.rpow_add hN₀, show (7/4 : ℝ) + 9/4 = 4 by norm_num]
        exact congrArg (fun z : ℝ => κ * z) (Real.rpow_natCast (N : ℝ) 4)

/-- Uniform profiles, compression jets and carrier caps determine the
allowances of all six authorized arms at the original installed C. -/
theorem pilotPrice_of_normalized_variation (hL : 0 < L) (hb : 0 < b) (hN : 0 < N)
    (ρ : State x.H) {base : ℝ} (incoming : MeanBound ρ x.D.energy base)
    (profile : Fin 6 → ℝ → ℝ) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (M D carrier : Fin 6 → ℝ) (hM : ∀ i, 0 ≤ M i) (hD : ∀ i, 0 ≤ D i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (budget : b * ∑ i, pilotNormalizedVariation T profile B M D carrier i ≤ C)
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimOffsetProfile (T.arms i r.val) (profile i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (M i) (D i))) :
    PilotPrice T ρ base := by
  let cost := pilotNormalizedVariation T profile B M D carrier
  let scale := c.hbar / L * (N : ℝ) ^ 4
  let allowance (i : Fin 6) := scale * cost i
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity [c.quantum]
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hCost (i : Fin 6) : 0 ≤ cost i := by
    unfold cost pilotNormalizedVariation
    split
    · exact div_nonneg (add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
        abs_nonneg _) (mul_nonneg hB₀ (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
          abs_nonneg _))) (T.design.rimXPositive _).le
    · exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (add_nonneg (T.design.offsetPositive i).le (hM i))
          (grazingShapeVariation_nonneg (T := T) i)) (mul_nonneg (hD i) (hκ₀ i)))
  have hTotal : ∑ i, allowance i ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b) := by
    have hCostSum : ∑ i, cost i ≤ C / b :=
      (le_div_iff₀ hb).mpr (by simpa only [mul_comm, cost] using budget)
    calc
      _ = scale * ∑ i, cost i := (Finset.mul_sum ..).symm
      _ ≤ scale * (C / b) := mul_le_mul_of_nonneg_left hCostSum hScale
      _ = _ := by dsimp [scale]; ring
  have hFull (i : Fin 6) (r : NativePilot.Prefix T i) (hr : T.authorized i r.val) :
      let a := T.arms i r.val
      ∀ j : Fin a.P, SwitchTrace (a.H j) (L * a.start) (L * a.stop) ∧
        (∫ t in (L * a.start)..(L * a.stop), ‖deriv (a.H j) t‖) ≤ allowance i := by
    dsimp only
    cases hs : T.sites i r.val with
    | rim f y p =>
      intro j
      have hi := (rimWindow_variation_data i r.val hs).1
      obtain ⟨hTrace, hVar⟩ := pilotRim_profile_switch_and_variation hL hs (rim i r hr hs) hB j
      refine ⟨hTrace, hVar.trans_eq ?_⟩
      simp only [allowance, cost, pilotNormalizedVariation, ite_eq_left hi, scale]
      ring
    | grazing y p u date F =>
      intro j
      let a := T.arms i r.val
      let J := grazingShapeVariation T i
      let E := T.design.offset i + M i
      have hE : 0 ≤ E := add_nonneg (T.design.offsetPositive i).le (hM i)
      have hJ : 0 ≤ J := grazingShapeVariation_nonneg i
      have hi := (grazingScale_data i r.val hs).1
      obtain ⟨jet⟩ := grazing i r hr hs
      obtain ⟨hPN, hPK⟩ := grazingLevels_le_scales hN i r.val hs (hκ i hi)
      refine ⟨pilotGrazing_switchTrace hL i r.val hs j jet, ?_⟩
      calc
        _ ≤ 2 * (c.hbar / L * a.P) *
            (E * ((N : ℝ) / T.design.width i * ∫ s, |deriv (T.design.bump i) s|) + D i * T.K i) :=
          pilotGrazing_fullDriveVariation hL i r.val hs j (hM i) (hD i) jet
        _ = 2 * (c.hbar / L) * (E * J * ((a.P : ℝ) * N) + D i * ((a.P : ℝ) * T.K i)) := by
          dsimp [J, grazingShapeVariation]
          ring
        _ ≤ 2 * (c.hbar / L) * (E * J * (N : ℝ) ^ 4 + D i * (carrier i * (N : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hPN (mul_nonneg hE hJ))
            (mul_le_mul_of_nonneg_left hPK (hD i))) (by positivity [c.quantum])
        _ = allowance i := by
          simp only [allowance, cost, pilotNormalizedVariation, ite_eq_right (Nat.not_lt.mpr hi), scale]
          ring
  have traces : AuthorizedSwitchTraces T := fun i r hr j => (hFull i r hr j).1
  exact pilotPrice_of_armVariationAllowances traces hL ρ incoming allowance
    (fun i => mul_nonneg hScale (hCost i)) hTotal
    (fun i r hr => pilotArmVariation_le_fullDriveIntegral traces i r hr fun j => (hFull i r hr j).2)

end QG.Scalar.Laboratory.NativePilotAdmission
