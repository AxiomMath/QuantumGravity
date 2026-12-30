import QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance
import QG.Scalar.Measurements.Survey.Estimation.OccupiedPilotPrice

/-! Physical arm allowances with a reservation for the writer's energy. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources Recognition Witness
open ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation
open private grazingShapeVariation grazingShapeVariation_nonneg grazingLevels_le_scales from
  QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- The six authorized arm allowances and the writer increment fit the
same installed budget at the blank base. -/
theorem pilotPrice_of_reserved_armVariationAllowances
    (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (σ : State x.H) {base A : ℝ} (hbase : 0 ≤ base) (hA : 0 ≤ A)
    (incoming : MeanBound σ x.D.energy (base + A))
    (allowance : Fin 6 → ℝ) (nonnegative : ∀ i, 0 ≤ allowance i)
    (total : A + ∑ i, allowance i ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b))
    (arms : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      pilotArmVariation T i r ≤ ENNReal.ofReal (allowance i)) :
    PilotPrice T σ base := by
  apply pilotPrice_of_reserved_variation traces hL σ hbase hA incoming
  calc
    _ ≤ ENNReal.ofReal A + ∑ i, ENNReal.ofReal (allowance i) :=
      add_le_add le_rfl
        (Finset.sum_le_sum fun i _ => pilotStageVariation_le_armAllowance σ i (arms i))
    _ = ENNReal.ofReal (A + ∑ i, allowance i) := by
      rw [ENNReal.ofReal_add hA (Finset.sum_nonneg fun i _ => nonnegative i),
        ENNReal.ofReal_sum_of_nonneg (fun i _ => nonnegative i)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal total

/-- The actual switched traces and their summed variation, before assigning
the writer and receiver their parts of the common budget. -/
theorem pilotVariation_of_profiles (hL : 0 < L) (hN : 0 < N)
    (profile : Fin 6 → ℝ → ℝ) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (M D carrier : Fin 6 → ℝ) (hM : ∀ i, 0 ≤ M i) (hD : ∀ i, 0 ≤ D i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimOffsetProfile (T.arms i r.val) (profile i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (M i) (D i))) :
    AuthorizedSwitchTraces T ∧
      0 ≤ ∑ i, pilotNormalizedVariation T profile B M D carrier i ∧
      ∀ σ : State x.H, (∑ i, pilotStageVariation T σ i) ≤
        ENNReal.ofReal (c.hbar / L * (N : ℝ) ^ 4 *
          ∑ i, pilotNormalizedVariation T profile B M D carrier i) := by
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
  refine ⟨traces, Finset.sum_nonneg fun i _ => hCost i, fun σ => ?_⟩
  change _ ≤ ENNReal.ofReal (scale * ∑ i, cost i)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hScale (hCost i))]
  exact Finset.sum_le_sum fun i _ => pilotStageVariation_le_armAllowance σ i
    (fun r hr => pilotArmVariation_le_fullDriveIntegral traces i r hr fun j => (hFull i r hr j).2)

/-- The physical writer increment is bounded by its normalized allowance.
Each pilot arm retains its own compression jets and carrier cap at the
same normalized budget and installed scale. -/
theorem pilotPrice_of_reserved_normalized_variation (hL : 0 < L) (hb : 0 < b) (hN : 0 < N)
    (σ : State x.H) {base A writerAllowance : ℝ} (hbase : 0 ≤ base) (hA : 0 ≤ A)
    (incoming : MeanBound σ x.D.energy (base + A))
    (writer : A ≤ c.hbar / L * (N : ℝ) ^ 4 * writerAllowance)
    (profile : Fin 6 → ℝ → ℝ) {B : ℝ} (hB : ∀ s, |T.design.saturation s| ≤ B)
    (M D carrier : Fin 6 → ℝ) (hM : ∀ i, 0 ≤ M i) (hD : ∀ i, 0 ≤ D i)
    (hκ₀ : ∀ i, 0 ≤ carrier i)
    (hκ : ∀ i, 2 ≤ i.val → T.K i ≤ carrier i * (N : ℝ) ^ (9/4 : ℝ))
    (budget : b * (writerAllowance + ∑ i, pilotNormalizedVariation T profile B M D carrier i) ≤ C)
    (rim : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {f : TT} {y p : Space3}, T.sites i r.val = .rim f y p →
        RimOffsetProfile (T.arms i r.val) (profile i))
    (grazing : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {F : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date F →
        Nonempty (GrazingCompressionJets (T.arms i r.val) u date F C (T.K i) (M i) (D i))) :
    PilotPrice T σ base := by
  obtain ⟨traces, hCost, variations⟩ :=
    pilotVariation_of_profiles hL hN profile hB M D carrier hM hD hκ₀ hκ rim grazing
  apply pilotPrice_of_reserved_variation traces hL σ hbase hA incoming
  let scale := c.hbar / L * (N : ℝ) ^ 4
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity [c.quantum]
  refine (add_le_add le_rfl (variations σ)).trans ?_
  rw [← ENNReal.ofReal_add hA (mul_nonneg hScale hCost)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ scale * (writerAllowance + ∑ i, pilotNormalizedVariation T profile B M D carrier i) := by
      rw [mul_add]
      exact add_le_add writer le_rfl
    _ ≤ scale * (C / b) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hb).mpr (by rw [mul_comm]; exact budget)) hScale
    _ = _ := by dsimp [scale]; ring

end QG.Scalar.Measurements.Stations
