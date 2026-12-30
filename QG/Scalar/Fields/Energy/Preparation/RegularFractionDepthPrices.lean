import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthExterior
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbePaid
import QG.Scalar.Fields.Energy.Preparation.RegularFractionScheduledGerms

/-! Prices for the annular bank selected before each dyadic start. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeAperture NativePlaneLocality
open QG.Scalar.Integration (ScheduleInputs)
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private launchProbeCost from QG.Scalar.Fields.Energy.Preparation.RegularFractionActivationCollar
open private probe_eq_at_of_heq from QG.Scalar.Fields.Energy.Preparation.RegularFractionScheduledGerms

variable {J : ℝ} {base : Schedule}

private def fractionCutoffPrice (T : Stage base 0) (m : ℕ) : ℝ :=
  (regularHeatScheduledTube_template_cutoff_price T (m + 1)).choose

private def fractionExteriorPrice (a : QG.Canonical.BH.Pair J) (T : Stage base 0) : ℝ :=
  (regularHeatScheduledTube_template_exterior_price a T).choose

/-- Charge the cutoff through one order above the selected depth, and
pay the strict exterior gap on the stage bandwidth. Include the probe
norms and edge reciprocals used by the collar and jet estimates. -/
def regularFraction_depthBankCost (a : QG.Canonical.BH.Pair J) (T : Stage base 0) (m : ℕ) : ℝ :=
  2 * max (fractionExteriorPrice a T) (max (fractionCutoffPrice T m)
    (max T.edge⁻¹ (max (launchProbeCost T) (∑ q, normAmp (T.probe q)))))

theorem regularFraction_depthBankCost_nonnegative (a : QG.Canonical.BH.Pair J)
    (T : Stage base 0) (m : ℕ) : 0 ≤ regularFraction_depthBankCost a T m :=
  mul_nonneg (by norm_num) ((regularHeatScheduledTube_template_exterior_price a T).choose_spec.1.trans
    (le_max_left _ _))

private theorem fraction_probe_sum_eq {n n' : ℕ} {p : Fin n → Amp} {q : Fin n' → Amp}
    (h : n = n') (hp : HEq p q) (f : Amp → ℝ) : (∑ i, f (p i)) = ∑ i, f (q i) := by
  subst n'
  rw [eq_of_heq hp]

set_option maxHeartbeats 1500000

/-- Installed stages matching the chosen banks have all the paid inputs
for the fraction symbol, including the strict exterior exclusion on
both the fitted path and the reference path. -/
theorem regularFraction_paid_depthBank_prices (pair : QG.Canonical.BH.Pair J) {s : Schedule}
    (P : FittedPath s pair) {T : Stage base 0}
    (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget pair T m)
    (S : ∀ j, Stage s j)
    (hBank : ∀ j, (F (s.m j)).stageMatches (S j))
    (hPaid : ∀ᶠ j in atTop, regularFraction_depthBankCost pair (F (s.m j)).template (s.m j) ≤
      min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j))
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost pair s 10 j (2 * s.band j))
    (hProj : ∀ᶠ j in atTop, ∀ z : Amp, Amplitude z →
      scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z))
    (hMatch : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      lpNorm (fun k => toAmp units (P.z i R t - referencePath pair i t) k sc) 2 volume ≤ R⁻¹) :
    subpower atTop r (fun j => (S j).edge⁻¹) 0 ∧
    subpower atTop r (fun j => launchProbeCost (S j)) 0 ∧
    subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0 ∧
    (∀ᶠ R in atTop, ∀ j, active R j → ∀ (i f : Bool),
      ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ y ∉ closedBall (0 : Space3) (s.band j),
      let z := native R j (regularHeatScheduledPath (referencePath pair) P.z f i R t)
      probePower (S j).probe ((S j).project (DS.translate y z)) ≤ (S j).edge / 2) ∧
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ subpower atTop r C 0 ∧
      (∀ j k, 1 ≤ k → k ≤ s.m j + 1 → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C j) ∧
      (∀ j k, k ≤ s.m j → ∀ p : Coeff (S j),
        ‖iteratedFDeriv ℝ k (regularHeatNativeMultiplier (S j)) p‖ ≤
          C j * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ)) ^ k) := by
  let U j := (F (s.m j)).template
  let C j := fractionCutoffPrice (U j) (s.m j)
  let E j := fractionExteriorPrice pair (U j)
  let W j := regularFraction_depthBankCost pair (U j) (s.m j)
  have hCut j := (regularHeatScheduledTube_template_cutoff_price (U j) (s.m j + 1)).choose_spec
  have hE j := (regularHeatScheduledTube_template_exterior_price pair (U j)).choose_spec
  have hHalf : ∀ᶠ j in atTop, W j / 2 ≤ r j ^ ScheduleInputs.exponent (s.m j) / 2 :=
    hPaid.mono fun _ h => div_le_div_of_nonneg_right (h.trans (min_le_left _ _)) (by norm_num)
  have hPrim j :
      E j ≤ W j / 2 ∧ C j ≤ W j / 2 ∧ (U j).edge⁻¹ ≤ W j / 2 ∧
      launchProbeCost (U j) ≤ W j / 2 ∧ (∑ i, normAmp ((U j).probe i)) ≤ W j / 2 := by
    simp only [W, regularFraction_depthBankCost, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hPayHalf j : r j ^ ScheduleInputs.exponent (s.m j) / 2 ≤ r j ^ ScheduleInputs.exponent (s.m j) :=
    div_le_self (Real.rpow_nonneg (by unfold r; positivity) _) (by norm_num)
  refine ⟨regularHeatScheduledTube_subpower_of_paid_depth s _ ?_,
    regularHeatScheduledTube_subpower_of_paid_depth s _ ?_,
    regularHeatScheduledTube_subpower_of_paid_depth s _ ?_, ?_,
    C, fun j => (hCut j).1, regularHeatScheduledTube_subpower_of_paid_depth s C ?_, ?_, ?_⟩
  · filter_upwards [hHalf] with j h
    rw [(hBank j).2.2.1]
    exact ⟨(inv_pos.mpr (U j).edgePositive).le, (hPrim j).2.2.1.trans (h.trans (hPayHalf j))⟩
  · filter_upwards [hHalf] with j h
    have hEq : launchProbeCost (S j) = launchProbeCost (U j) :=
      fraction_probe_sum_eq (hBank j).1 (hBank j).2.1
        (fun p => lpNorm (fun k => p k sc) 2 volume ^ (2 : ℕ))
    rw [hEq]
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (hPrim j).2.2.2.1.trans (h.trans (hPayHalf j))⟩
  · filter_upwards [hHalf] with j h
    rw [fraction_probe_sum_eq (hBank j).1 (hBank j).2.1]
    exact ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, (hPrim j).2.2.2.2.trans (h.trans (hPayHalf j))⟩
  · have hDepth : ∀ᶠ j in atTop, 1 ≤ s.m j := by
      filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (1 : ℝ))]
        with j h
      exact_mod_cast h
    have hBandR : ∀ᶠ j in atTop, s.band j ≤ r j := by
      filter_upwards [(s.slow s.band (by simp)).2.1 1 one_pos] with j h
      exact (le_abs_self _).trans (by simpa only [zero_add, Real.rpow_one] using h)
    have hFit := regularHeatScheduledTube_mismatch_quarter P (c := 1) one_pos hMatch
    have hStage : ∀ᶠ R in atTop, ∀ j, active R j →
        E j ≤ s.band j ∧ E j ≤ r j ∧
        ReferenceActivationCost pair s 10 j (2 * s.band j) ∧
        (∀ z : Amp, Amplitude z → scalar ((S j).project z) = scalar (nativeRadialPhysicalProject s j z)) ∧
        1 ≤ s.m j :=
      eventually_active_stage_of_eventually (by
        filter_upwards [hPaid, hCost, hProj, hDepth, hBandR] with j h hp hP hj hb _ _
        have hCap : W j / 2 ≤ s.band j := by
          have hW := div_le_div_of_nonneg_right (h.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 2)
          rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hW
        have hEb : E j ≤ s.band j := (hPrim j).1.trans hCap
        exact ⟨hEb, hEb.trans hb, hp, hP, hj⟩)
    filter_upwards [hStage, hFit, P.follows false, P.follows true]
      with R hStage hFit hF hT j hAct i f t ht y hy
    obtain ⟨hEb, hEr, hp, hP, hj⟩ := hStage j hAct
    let z := native R j (regularHeatScheduledPath (referencePath pair) P.z f i R t)
    let b := s.band j
    have hb : 1 ≤ b := by
      have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
      linarith [s.aperture j, Real.log_nonneg hr]
    have hz : Amplitude z := by
      apply amplitude_native (active_real_pos hAct) j
      cases f
      · exact ((pair.ref i).evolution.lift _).2.2.1
      · cases i
        · exact (hF t ht).2.1
        · exact (hT t ht).2.1
    have hErr : lpNorm (fun k => z k sc - native R j (referencePath pair i t) k sc)
        2 volume ≤ 1 / b := by
      refine (hFit j hAct i f t ht).le.trans ?_
      refine (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hb)
        ((pow_one b).symm.trans_le (pow_le_pow_right₀ hb (by decide)))
    exact (hE j).2 (S j) (hBank j).1 (probe_eq_at_of_heq (hBank j).1 (hBank j).2.1)
      (hBank j).2.2.1 hj hEb hEr hP hp hAct i hz t ht hErr y hy
  · filter_upwards [hHalf] with j h
    exact ⟨zero_le_one.trans (hCut j).1, (hPrim j).2.1.trans (h.trans (hPayHalf j))⟩
  · exact fun j => ((hCut j).2 (S j) (hBank j).1 (hBank j).2.2.2).1
  · exact fun j k hk => ((hCut j).2 (S j) (hBank j).1 (hBank j).2.2.2).2 k (by omega)

end QG.Scalar.Fields
