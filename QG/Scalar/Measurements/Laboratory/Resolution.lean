import QG.Scalar.Measurements.Laboratory.BothHistories
import QG.Scalar.Measurements.Laboratory.Calendar
import QG.Scalar.Measurements.Laboratory.DeliveryPrice
import QG.Scalar.Measurements.Laboratory.StressRate
import QG.Scalar.Laboratory.Communication.Probes.Smoothing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEstimates
import QG.Canonical.NativeLab

/-! Reached resolution of the very same programmes, openings and shots.
Select one conserved pair for both comparisons, retaining the complete
data for the count-limit application. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private QG.Scalar.Laboratory.lab_carrierInput_mono from QG.Scalar.Laboratory.Controls.LabReachedComparison
open private QG.Scalar.Fields.tubeRatio_subpower_const QG.Scalar.Fields.tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

/-- Fixed data, including the announced stages. The histories are constructed on these
installations after the scale is selected. -/
structure Experiment (w : Field x) where
  calendar : Calendar
  patterns : Canonical.CellPatterns.Library
  m : ℕ → ℕ
  C : ℝ
  positive : 0 < C
  T : ∀ j, Installation w (Fin (m j))
  shots : ℕ → Canonical.Timing.Check → Bool → ℝ → Canonical.Timing.TrialShot x

namespace Experiment

variable (E : Experiment w)

/-- Delivery at all sufficiently late stages. The calendar enforces divisibility. -/
def delivered : Prop :=
  ∀ᶠ j in atTop, Canonical.Timing.Delivery E.patterns (E.T j) j
    (E.calendar.raw.links j) (E.calendar.q j) E.C (E.calendar.δ j) (E.shots j)

/-- Trigger admissions and grants on the same eventual set for the native application in
Theorem 16. -/
def access (rule : Canonical.Admission.Rule x) : Prop :=
  ∀ᶠ j in atTop,
    Canonical.NativeLab.TriggerAdmissions (E.T j) j (E.calendar.raw.links j) (E.calendar.δ j) rule ∧
    Canonical.LaboratoryAccess.Grants (E.T j) j (E.calendar.raw.links j) (E.calendar.δ j) rule

private theorem eventually_near {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) :
    ∀ᶠ j in atTop, physicalS j ^ (-1 + ε j) ≤ 3/16 := by
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hNear := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.4)).comp hS).eventually_le_const
    (by norm_num : (0 : ℝ) < 3/16)
  filter_upwards [hNear, (tendsto_nhdsWithin_iff.mp hε).1.eventually_le_const
    (by norm_num : (0 : ℝ) < 3/5)] with j hj hεj
  have hS₁ : 1 ≤ physicalS j := by unfold physicalS; exact one_le_pow₀ (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_le hS₁ (by linarith : -1 + ε j ≤ -0.4)).trans hj

private theorem enlarge_rate {η θ : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝[>] 0)) (hθ : Tendsto θ atTop (𝓝[>] 0)) :
    Tendsto (fun j => max (η j) (θ j)) atTop (𝓝[>] 0) := by
  obtain ⟨h₁, hp⟩ := tendsto_nhdsWithin_iff.mp hη
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hp.mono fun j hj =>
    show 0 < max (η j) (θ j) from lt_of_lt_of_le hj (le_max_left _ _)⟩
  simpa only [max_self] using h₁.max (tendsto_nhdsWithin_iff.mp hθ).1

/-- The common price for both comparisons precedes the choice of restart rate. The delivery
estimates on the given field cover both resolution windows. -/
theorem comparisons_of_delivery (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) {B : ℝ} (hB : 0 ≤ B)
    (hRows : SplitSupply x smoothing B) (hDelivery : E.delivered)
    (outer : ℝ) (ho : 0 < outer) (A : ℝ) (hA : 0 < A) :
    ∃ C > A, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧
          Canonical.Lab.comparison (E.T j) smoothing j (E.calendar.raw.links j) A outer C (η j) (ε j) ∧
          Canonical.Timing.trialGeometry x (E.shots j) smoothing j
            (E.calendar.raw.links j) A outer C (η j) (ε j) := by
  let D := E.calendar
  let A₀ := max A B
  have hA₀ : 0 ≤ A₀ := hA.le.trans (le_max_left _ _)
  obtain ⟨C, hC, hSelect⟩ := QG.Scalar.Laboratory.eventually_labGeometries_of_reachedStress (w := w)
    smoothing D.links_top D.slow hA₀ ho
  have hBC : B ≤ C := (le_max_right _ _).trans hC.le
  obtain ⟨m, K, hK, hCost⟩ := registered_reachedColumns_of_priceSq hOrders F hF
  have hTransport : PriceTransport x m K := hCost
  have hW (j : ℕ) : 0 ≤ K * deliveryPrice m j := mul_nonneg hK.le (deliveryPrice_nonneg _ _)
  have hSlow := QG.Scalar.Fields.tubeRatio_subpower_mul
    (QG.Scalar.Fields.tubeRatio_subpower_const K)
    (deliveryPrice_subpower m)
  obtain ⟨θ, hθ, hRate⟩ := eventually_stressEnvelope_rate c (hB.trans hBC)
    D.links_top D.slow (.of_forall hW) hSlow
  refine ⟨C, (le_max_left _ _).trans_lt hC, ?_⟩
  intro η hη
  let η₀ (j : ℕ) := max (η j) (θ j)
  obtain ⟨ε, hε, hAll⟩ := hSelect η₀ (enlarge_rate hη hθ)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hAll, hRate, eventually_near hε, hDelivery,
    D.q_top.eventually_ge_atTop m, eventually_ge_atTop 2] with j hSelected hWidth hNear hDel hm hj
  obtain ⟨hεj, U, hU⟩ := hSelected
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hS₁ : 1 ≤ physicalS j := by unfold physicalS; exact one_le_pow₀ (by norm_num)
  have hn := D.raw.links_ge j
  have hn₀ : 0 < D.raw.links j := by omega
  have hηj : η j ≤ η₀ j := le_max_left _ _
  have hθj : θ j ≤ ε j := (le_max_right _ _).trans hεj
  have hPrice := hWidth.2.trans (Real.rpow_le_rpow_of_exponent_le hS₁
    (by linarith : -1 + θ j ≤ -1 + ε j))
  have hBoth := hU (E.T j) (E.shots j)
    (fun s t ht u hu v hv hOpening =>
      bothHistories (mainShot (E.T j) s (physicalS j) (D.raw.links j) t) F hF hOrders
        hRows hB hBC hTransport hS hn₀ (QG.Scalar.Laboratory.main_opening_clockBounds s hS hn ht)
        hNear hWidth.1 (hW j) hPrice (U.estimates u hu _ hOpening v hv)
        (main_prices hDel hj hn hm s t ht))
    (fun z hz direct hDirect t ht u hu v hv hOpening =>
      bothHistories (E.shots j z direct t) F hF hOrders hRows hB hBC hTransport hS hn₀
        (QG.Scalar.Laboratory.calibration_opening_clockBounds z direct hS hn ht)
        hNear hWidth.1 (hW j) hPrice (U.estimates u hu _ hOpening v hv)
        (trial_prices hDel hj hn hm z hz direct hDirect t ht))
  refine ⟨hηj.trans hεj, ?_, ?_⟩
  · intro s t ht u v hu hv
    exact hBoth.1 s t ht u v (QG.Scalar.Laboratory.lab_carrierInput_mono hS₁ (le_max_left _ _) hu)
      (Geometry.AuxiliaryPrice.restartInput_mono_exponent hS₁ hηj hv)
  · intro z hz direct hDirect t ht _shot u v hu hv
    exact hBoth.2 z hz direct hDirect t ht u v (QG.Scalar.Laboratory.lab_carrierInput_mono hS₁ (le_max_left _ _) hu)
      (Geometry.AuxiliaryPrice.restartInput_mono_exponent hS₁ hηj hv)

/-- Project the one data set to the frozen conclusion. Both projections
use literally the same comparisons. Native admissions and grants enter
only the second projection. -/
theorem laboratory_of_delivery (F : Sectors x.H) (hF : x.F = F.fock c.hbar)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) {B : ℝ} (hB : 0 ≤ B)
    (hRows : SplitSupply x smoothing B) (hDelivery : E.delivered) :
    Canonical.Laboratory w ∧
      ∀ rule, E.access rule → Canonical.NativeLab.Laboratory w rule := by
  let D := E.calendar
  have hComparison : ∀ outer > (0 : ℝ), ∀ A > (0 : ℝ), ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ C > A, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧
          Canonical.Lab.comparison (E.T j) smoothing j (D.raw.links j) A outer C (η j) (ε j) ∧
          Canonical.Timing.trialGeometry x (E.shots j) smoothing j (D.raw.links j) A outer C (η j) (ε j) := by
    intro outer ho A hA η hη
    obtain ⟨C, hC, h⟩ := E.comparisons_of_delivery F hF hOrders hB hRows hDelivery outer ho A hA
    exact Exists.intro C (And.intro hC (h η hη))
  constructor
  · exact ⟨E.patterns, D.raw.links, D.q, E.m, smoothing, D.δ, E.C, E.T, E.shots, D.links_top,
      D.q_top, D.slow, E.positive, D.tolerance_zero,
      hDelivery.mono (fun j hj => ⟨D.divisible j, hj⟩), hComparison⟩
  · intro rule hAccess
    exact ⟨E.patterns, D.raw.links, D.q, E.m, smoothing, D.δ, E.C, E.T, E.shots, D.links_top,
      D.q_top, D.slow, E.positive, D.tolerance_zero,
      (hDelivery.and hAccess).mono (fun j hj => ⟨D.divisible j, hj.1, hj.2⟩), hComparison⟩

end Experiment

end QG.Scalar.Measurements.Laboratory
