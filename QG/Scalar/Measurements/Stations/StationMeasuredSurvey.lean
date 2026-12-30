import QG.Scalar.Measurements.Survey.Estimation.StationSurveyTrials
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyClip
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyJoint
import QG.Geometry.Constraints.Gauge

/-! Convert the occupied reading with each of the three independently
measured couplings. Failure is charged on the whole product law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

local notation "Phase" => Option (Bool × Bool × Bool)
local notation "Dial" => Option ((Option (Bool × Bool × Bool)) × Bool)

variable {c : Constants} {x : Realized c} {w : Field x}

open ScalarModel.Null ScalarModel.Shares Canonical.Stations

variable {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {U : Network w S P}

/-- The clipping interval is fixed in advance. At every retained level,
the design can request any additional accuracy and failure tolerance.
Only the calibration readings enter the clipping rule. The pilot, its
decision table and its post-write input are fixed across all samples. -/
def StationMeasuredSurvey (U : Network w S P) (p q f : Test) (h : TT) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ K : ℝ in atTop,
    0 < K ∧ (∀ i, stationSurveyTarget c i ∈ Ioo K⁻¹ K) ∧
    ∀ n, let u := (U.N n:ℝ)^(-4:ℤ)
      ∀ ε > (0:ℝ), ∀ᶠ y in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
        let a := y.1
        let t := y.2
        0 < a ∧ 0 < t ∧ ∀ᶠ R in atTop,
          let ν := stationSurveyLaw w p q f h a t R
          0 < R ∧ StationSurveyLaunch w p q f h a t R B ∧ IsProbabilityMeasure ν ∧
          ∀ δ > (0:ℝ), ∀ᶠ m : ℕ in atTop,
            let raw := stationSurveyEstimate c p q f h a t R m
            let g := fun (i : Fin 4) ω => stationSurveyClip K (raw ω i)
            0 < m ∧ Measurable raw ∧ ∃ E, MeasurableSet E ∧ ν.real Eᶜ ≤ min δ (u^2) ∧
              (∀ ω ∈ E, 0 < raw ω 3 ∧ ∀ i, |raw ω i - stationSurveyTarget c i| < min ε u) ∧
              (∀ i, let z := stationSurveyTarget c i
                Measurable (g i) ∧ (∀ ω, g i ω ∈ Icc K⁻¹ K) ∧
                (∀ ω ∈ E, |g i ω - z| ≤ min ε u) ∧
                Integrable (fun ω => (g i ω - z)^2) ν ∧
                Real.sqrt (∫ ω, (g i ω - z)^2 ∂ν) ≤ min ε u) ∧
              ∀ (i : Fin 3) L l d β ρ σ, let A := U.system n L l
                let T := A.pilot d
                let cost := fun ω => T.rms σ
                  (fun y => y.val.1/(Real.pi*g i.castSucc ω) - β.val.1/(Real.pi*c.G))
                Reduced (atPilot T (A.write β)) ρ σ →
                  Integrable (fun ω => (cost ω)^2) ν ∧
                  Real.sqrt (∫ ω, (cost ω)^2 ∂ν) ≤ (U.C+1)*u

/-- Both the clipped calibration error and the pilot conversion error
pay for all failures. The common bad mass can be set before the disk,
mask, input, true parameter and dilation of the experiment are chosen. -/
theorem StationSurveyLevels.measured (levels : StationSurveyLevels U)
    (measured : MeasuredG w c.G) (signed : Canonical.signedTensor w)
    {p q f : Test} {h : TT} (hd : calibrationData p q f h) :
    StationMeasuredSurvey U p q f h := by
  obtain ⟨B,hB,trials⟩ := stationSurveyTrials measured signed hd
  have large : ∀ᶠ K : ℝ in atTop, ∀ i, stationSurveyTarget c i ∈ Ioo K⁻¹ K := by
    refine eventually_all.mpr fun i => ?_
    have hz : 0 < stationSurveyTarget c i := by
      fin_cases i
      · exact c.gravity
      · exact c.gravity
      · exact c.gravity
      · exact QG.Geometry.kappa_pos c
    filter_upwards [eventually_gt_atTop (stationSurveyTarget c i),
      eventually_gt_atTop (stationSurveyTarget c i)⁻¹] with K hK hInv
    exact ⟨(inv_lt_comm₀ (hz.trans hK) hz).mpr hInv,hK⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop 0,large] with K hK inside
  obtain ⟨D,_,joint⟩ := levels.joint (inv_pos.mpr hK)
  refine ⟨hK,inside,?_⟩
  intro n u ε hε
  obtain ⟨hu,convert⟩ := joint n
  let r := min (min ε u) c.G / 2
  have hr : 0 < r := half_pos (lt_min (lt_min hε hu) c.gravity)
  have rate : 2*r ≤ min ε u := by
    rw [show 2*r = min (min ε u) c.G by unfold r; ring]
    exact min_le_left ..
  have small : r ≤ min ε u := (show r ≤ 2*r by linarith only [hr]).trans rate
  have ru : r ≤ u := small.trans (min_le_right ..)
  filter_upwards [trials r hr] with y hy
  obtain ⟨ha,ht,sizes⟩ := hy
  refine ⟨ha,ht,?_⟩
  filter_upwards [sizes] with R hR
  let ν := stationSurveyLaw w p q f h y.1 y.2 R
  obtain ⟨hR,bills,prob,samples⟩ := hR
  let : IsProbabilityMeasure ν := prob
  refine ⟨hR,bills,prob,?_⟩
  intro δ hδ
  have denom : 0 < 1 + K^2 + D^2 := by positivity
  filter_upwards [samples _ (lt_min hδ (div_pos (sq_pos_of_pos hr) denom))] with m hm
  let raw := stationSurveyEstimate c p q f h y.1 y.2 R m
  let g := fun (i : Fin 4) ω => stationSurveyClip K (raw ω i)
  obtain ⟨hm,meas,E,hE,bad,good⟩ := hm
  have paid : ν.real Eᶜ * (1 + K^2 + D^2) ≤ r^2 :=
    (le_div_iff₀ denom).mp (bad.trans (min_le_right ..))
  have pay {z : ℝ} (hz : z ≤ 1 + K^2 + D^2) : ν.real Eᶜ * z ≤ r^2 :=
    (mul_le_mul_of_nonneg_left hz measureReal_nonneg).trans paid
  have sq : r^2 ≤ u^2 := pow_le_pow_left₀ hr.le ru 2
  have mass : ν.real Eᶜ ≤ u^2 := by
    simpa only [mul_one] using
      (pay (z := 1) (by linarith only [sq_nonneg K,sq_nonneg D])).trans sq
  have clipped (i : Fin 4) :=
    stationSurveyClip_rms (μ := ν) hE ((measurable_pi_apply i).comp meas) hK
      (Ioo_subset_Icc_self (inside i)) hr.le (fun ω hω => ((good ω hω).2 i).le)
      (pay (by linarith only [sq_nonneg D]))
  refine ⟨hm,meas,E,hE,le_min (bad.trans (min_le_left ..)) mass,?_,?_,?_⟩
  · exact fun ω hω => ⟨(good ω hω).1,fun i => ((good ω hω).2 i).trans_le small⟩
  · intro i
    obtain ⟨hg,range,success,intg,rms⟩ := clipped i
    exact ⟨hg,range,fun ω hω => (success ω hω).trans small,intg,rms.trans rate⟩
  intro i
  have target : stationSurveyTarget c i.castSucc = c.G := by fin_cases i <;> rfl
  obtain ⟨hg,range,success,_⟩ := clipped i.castSucc
  refine convert (μ := ν) hE ((pay (by linarith only [sq_nonneg K])).trans sq)
    (g i.castSucc) hg (fun ω => (range ω).1) ?_
  intro ω hω
  have close : |g i.castSucc ω - c.G| ≤ r := by
    rw [← target]
    exact success ω hω
  have half : r ≤ c.G/2 := div_le_div_of_nonneg_right (min_le_right ..) two_pos.le
  exact ⟨by linarith only [half,(abs_le.mp close).1],close.trans ru⟩

end QG.Scalar.Measurements.Stations
