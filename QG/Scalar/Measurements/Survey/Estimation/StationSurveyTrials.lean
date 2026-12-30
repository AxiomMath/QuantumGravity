import QG.Scalar.Measurements.Survey.Estimation.StationSurveyDials
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyEvent
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyRead
import QG.Scalar.Measurements.Survey.Estimation.StationSurveySettings

/-! Simultaneous finite calibration on fresh copies at a common strength,
duration and laboratory dilation. Each complex probe uses two dials. -/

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

/-- Each empirical read uses only the initial segment of its dial. -/
def stationSurveyLaw (w : Field x) (p q f : Test) (e : TT) (a t L : ℝ) :=
  Measure.infinitePi (fun j : Dial × ℕ => stationSurveyDials w p q f e a t L j.1)

def stationSurveyData (m : Dial → ℝ) : ℝ × (Phase → ℂ) :=
  (m none, fun i => Complex.mk (m (some (i,false))) (m (some (i,true))))

def stationSurveyEstimate (c : Constants) (p q f : Test) (e : TT) (a t L : ℝ)
    (n : ℕ) (ω : Dial × ℕ → ℝ) : Fin 4 → ℝ :=
  stationSurveyRead c p q f e a t L
    (stationSurveyData (fun i => (∑ k ∈ Finset.range n, ω (i,k)) / n))

def stationSurveyTarget (c : Constants) : Fin 4 → ℝ :=
  ![c.G,c.G,c.G,c.kappa]

/-- The true launch bills and strict phase margins belong to the
chosen settings, independently of the number of copies. -/
def StationSurveyLaunch (w : Field x) (p q f : Test) (e : TT) (a t L B : ℝ) : Prop :=
  (∀ i, let u := stationSurveyPulses p q f e a i
    phaseMargin w L t u.1 u.2) ∧ 0 < tensorContrast w f e a t L ∧
  ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
      fairSign i • momentumPulse p + fairSign j • momentumPulse q],
    let v := launch w (a • z) L
    v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B*L*a^2

/-- The gain is positive before squaring. The three determinations
of G and the gain share one success event and one sample count. -/
theorem stationSurveyTrials (measured : MeasuredG w c.G) (signed : Canonical.signedTensor w)
    {p q f : Test} {e : TT} (hd : calibrationData p q f e) :
    ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ y in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let a := y.1
      let t := y.2
      0 < a ∧ 0 < t ∧ ∀ᶠ L in atTop,
        let ν := stationSurveyLaw w p q f e a t L
        0 < L ∧ StationSurveyLaunch w p q f e a t L B ∧ IsProbabilityMeasure ν ∧
        ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
          let g := stationSurveyEstimate c p q f e a t L n
          0 < n ∧ Measurable g ∧ ∃ E, MeasurableSet E ∧ ν.real Eᶜ ≤ δ ∧
            ∀ ω ∈ E, 0 < g ω 3 ∧ ∀ i, |g ω i - stationSurveyTarget c i| < ε := by
  obtain ⟨B,hB,settings⟩ := stationSurveySettings measured signed hd
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [settings ε hε] with y hy
  obtain ⟨ha,ht,launches⟩ := hy
  let a := y.1
  let t := y.2
  refine ⟨ha,ht,?_⟩
  filter_upwards [launches] with L hL
  obtain ⟨hL,scalar,tensor,energy,hScalar,hTensor,sign,gain,bills⟩ := hL
  have margins (i : Phase) : let u := stationSurveyPulses p q f e a i
      phaseMargin w L t u.1 u.2 := by
    rcases i with _ | ⟨i,j,_|_⟩
    · exact tensor
    · exact (scalar i j).2
    · exact (scalar i j).1
  let μ := stationSurveyDials w p q f e a t L
  let m := fun i => ∫ z, z ∂μ i
  obtain ⟨prob,intg,hm,phases⟩ := stationSurveyDials_law w p q f e a t L
    (bills false false (momentumPulse p) (List.mem_cons_self ..)).1 margins
  let : ∀ i, IsProbabilityMeasure (μ i) := prob
  have hν : IsProbabilityMeasure (stationSurveyLaw w p q f e a t L) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun j : Dial × ℕ => μ j.1))
    infer_instance
  refine ⟨hL,⟨margins,sign,bills⟩,hν,?_⟩
  let read := stationSurveyRead c p q f e a t L
  let z (i : Phase) := let u := stationSurveyPulses p q f e a i
    phaseProbe w L t u.1 u.2
  have data : stationSurveyData m = (rawMean x.D.energy (launch w (a • momentumPulse p) L),z) :=
    Prod.ext hm (funext fun i => (phases i).1)
  have physical : read (stationSurveyData m) =
      ![weighed w p a L, timedScalar w p q a t L, timedTensor w f e a t L,
        2*tensorContrast w f e a t L/(a^2*t*forcePair f e)] := by
    rw [data]
    rfl
  have signedGain : 0 < read (stationSurveyData m) 3 := by
    rw [physical]
    exact div_pos (mul_pos two_pos sign)
      (mul_pos (mul_pos (sq_pos_of_pos ha) ht) hd.2.2.2.2.2)
  have close (i : Fin 4) : |read (stationSurveyData m) i - stationSurveyTarget c i| < ε := by
    rw [physical]
    fin_cases i
    · exact energy
    · exact hScalar
    · exact hTensor
    · exact gain
  have assemble : Continuous stationSurveyData := by
    unfold stationSurveyData
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  obtain ⟨readMeas,regular⟩ := stationSurveyRead_regular c p q f e a t L
  have near : ContinuousAt (read ∘ stationSurveyData) m := by
    apply ContinuousAt.comp (f := stationSurveyData) _ assemble.continuousAt
    rw [data]
    exact regular _ (fun i => (phases i).2)
  let U := {v : Dial → ℝ | 0 < read (stationSurveyData v) 3 ∧
    ∀ i, |read (stationSurveyData v) i - stationSurveyTarget c i| < ε}
  have hU : U ∈ 𝓝 m := by
    have coord (i : Fin 4) : ContinuousAt (fun v => read (stationSurveyData v) i) m :=
      continuousAt_pi.mp near i
    refine Filter.inter_mem ((coord 3).eventually (lt_mem_nhds signedGain)) ?_
    refine eventually_all.mpr fun i => ?_
    exact ((coord i).sub continuousAt_const).abs.eventually (gt_mem_nhds (close i))
  intro δ hδ
  filter_upwards [eventually_gt_atTop 0,stationSurveyEvent μ intg hU hδ] with n hn event
  have avg : Measurable (fun ω : Dial × ℕ → ℝ => fun i : Dial =>
      (∑ k ∈ Finset.range n, ω (i,k)) / n) :=
    measurable_pi_iff.mpr fun i =>
      (Finset.measurable_sum _ (fun k _ => measurable_pi_apply (i,k))).div_const _
  exact ⟨hn,readMeas.comp (assemble.measurable.comp avg),event⟩

end QG.Scalar.Measurements.Stations
