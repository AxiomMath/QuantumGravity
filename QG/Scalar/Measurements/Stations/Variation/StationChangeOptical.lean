import QG.Scalar.Measurements.Stations.Variation.StationChangeBall
import QG.Scalar.Measurements.Stations.Variation.StationChangeBound
import QG.Scalar.Measurements.Stations.Variation.StationChangeRead
import QG.Scalar.Measurements.Stations.Variation.StationChangeScale
import QG.Scalar.Measurements.Stations.Variation.StationChangeSplit

/-! On the initial ball the metric contribution to a change of physical
probe is Lipschitz in ordinary amplitude, uniformly over finite lists. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}

/-- The remaining integral pairs the change of the master value with the
velocity of the reference solution. Both probes use the original radius
on the equator, even when their areal radii differ. -/
theorem StationOpticalPair.changeMetric (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (u v : Param × QuotientPoint → ℝ)
    (W : ↥(closedBall p B.r) → Label → ModeIndex → QuotientPoint → ℝ)
    (hW : ∀ θ, let u₀ := fun s => u (θ.val,s)
      let v₀ := fun s => v (θ.val,s)
      StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ d (-b) (fun a => F (θ.val,a)) u₀ v₀ (W θ)) :
    ∀ L > (0:ℝ), ∃ M > (0:ℝ),
      ∀ {N : ℕ} {Q : ℝ} {a : ↥(closedBall p B.r) → Amp}
        {J : ↥(closedBall p B.r) → ModeIndex → QuotientPoint → ℝ},
      0 ≤ Q → StationVarySynthesis c b W N L Q a J →
      ∀ θ φ, ∀ w, ∀ S : Finset ModeIndex,
        |(∑ m ∈ S, stationVaryPair b (W θ-W φ) (J φ) w m) -
          ∑ m ∈ S.filter (fun m => m.type = .odd), ∫ r in (0:ℝ)..b,
            (W θ w m (0,r) - W φ w m (0,r)) * stationWaveTime (J φ m) 1 (0,r)| ≤
          M * Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt Q * normAmp (amplitude c.hbar w) := by
  intro L hL
  let D := closedBall p B.r
  let K (θ : D) := stationChangeScale e (B.z θ.val)
  let Z := Real.sqrt (c.gamma*c.hbar)
  have hZ : 0 < Z := Real.sqrt_pos.mpr (mul_pos (QG.Geometry.gamma_pos c) c.quantum)
  have hb := B.spans.1
  have hε : b < ε := by linarith only [hb,A.lengths.1,A.lengths.2]
  obtain ⟨R,hR,hK,hDiff⟩ := A.changeScale
  obtain ⟨T,hT,hBall⟩ := stationChange_ball c hb
  refine ⟨4*R*Real.sqrt T*Real.sqrt (2*L)/Z,by positivity,?_⟩
  intro N Q a J hQ h θ φ w S
  let U := S.filter fun m => m.type = .odd
  have hOdd : ∀ m ∈ U, m.type = .odd := fun _ hm => (Finset.mem_filter.mp hm).2
  let f (σ : D) (m : ModeIndex) (r : ℝ) := stationWaveTime (W σ w m) 1 (0,r)
  let M (m : ModeIndex) := stationChangeMixed modes m (stationChangeMetric c w)
  let Y (m : ModeIndex) := stationChangeShear modes m (stationChangeMetric c w)
  have hWard (σ : D) := (hW σ).1.restrict A.lengths.1.le (neg_nonpos.mpr hb.le)
  obtain ⟨hCont,hPair⟩ := stationChange_split hb (hWard θ) (hWard φ) (h.slice φ) w S
  obtain ⟨hInt,hCost⟩ := hBall w modes U hOdd
  have hForm : StationVaryForm b (J φ) 0 0 (L*N*Q) := by
    simpa using h.reference φ 0 (by decide) 0 (by decide)
  have hScale (σ : D) (r : ℝ) (hr : r ∈ Icc 0 b) :=
    (hK σ.val σ.property r hr).imp_right And.left
  have hRead (σ : D) (m : ModeIndex) (hm : m ∈ U) :
      ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => Y m s / (K σ s)^2) r ∧
        f σ m r = -(Real.sqrt (angular m/(angular m-2)) * (angular m-2) / Z) *
          (M m r / K σ r - r * K σ r * deriv (fun s => Y m s / (K σ s)^2) r) := by
    have hSlice := A.patch.slice σ.val (A.covers σ.property)
    rw [← B.label σ.val (B.covers σ.property)] at hSlice
    obtain ⟨X⟩ := hSlice
    exact (hW σ).2.changeRead X E hLift hRadius (A.incoming σ.val σ.property)
      A.lengths.1 hε w m (hOdd m hm)
  have hBound := stationChange_bound hb (mul_nonneg hR.le (norm_nonneg (θ.val-φ.val))) hZ
    U hOdd M Y (f θ) (f φ) (J φ) (h.slice φ) hForm (K θ) (K φ) (hScale θ) (hScale φ)
    (fun r hr => (hDiff θ.val θ.property φ.val φ.property r hr).imp_right And.left)
    hInt hCost hCont (hRead θ) (hRead φ)
  rw [hPair, sub_right_comm, sub_self, zero_sub, abs_neg]
  refine hBound.trans_eq ?_
  have hAmp : 0 ≤ normAmp (amplitude c.hbar w) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul hT.le, Real.sqrt_sq hAmp, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by positivity : 0 ≤ L * (N:ℝ)), Real.sqrt_mul hL.le,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

end QG.Scalar.Measurements.Stations
