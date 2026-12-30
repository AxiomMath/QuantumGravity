import QG.Scalar.Measurements.Stations.Variation.StationChangeOptical
import QG.Scalar.Measurements.Stations.Variation.StationMomentumBound

/-! The change of the physical probe on the original radial and angular tests. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}

/-- The metric and momentum contributions give one uniform bound for the change
of the physical probe paired against the reference tests. -/
theorem StationOpticalPair.moving (A : StationOpticalPair B d ε cap O F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (u v : Param × QuotientPoint → ℝ)
    (W : ↥(closedBall p B.r) → Label → ModeIndex → QuotientPoint → ℝ)
    (hW : ∀ θ, let u₀ := fun s => u (θ.val,s)
      let v₀ := fun s => v (θ.val,s)
      StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ d (-b) (fun a => F (θ.val,a)) u₀ v₀ (W θ))
    (hRead : ∀ θ w m, m.type = .odd → ∀ r ∈ Ioo 0 b, W θ w m (0,r) =
      (2*c.gamma / Real.sqrt (c.gamma*c.hbar)) * stationMomentumValue Barriers.modes m
        (stationChangeScale e (B.z θ.val)) (stationMomentumRate E (B.z θ.val) w) r) :
    ∀ L > (0:ℝ), ∃ M > (0:ℝ),
      ∀ {N : ℕ} {Q : ℝ} {a : ↥(closedBall p B.r) → Amp}
        {J : ↥(closedBall p B.r) → ModeIndex → QuotientPoint → ℝ},
      0 ≤ Q → StationVarySynthesis c b W N L Q a J →
      ∀ θ φ, ∀ w, ∀ S : Finset ModeIndex,
        |∑ m ∈ S, stationVaryPair b (W θ-W φ) (J φ) w m| ≤
          M * Real.sqrt N * ‖θ.val-φ.val‖ * Real.sqrt Q * normAmp (amplitude c.hbar w) := by
  intro L hL
  obtain ⟨K,hK,hMetric⟩ := A.changeMetric E hLift hRadius u v W hW L hL
  obtain ⟨P,hP,hMomentum⟩ := A.momentumBound E hRadius
  let Z := 2*c.gamma / Real.sqrt (c.gamma*c.hbar)
  refine ⟨K + |Z| * P * Real.sqrt (2*L), ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg hK (by positivity)
  intro N Q a J hQ h θ φ w S
  let U := S.filter fun m => m.type = .odd
  have hOdd (m : ModeIndex) (hm : m ∈ U) : m.type = .odd := (Finset.mem_filter.mp hm).2
  let X := ∑ m ∈ S, stationVaryPair b (W θ-W φ) (J φ) w m
  let Y := ∑ m ∈ U, ∫ r in (0:ℝ)..b,
    (W θ w m (0,r) - W φ w m (0,r)) * stationWaveTime (J φ m) 1 (0,r)
  have hForm : StationVaryForm b (J φ) 1 2 (L*N*Q) := by
    simpa using h.reference φ 1 le_rfl 2 (by decide)
  have hY : |Y| ≤ (|Z| * P * Real.sqrt (2*L)) * Real.sqrt N *
      ‖θ.val-φ.val‖ * Real.sqrt Q * normAmp (amplitude c.hbar w) := by
    refine (hMomentum (h.slice φ) hForm θ.val θ.property φ.val φ.property w Barriers.modes U hOdd
      Z (fun m r => W θ w m (0,r)) (fun m r => W φ w m (0,r))
      (fun m hm r hr => hRead θ w m (hOdd m hm) r hr)
      (fun m hm r hr => hRead φ w m (hOdd m hm) r hr)).trans_eq ?_
    rw [← mul_assoc 2, ← mul_assoc 2, Real.sqrt_mul (by positivity : 0 ≤ 2*L*N),
      Real.sqrt_mul (by positivity : 0 ≤ 2*L)]
    ring
  calc
    |X| = |(X - Y) + Y| := by rw [sub_add_cancel]
    _ ≤ |X - Y| + |Y| := abs_add_le _ _
    _ ≤ _ := add_le_add (hMetric hQ h θ φ w S) hY
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
