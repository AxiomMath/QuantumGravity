import QG.Scalar.Fields.Newton.Profiles.NewtonRays
import QG.Scalar.Laboratory.NewtonDirectBill
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowEnergyPhase
import QG.Scalar.Laboratory.NewtonOpeningPhase

/-! The seven bounded Weyl readings, the weighed pulse and the physical bills. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry (ShortSignedEntrance)
open private newtonFlowPhase_eventually_small from QG.Scalar.Laboratory.NewtonOpeningPhase

variable {c : Constants} {x : Realized c}

/-- The one-wait estimates are requested only at the seven prescribed
trials in the short signed entrance of the selected evolution. -/
def NewtonTrialFits {C : Chart c} (e : Canonical.Evolution C) (T : History → Tangent)
    (δ : ℝ) (fit : Label → Label → ℝ → Prop) : Prop :=
  ∀ b q f E, calibrationData b q f E →
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      0 < y.1 → 0 < y.2 → ∀ z h, Fields.NewtonTrial b q f E z h →
        ShortSignedEntrance e T (y.1 • z) δ y.2 → fit (y.1 • z) h y.2

/-- The stronger first-graph comparison of the Newton rays supplies the
low-energy tail test at the same seven settings. -/
theorem newton_low_fit_of_comparison {w : Field x} {e : Canonical.Background x}
    {T : History → Tangent} {δ : ℝ} {S : Sectors x.H}
    (fit : NewtonTrialFits e T δ (Fields.NewtonOneWaitComparison w e S)) :
    NewtonTrialFits e T δ (NewtonLowEnergyFit w e S) := by
  intro p q f E hCal
  filter_upwards [fit p q f E hCal] with y hy ha ht z h hz he
  apply NewtonOrdinaryFit.toLowEnergyFit
  intro η hη
  have err : Tendsto (fun L : ℝ => (L^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).inv_tendsto_atTop
  filter_upwards [hy ha ht z h hz he η hη, err.eventually_le_const hη] with L hv hL
  obtain ⟨g, v, r, a, hg, ha, hr, hn, hs, hm⟩ := hv
  exact ⟨g, v, r, a, hg, ha, hr, hn, hs, hm.trans hL⟩

variable (w : Field x) (e : Canonical.Background x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {T : History → Tangent} (hT : Canonical.Linearizes e T)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 e.small)
    (fit : NewtonTrialFits e T δ (NewtonLowEnergyFit w e S))

include hx hT hδ fit

/-- At the original product filter, transport the bounded readings from
the seven fitted columns. The same flow gives every phase margin. -/
theorem newton_timing_limits_of_low_fit {p q f : Test} {E : TT}
    (hCal : calibrationData p q f E) :
    ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      NewtonTimingLimits w p q f E y.1 y.2 (newtonFlowPhase e y.2) := by
  have phase (z h : Label) (hz : Fields.NewtonTrial p q f E z h) :
      ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
        NewtonPhaseLimit w y.2 (y.1 • z) h (newtonFlowPhase e y.2 (y.1 • z) h) := by
    filter_upwards [Fields.newton_rays_entrance e hT p q f E hδ, fit p q f E hCal,
      newtonFlowPhase_eventually_small e z h] with y hy hf hsmall
    exact ⟨hsmall, phaseProbe_tendsto_of_low_energy_fit w e A S B hx hz.commuting
      (hf hy.1 hy.2.1 z h hz (hy.2.2 z h hz))⟩
  have pair (i j : Bool) := phase _ _ (.inl ⟨i,j,rfl,rfl⟩)
  have ref (j : Bool) := phase _ _ (.inr (.inl ⟨j,rfl,rfl⟩))
  have tensor := phase _ _ (.inr (.inr ⟨rfl,rfl⟩))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i),
    eventually_all.mpr ref, tensor] with y hp hr ht
  refine ⟨fun i j => ?_, ht⟩
  simpa only [smul_add, mul_smul] using And.intro (hp i j) (hr j)

/-- With the upper form, only the inner radial momentum pulse needs a
mean limit. The controlled terminal tails suffice for both signed forces. -/
theorem newton_calibration_of_low_fit {F : Factors x} (hf : Assigned x F)
    {C : ℝ} (hC : 0 ≤ C)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (mean : ∀ p : Test, radialTest p → ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • momentumPulse p) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • momentumPulse p)))) :
    MeasuredG w c.G ∧ Canonical.signedTensor w :=
  newton_calibration_of_limits w
    (fun _ _ _ _ hCal => newton_calibration_timing_of_flow w e hCal
      (newton_timing_limits_of_low_fit w e A S B hx hT hδ fit hCal))
    (fun p _ _ _ hCal => mean p hCal.1)
    (fun p q f _ _ => newton_charge_of_ray_bills
      (newton_direct_ray_bill_of_form hf w A S B hx hC form) p q f)

end QG.Scalar.Laboratory
