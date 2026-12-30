import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCap
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseBall
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherDilation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherEdge

/-! `sp:II:dy:bias`. Uniform higher derivatives of the physical Taylor and Gram inputs for
the two ordered copies. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private edge_parameters from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Only the scalar mass must be on the saturation interval. The
higher derivatives can have arbitrary fixed bounds depending on R
and k. The cap on a precedes both choices. -/
theorem orbit_higher_physical (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ {R : ℝ}, 1 ≤ R → ∀ k : ℕ, ∃ D > (0:ℝ),
    ∀ᶠ i : ℕ in atTop, ∀ (hi : S.blocks.trialPower ≤ i) {L : ℝ} (hl : 0 < L),
      L/scale i ∈ Icc 1 R → ∀ z : E, ‖z‖ ≤ newtonPhaseRadius c S.blocks.a →
      L/scale i * strongFree z ≤ 2*(c.mass*S.blocks.a) → ∀ {q : ℝ}, 1 ≤ q →
      let P := trial.stages
      let j := S.design.windows.stage (scale i)
      let hj := (P.onset i hi).choose
      let p := (P.words ⟨j,hj⟩).saturation
      let T := newtonPhaseDilation (div_pos hl (by unfold scale; positivity : 0 < scale i))
      let w y := newtonPhysicalEdge c S.blocks.a (P.start.trans hj) (P.lower j hj)
        (P.upper j hj) (P.widths j hj) (T y) q
      let B := D / b j
      |(w z).1| ≤ P.b₀ * S.blocks.a^3 ∧
        NewtonKernelJets k z (fun y => p.eval (w y).1) D D D ∧
        NewtonKernelJets k z (fun y => (w y).2.1) D D D ∧
        NewtonKernelJets k z (fun y => (w y).2.2) B B B := by
  obtain ⟨r,K,hr,hK,edge⟩ := orbit_higher_edge c
  obtain ⟨a₀,ha₀,cap⟩ := newton_energy_cap c hr hK zero_lt_one
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha R hR k
  let a := S.blocks.a
  let t := 4 * Real.sqrt (c.mass*a)
  have hp : 0 < a := S.blocks.a_pos
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr trial.bounds.scale_pos)
  obtain ⟨_,_,_,hSmall,hBudget,hCap,_⟩ := cap ⟨hp,ha⟩ trial.stages trial.controls
  obtain ⟨D,hD,hEdges⟩ := edge k
  obtain ⟨C,hC,hPull⟩ := orbit_higher_dilation hR k
  have hStage : Tendsto (fun i => S.design.windows.stage (scale i)) atTop atTop :=
    S.design.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hReserve := tendsto_inv_atTop_zero.comp (trial.unbounded.comp hStage)
  have hBias := (edge_parameters a hStage).2
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hStage.eventually_ge_atTop (k+2),(trial.width.comp hStage).eventually_ge_atTop 1,
    hBias.eventually_le_const ht,hReserve.eventually_le_const ht] with i hk hWidth hβ hb
  intro hi L hl hs z hz hMass q hq P j hj p T w B
  have hBall : ‖T z‖ ≤ t := (newton_phase_ball c hp hs.1 hz hMass).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  let J : {j : ℕ // P.first ≤ j} := ⟨j,hj⟩
  have hSat (n : ℕ) (hn : n ≤ j) (u : ℝ)
      (hu : u ∈ Icc (-(P.b₀*a^3)) (P.b₀*a^3)) :
      |iteratedDeriv n p.eval u - iteratedDeriv n id u| ≤ Real.exp (-8*(j:ℝ)^4)*(P.b₀*a^3) := by
    have h := (P.words J).saturation_jets n hn u hu
    simp only [mul_assoc] at h
    exact h
  obtain ⟨raw,sat,unit,reserve⟩ := hEdges (P.start.trans hj) (P.lower j hj) (P.upper j hj)
    hWidth ht hSmall hBudget hCap hk hβ hb p (P.words J).saturation_zero hSat hq (T z) hBall
  refine ⟨raw,hPull hs.1 hs.2 (z := z) sat.1 sat.2,
    hPull hs.1 hs.2 (z := z) unit.1 unit.2,?_⟩
  have h := hPull hs.1 hs.2 (z := z) reserve.1 reserve.2
  rw [← mul_div_assoc] at h
  exact h

end QG.Scalar.Dynamics.Einstein
