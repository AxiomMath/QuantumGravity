import QG.Scalar.Dynamics.Einstein.Transport.OrbitConeWait
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleChanges
import QG.Scalar.Fields.Newton.Activation.HighSelectedInactive
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! The high clock beside the free cone at moving signed dates.
The comparison on the laboratory input applies to every joint
column at reference radius one. At the particle cut the leading
implementer is the free one, with zero correction at every order. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Witness Recognition QG.Approximation Scattering Canonical
open RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096


def OrbitConeFlight {c : Constants} {x : Realized c} (f : Factors x) (S : Sectors x.H)
    (W : Windows) : Prop :=
  ∀ {L t : ℕ → ℝ} {y : ℕ → Amp}, Tendsto L atTop atTop →
    (∃ B : ℝ, ∀ᶠ n in atTop, |t n| ≤ B) → BroadLabels c L y → BroadIntervals c W L y →
    (∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d - ‖L n • flux (y n)‖ ≤ L n^(95/100:ℝ)) →
    CutExpansion S c.hbar L
      (fun n => particleFlight f S (L n) (t n) (y n) (freeFlight (t n) (y n)))
      (fun n => freeCutTangent (t n))

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)

local notation "ops" => RadialRegistration.operating S.core o

include trial hU hr in
set_option backward.isDefEq.respectTransparency false in
theorem orbit_cone_selected :
    OrbitConeFlight (D.factors F p ops) completedSectors S.design.windows := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  let x := D.final F p ops
  let f := D.factors F p ops
  have hF : x.F = completedSectors.fock c.hbar := rfl
  intro L t y hL hTime hy hI hGap
  apply particle_flight_free hF
  intro v hv a _
  obtain ⟨k,hk⟩ := exists_nat_gt (a+1)
  have hWait := orbit_cone_wait S trial (σ := S.core.fullSignedComparisonData)
    (pack := S.core.fullSignedPackets) R₀ hFlat rfl hL hy hI (broad_joint_inputs c hL hv) t hTime k
  refine ⟨fun n => v n - v n,hv.sub hv,?_⟩
  filter_upwards [hWait,hGap,hy.smooth,hL.eventually_ge_atTop 1] with n hWait hn hy hl
  let g := L n • toAmp c (y n)
  have hg : Amplitude g := line_valid hy.2 _
  have hPos := zero_lt_one.trans_le hl
  let z := completedSectors.scaling (L n) (completedSectors.displacement g (v n))
  have hLab : ‖f.radial.symm (x.F.free (L n * t n) (f.radial z)) -
      x.F.free (L n * t n) z‖ ≤ (L n^k)⁻¹ * L n := hWait hn.1 hn.2
  rw [← f.radial.norm_map (_ - _),map_sub,LinearIsometryEquiv.apply_symm_apply] at hLab
  rw [sub_self,smul_zero,sub_zero,responseParticleStep_eq_softMovingClock]
  change ‖softMovingClock f completedSectors (L n) (t n) g (v n) - x.F.free (t n) (v n)‖ ≤ _
  rw [softMovingClock_sub_free_norm f completedSectors hF hPos (t n) hg]
  refine hLab.trans ?_
  calc
    _ = L n ^ (-(k : ℝ) + 1) := by
      rw [Real.rpow_add hPos,Real.rpow_neg hPos.le,Real.rpow_natCast,Real.rpow_one]
    _ ≤ L n ^ (-a) := Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hk])

end QG.Scalar.Dynamics.Einstein
