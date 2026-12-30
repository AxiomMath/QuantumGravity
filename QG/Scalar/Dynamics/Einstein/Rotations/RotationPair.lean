import QG.Scalar.Dynamics.Einstein.Rotations.RotationPass
import QG.Scalar.Dynamics.Radiation.Shares.BroadActiveForward

/-! Only joint-column prices on the forward entrance are needed for
the signed fitted trajectory. Both errors are evaluated there. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

def RotationPrices (j : ℕ → ℕ) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  RotationPrice c L (broadFrameLabel c L x) (fun _ v => ‖Z.inner.map v - Q.U₀.map v‖) ∧
    RotationPrice c L (broadFrameLabel c L x) (fun n v =>
      let G : Unitary completedHilbert completedHilbert := Q.Ug.map
      ‖G v - openingRaw Y (j n) v‖)

theorem rotation_prices (h : BroadForwardPrices Q j L x) : RotationPrices Q j L x :=
  ⟨h.1.2,h.2.2⟩

theorem RotationPrices.pair (h : RotationPrices Q j L x) (hL : Tendsto L atTop atTop) :
    let U : Unitary completedHilbert completedHilbert := (Z.regular (Q.U₀.inverse.trans Q.Ug)).map
    RotationPrice c L (broadFrameLabel c L x) (fun n w => ‖U w - openingRaw Y (j n) w‖) := by
  intro U v hv p hp
  filter_upwards [h.1 v hv (p+1) (by positivity),h.2 v hv (p+1) (by positivity),
    hL.eventually_ge_atTop 2] with n hl hg hn
  let u : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
  let G : Unitary completedHilbert completedHilbert := Q.Ug.map
  let F : Unitary completedHilbert completedHilbert := Q.U₀.map
  let R : Unitary completedHilbert completedHilbert := Z.inner.map
  have hLocal : ‖U u - G u‖ = ‖R u - F u‖ := by
    change ‖G (F.symm (R u)) - G u‖ = _
    rw [← map_sub, G.norm_map, ← F.norm_map, map_sub, F.apply_symm_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub (U u) (G u) (openingRaw Y (j n) u)).trans ?_
  rw [hLocal]
  exact (add_le_add hl hg).trans (broadVacuum_error_sum hn)

/-- At negative time the comparison is made after both reversed
colour arcs. The same physical dyad meets the resulting input. -/
theorem rotation_pair_side
    (hδ : 0 < δ) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L b x)
    (hLarge : BroadFrequencyLarge S.design.windows L x)
    (hNear : ∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (x n))^2
      d/2 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 2*d)
    (hUpper : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n)
    (hPass : BroadProfilePass C Z.window δ S.blocks.a j sign L x y) :
    let p := if sign then x else y
    BroadEntry c L b p ∧ BroadFrequencyLarge S.design.windows L p ∧
      ∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (p n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d := by
  cases sign
  · obtain ⟨hA,hj⟩ := broad_meeting_upper (c := c) hUpper
    obtain ⟨hy,hDrift⟩ := hPass.guard Z.scheduled hδ S.fit.region.a_pos hL hA hj hLarge
    refine ⟨hPass.entry Z.scheduled hL hx,hy,?_⟩
    filter_upwards [hNear,hDrift (1/2) (by norm_num),hL.eventually_ge_atTop 0] with n hm he hl
    obtain ⟨h₀,h₁⟩ := abs_le.mp he
    change L n * xNorm 0 (toEnergy c (y n))^2 / 4 ≤ c.mass*r (j n) ∧
      c.mass*r (j n) ≤ 4*(L n * xNorm 0 (toEnergy c (y n))^2)
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₀ hl,
      mul_le_mul_of_nonneg_left h₁ hl,hm.1,hm.2]
  · refine ⟨hx,hLarge,?_⟩
    filter_upwards [hNear,hL.eventually_ge_atTop 0] with n hm hl
    have hd : 0 ≤ L n * xNorm 0 (toEnergy c (x n))^2 := mul_nonneg hl (sq_nonneg _)
    change L n * xNorm 0 (toEnergy c (x n))^2 / 4 ≤ c.mass*r (j n) ∧
      c.mass*r (j n) ≤ 4*(L n * xNorm 0 (toEnergy c (x n))^2)
    constructor <;> linarith only [hd,hm.1,hm.2]

end QG.Scalar.Dynamics.Einstein
