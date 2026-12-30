import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourUniform

/-! Differentiate the signed exact evolution in the phase-corrected frame.
The scalar and the Stone line cancel at the original time and displacement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private group_zero from QG.Boson.Propagation

variable {l δ a t : ℝ} {j : ℕ} {b : Bool} {G : Spectrum completedHilbert}
    {W : ℝ → Auto} {y g : ℝ → Amp} {α θ : ℝ → ℝ}

/-- Use the physical unitary on the entire interval between the two
signed dates, including both moving phases. -/
def broadArcFlow (c : Constants) (l : ℝ) (y : ℝ → Amp) (θ : ℝ → ℝ)
    (W : ℝ → Auto) (r s : ℝ) : Auto :=
  let A (q : ℝ) := broadPhased (pulseLabFrame (base c) completedSectors l
    (broadLabel c l y q)) (θ q)
  ((A r).trans (W ((-1/c.hbar)*(s-r)))).trans (A s).symm

theorem broad_arc_zero (hW : Stone G W) (r : ℝ) (v : completedHilbert.E) :
    broadArcFlow c l y θ W r r v = v := by
  simp only [broadArcFlow,LinearIsometryEquiv.trans_apply,sub_self,mul_zero,
    group_zero (response_stone_group hW),LinearIsometryEquiv.symm_apply_apply]

theorem broad_arc_exit (hθ : θ 0 = 0) (W : ℝ → Auto) (v : completedHilbert.E) :
    let A (q : ℝ) : Auto := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
    broadPhased (broadArcFlow c l y θ W 0 t) (θ t) v =
      ((A 0).trans (W ((-1/c.hbar)*t)) |>.trans (A t).symm) v := by
  intro A
  apply (A t).injective
  let T (q : ℝ) := broadPhased (A q) (θ q)
  have h₀ : T 0 v = A 0 v := by
    change cis (θ 0) • A 0 v = A 0 v
    simp [hθ,cis]
  change A t (cis (θ t) • (T t).symm (W ((-1/c.hbar)*(t-0)) (T 0 v))) =
    A t ((A t).symm (W ((-1/c.hbar)*t) (A 0 v)))
  rw [map_smul,LinearIsometryEquiv.apply_symm_apply,sub_zero,h₀]
  exact (T t).apply_symm_apply _

private theorem broad_arc_cancel {H : Hilbert} {κ α d : ℝ} {x p q u v : H.E}
    (h : κ • (p-q) = u + α • v) :
    (Complex.I * (κ:ℂ)) • q + Complex.I • (u + d • v) +
      (Complex.I * ((α-d:ℝ):ℂ)) • v - (Complex.I * (κ:ℂ)) • x =
      (-(Complex.I * (κ:ℂ))) • (x-p) := by
  have he : u = (κ:ℂ) • (p-q) - (α:ℂ) • v := by
    rw [Complex.coe_smul,Complex.coe_smul,h,add_sub_cancel_right]
  rw [he,Complex.ofReal_sub,← Complex.coe_smul d]
  module

/-- After pulling the residual back from the laboratory, the only
remaining term is the difference from the full translated contact. -/
theorem broad_arc_derivative (hW : Stone G W)
    (hc : BroadColourCentre C w δ a j b l t y g α)
    (hθ : BroadColourPhase c l t y g α θ)
    {s q : ℝ} (hq : q ∈ uIcc 0 t) {v : ℝ → completedHilbert.E}
    {z : CoreE} (he : v q = z.1) {P Q : EndE}
    (hLine : BroadLinearPart c P Q (α q) (g q))
    (hv : HasDerivAt v ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • (Q z).1) q)
    {x : completedHilbert.E}
    (hG : let T := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
          Graph G.operator (T z.1) (T x)) :
    HasDerivAt (fun u => broadArcFlow c l y θ W u s (v u))
      (broadArcFlow c l y θ W q s ((-(Complex.I * ((-1/c.hbar:ℝ):ℂ))) • (x-(P z).1))) q := by
  obtain ⟨A,u,hA,hu,hPart⟩ := hLine.2 z
  have hE := movingCorePower_graph Ec 1 z
  rw [Nat.cast_one] at hE
  have hD := broad_moving_differential (base c) completedSectors (completedSectors.scaling l)
    hW (-1/c.hbar) s q hc.label (hc.velocity q hq).1 (hc.velocity q hq).2
    (hc.derivative q hq) (hc.weighted q hq) (hc.weightedDerivative q hq)
    (hθ.2 q hq) hv (a := x) hA (he.symm ▸ hE) (he.symm ▸ hu) (he.symm ▸ hG)
  dsimp only at hD
  rw [he] at hD
  erw [broad_arc_cancel (x := x) (d := (pairAmp (broadLabel c l y q) (g q)).im) hPart] at hD
  let F := broadPhased (pulseLabFrame (base c) completedSectors l (broadLabel c l y s)) (θ s)
  exact (F.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    q hD

end QG.Scalar.Dynamics.Radiation
