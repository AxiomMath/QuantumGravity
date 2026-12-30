import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFiniteGraph
import QG.Spectral.PowerLimits

/-! The graph price of either physical local colour on the original window. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The physical-time local flows transport each fixed power on the full
signed unit interval, with a price uniform in the positive dilation. -/
theorem broad_local_power {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) :
    ∀ b : Bool, ∃ (G : Spectrum completedHilbert) (V : ℝ → Unitary completedHilbert completedHilbert),
      Stone G (fun s => V (-s*c.hbar)) ∧
      (∀ n v, finiteCount (base c) n v → Graph G.operator v ((F b).row n v)) ∧
      ∀ m : ℕ, ∃ K ≥ (1 : ℝ), ∀ {l : ℝ}, 0 < l →
        RareReturnOrderedPowerFlow (completedSectors.fock (l*c.hbar)).energy V m K := by
  obtain ⟨U, Y, V, hU, hY, hV, _, hCap, _⟩ := QG.Scalar.Laboratory.newton_local_number Z
  obtain ⟨_, _, U', hU', hRow⟩ := hF
  have hEq : U' = U := by
    funext i j n
    apply ContinuousLinearMap.ext
    intro v
    exact ext_inner_left ℂ fun u => (hU' i j n u v).trans (hU i j n u v).symm
  subst U'
  obtain ⟨B, hB, hStep⟩ := QG.Scalar.Laboratory.newton_local_prefix Z U hU
  intro b
  let i : Fin 2 := if b then 1 else 0
  let w := Z.window
  have hWidth : 0 < 2*w.C₁+1 := by linarith [w.energy, c.quantum]
  obtain ⟨G, hWave, hGraph⟩ := poleColour_windowGraph cube c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 completedSectors Z.start
    w.J w.stage w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
    (U i) (hU i) (Y i) (V i) (hY i) (hV i)
  refine ⟨G, V i, stoneOfGroup G ?_, ?_, ?_⟩
  · intro s v
    rw [hWave, neg_mul, neg_neg, mul_div_cancel_right₀ _ c.quantum.ne']
  · intro n v hv
    obtain ⟨z, hz, hLim, _⟩ := QG.Scalar.Laboratory.newton_local_closure c w.d w.J i hWidth
      (QG.Scalar.Laboratory.newtonLocalPrefix w U i) G hB hGraph (fun M k => (hStep i M k).2) n v hv
    have hSame : z = (F b).row n v := tendsto_nhds_unique hLim (hRow b n v hv)
    exact hSame ▸ hz
  · intro m
    obtain ⟨K, hK, hPower⟩ := idealColourFinite_scaledFlows_through cube (ramp c)
      (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w Z.start hCap
      completedSectors U hU m
    refine ⟨K, hK, ?_⟩
    intro l hl t ht u y hu
    let E := (completedSectors.fock (l*c.hbar)).energy
    have hInner (M : ℕ) : E.graphBound m (Y i M (-t/c.hbar) u) (K*‖y‖) := by
      refine powerLimitBound (A := fun _ : ℕ => E) (l := atTop)
        (xᵢ := fun k => idealColourFiniteGroup w completedSectors U i M k t u)
        (fun _ => tendsto_const_nhds) (Nat.cast_nonneg m) ?_ ?_
      · simpa only [idealColourFiniteGroup_apply, idealColourFinitePrefix] using hY i M (-t/c.hbar) u
      · exact (Eventually.of_forall fun k => hPower hl i M k m le_rfl t ht hu).frequently
    exact powerLimitBound (A := fun _ : ℕ => E) (fun _ => tendsto_const_nhds) (Nat.cast_nonneg m)
      ((hV i u).tendsto_at t) (Eventually.of_forall hInner).frequently

end QG.Scalar.Dynamics.Radiation
