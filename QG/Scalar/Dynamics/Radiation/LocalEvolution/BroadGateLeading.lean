import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGatePrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGateLeading

/-! Leading approximation on the common gated orbit. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {b : Bool} {l d p R D : ℝ} {I : Finset (Set ℝ)} {H : Spectrum completedHilbert}

local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy
local notation "CoreEnd" => Module.End ℂ EnergyCore

/-- Keep the signed phase and leading propagator of the original
comparison. The two residuals are both measured on this same path. -/
theorem BroadGatePrice.leading {V : Auto} {U J : ℝ → Auto} {F : NewtonLocalGroup c}
    {y g : ℝ → Amp} {α θ : ℝ → ℝ} {j : ℕ}
    (h : BroadGatePrice Y s near true b l d p I H V) (stone : Stone H U)
    (hLead : BroadLeadingColour C Z.window δ a j b l 1 F y g α J)
    (hy : BroadColourCentre C Z.window δ a j b l 1 y g α)
    (hθ : BroadColourPhase c l 1 y g α θ)
    {v : EnergyCore} (hv : ∃ k, finiteCount (base c) k v.1) {ε : ℝ}
    (hBound : ∀ r ∈ uIcc (0:ℝ) 1, ∀ u : EnergyCore, J r v.1 = u.1 →
      u.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y r))) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic C Z.window δ a j b hl hf (α r) (g r) Q →
        BroadColourDerivative F l Q u v' →
          let f := broadLabel c l y r
          BroadColourResidual c H l f (g r) (α r - (pairAmp f (g r)).im) u.1 v' ε)
    (hR : 1 ≤ R)
    (prep : ∀ r ∈ uIcc (0:ℝ) 1,
      let x : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors l (broadLabel c l y r) (J r v.1)
      BroadPrepared Y s near true b l d R D (l^(-(p+45))*D) I x) :
    let x : completedHilbert.E :=
      pulseLabFrame (base c) completedSectors l (broadLabel c l y 0) v.1
    ‖V x - U (-1/c.hbar) x‖ ≤
      (l^(-p)+(if R = 1 then 0 else l^(-95/100:ℝ)*R^(3/2:ℝ)))*D + 2*ε := by
  intro x
  obtain ⟨A,K,G,hK,bound,price⟩ := h
  let ρ := l^(-(p+45))*D
  have start := prep 0 left_mem_uIcc
  simp only [hLead.1] at start
  have estimate := hLead.gated hy hθ stone hv hBound A hK G bound.1
    (a := 2*ρ) (M := broadGateCost l R D ρ) (by
      intro r hr w
      have prepared : BroadPrepared Y s near true b l d R D ρ I w := prep r hr
      obtain ⟨hFix,hGraph⟩ := bound.2 hR prepared
      refine ⟨hFix,?_⟩
      intro z hz
      simpa only [sub_self,norm_zero,mul_zero,add_zero] using hGraph w z hz)
  simp only [mul_one,abs_one,one_mul] at estimate
  have hStart := price hR start
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K (-1/c.hbar) x) _).trans ?_
  refine (add_le_add le_rfl estimate).trans ?_
  exact (by ring : ‖V x - K (-1/c.hbar) x‖ +
    (2*(2*ρ) + (ε + |(-1/c.hbar:ℝ)| * broadGateCost l R D ρ) + ε) =
    (‖V x - K (-1/c.hbar) x‖ + (4*ρ + |(-1/c.hbar:ℝ)| * broadGateCost l R D ρ)) +
      2*ε).trans_le (add_le_add hStart le_rfl)

end QG.Scalar.Dynamics.Radiation
