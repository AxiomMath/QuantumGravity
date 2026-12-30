import QG.Scalar.Dynamics.Radiation.Profiles.BroadSandwich
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadQuadraticScale
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadStone
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadUnweighted
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

/-! Fixed comoving contractions of a single physical cubic. The data
are chosen before the incident graph order and the energy radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Scattering

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {i : ℕ} {L : ℝ} {hL : 1 ≤ L} {f : Amp} {hf : Amplitude f}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

/-- The linear Stone column and quadratic Wick operator of one contact. -/
def BroadContractions (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hL : 1 ≤ L) (hf : Amplitude f) (T Q : Module.End ℂ EnergyCore) : Prop :=
  ∃ G : Spectrum completedHilbert,
    Stone G (fun t => completedSectors.displacement (t • newtonCubicVelocity C w i hL hf)) ∧
    (∀ v, Graph G.operator v.1 (T v).1) ∧
    ∀ v, (Q v).1 = (completedSectors.scaling L).symm
      (newtonCubicQuadratic C w i hL hf (newtonCubicScaled c hL v))

theorem broad_contractions (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (hL : 1 ≤ L) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    ∃ T Q, BroadContractions C w i hL hf T Q := by
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  obtain ⟨_,_,hs⟩ := broad_velocity_stone c
  obtain ⟨G,T,hG,hT,_⟩ := hs (hv hL i 0 hf).1 (fun m => (hv hL i m hf).2.1)
  obtain ⟨_,_,hq⟩ := broad_quadratic_scale C w
  have h₁ : L/L = 1 := div_self (zero_lt_one.trans_le hL).ne'
  obtain ⟨Q,hQ,_⟩ := hq hL hL h₁.ge i (h₁.le.trans (idealColourCut_radius_one w i))
    hf (broad_cubic_soft c hL hy hf)
  exact ⟨T,Q,G,hG,hT,hQ⟩

theorem BroadContractions.translate {R Q : Module.End ℂ EnergyCore}
    (A : BroadContractions C w i hL hf R Q)
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))))
    (v : EnergyCore) :
    let S := completedSectors
    let D := S.scaling L
    let U := (S.displacement (L • f)).trans D
    let T := newtonCubicShell C w i
    let P := broadContracted L (newtonCubicScalar C w i L f/L^2) (newtonCubicLine c L R) Q
    ∃ h : U v.1 ∈ (idealColourEnergyPower S c).domain,
      T ⟨U v.1,h⟩ = U (D.symm (T (newtonCubicScaled c hL v)) + (P v).1) := by
  intro S D U T P
  obtain ⟨G,hG,hT,hQ⟩ := A
  obtain ⟨h,hEq⟩ := broad_cubic_translation C w i hL hf hW v hG (hT v)
  refine ⟨h,hEq.trans ?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hα : L^2*(newtonCubicScalar C w i L f/L^2) = newtonCubicScalar C w i L f :=
    mul_div_cancel₀ _ (pow_ne_zero 2 hL₀.ne')
  have hLin : L*(-c.hbar/L) = -c.hbar := mul_div_cancel₀ _ hL₀.ne'
  have hM : (P v).1 = newtonCubicScalar C w i L f • v.1 -
      c.hbar • (R v).1 + (Q v).1 := by
    unfold P broadContracted newtonCubicLine
    rw [hα,smul_smul,← Complex.ofReal_mul,hLin]
    change (newtonCubicScalar C w i L f : ℂ) • v.1 +
      ((-c.hbar:ℝ):ℂ) • (R v).1 + (Q v).1 = _
    rw [Complex.coe_smul,Complex.coe_smul,neg_smul,sub_eq_add_neg]
  rw [hM,hQ]
  apply congrArg U
  abel

end QG.Scalar.Dynamics.Radiation
