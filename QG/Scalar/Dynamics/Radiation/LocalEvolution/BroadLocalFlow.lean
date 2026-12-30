import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLocalPower
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadLocalDerivative
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadLocalUnique
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadZeroCentre

/-! The registered local group at every dilation and the solution
of the leading colour equation at zero centre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

open private broad_toAmp_zero from QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadZeroCentre
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

theorem broad_registered_local_power (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (b : Bool) (m : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ}, 0 < l →
      RareReturnOrderedPowerFlow (completedSectors.fock (l*c.hbar)).energy
        (fun t => (F b).flow ((-1/c.hbar)*t)) m K := by
  obtain ⟨G,V,hG,hRow,h⟩ := broad_local_power hF b
  have hV : (fun t => (F b).flow ((-1/c.hbar)*t)) = V := by
    rw [broad_local_unique (F b) hG hRow]
    funext t
    exact congrArg V (by field_simp [c.quantum.ne'])
  rw [hV]
  exact h m

private theorem broad_signed_interval {t s : ℝ} (ht : |t| ≤ 1) (hs : s ∈ uIcc 0 t) :
    s ∈ Icc (-1:ℝ) 1 :=
  ⟨(le_min (by norm_num) (abs_le.mp ht).1).trans hs.1,
    hs.2.trans (max_le zero_le_one (abs_le.mp ht).2)⟩

theorem broad_local_path (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (b : Bool) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {t : ℝ} (ht : |t| ≤ 1) :
    BroadColourTransport c L t (fun n => broadLocalFlow (F b) (L n)) := by
  intro φ hφ s hs
  exact broad_local_transport _ (broad_registered_local_power hF b) (hL.comp hφ)
    (Eventually.of_forall fun n => broad_signed_interval ht (hs n))

theorem broad_local_zero (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l t : ℝ} (hl : 1 ≤ l) (ht : |t| ≤ 1) :
    ∃ g : ℝ → Amp, BroadColourCentre cube Z.window δ a j b l t 0 g 0 ∧
      BroadLeadingColour cube Z.window δ a j b l t (F b) 0 g 0 (broadLocalFlow (F b) l) := by
  obtain ⟨g,hg,hQ⟩ := broad_zero_centre cube Z.window δ a j b hl t
  refine ⟨g,hg,?_,?_⟩
  · intro x
    simp only [broadLocalFlow, LinearIsometryEquiv.trans_apply, mul_zero,
      stone_zero (F b).stone, LinearIsometryEquiv.symm_apply_apply]
  intro s hs
  have hStep : BroadQuadratic cube Z.window δ a j b hl (hg.regular s) 0 (g s) 0 := by
    simpa only [Pi.zero_apply, broad_toAmp_zero] using hQ s
  refine ⟨hl,hg.regular s,0,hStep,?_⟩
  intro v hv
  let u := broadLocalFlow (F b) l s v.1
  have hl' := zero_lt_one.trans_le hl
  have hs' := broad_signed_interval ht hs
  have hu : u ∈ movingEnergyCore (completedSectors.fock c.hbar).energy := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨K,_,hK⟩ := broad_registered_local_power hF b m
    obtain ⟨_,h,_⟩ := broad_local_scale (F b) hK l hl' s hs' (movingCorePower_graph _ m v)
    exact h.1
  obtain ⟨hN,v',z,hd,hz,he⟩ := broad_local_derivative (F b) hl' (abs_le.mpr hs') v hv
  exact ⟨⟨u,hu⟩,v',rfl,hN,hd,z,hz,by simpa only [LinearMap.zero_apply,
    Submodule.coe_zero, add_zero] using he⟩
end QG.Scalar.Dynamics.Radiation
