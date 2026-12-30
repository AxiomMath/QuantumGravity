import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawComparison
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawStone

/-! Stone realizations of both raw rows, and convergence of every raw
column on the two frames at sufficiently large scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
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
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


/-- The finite-count realization and the closed generator use the same flow. -/
structure BroadRawGroup (t b : Bool) (j : ℕ) where
  generator : Spectrum completedHilbert
  flow : ℝ → Unitary completedHilbert completedHilbert
  stone : Stone generator flow
  count : CountEvolution (base c) (fun k => Y.A t b k j) flow
  step : ∀ k v, finiteCount (base c) k v → Graph generator.operator v (Y.A t b k j v)
  limit : ∀ v z, Tendsto (fun k => Y.A t b k j v) atTop (𝓝 z) → Graph generator.operator v z

def broadRawGroup (t b : Bool) (j : ℕ) : BroadRawGroup Y t b j :=
  let h := broad_raw_stone Y t b j
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.1,h.choose_spec.choose_spec.2.2.2⟩

/-- On these columns the actual count limit exists at every index, even
away from meeting. This statement by itself imposes no price on its norm. -/
theorem BroadInputs.rawLimits {v : ℕ → EnergyCore} (hL : Tendsto L atTop atTop)
    (hδ : 0 < δ) (ha : 0 < a) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ j b,
      let S := completedSectors.scaling (L n)
      let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
      ∃ x z : completedHilbert.E,
        Tendsto (fun k => Y.A true b k j (U (v n).1)) atTop (𝓝 x) ∧
        Tendsto (fun k => Y.A false b k j (S (v n).1)) atTop (𝓝 z) := by
  obtain ⟨Q⟩ := broad_pure_extension cube Z.window
  filter_upwards [BroadInputs.remainders Y Q hL hδ ha hy h,
    BroadInputs.removed Y Q (v := v) hL hy hw h] with n hRest hRemove
  intro hN j b S U
  obtain ⟨_,_,x,z,hx,hz,_⟩ := hRest j b
  obtain ⟨u,w,hu,hw',_⟩ := hRemove hN j b
  refine ⟨u+x,w+z,?_,?_⟩
  · exact (hu.add hx).congr (fun k => sub_add_cancel _ _)
  · exact (hw'.add hz).congr (fun k => sub_add_cancel _ _)

end QG.Scalar.Dynamics.Radiation
