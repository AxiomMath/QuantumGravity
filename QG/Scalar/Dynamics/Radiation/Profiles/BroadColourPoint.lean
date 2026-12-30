import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalComparison
import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadratic
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDrift

/-! The pointwise residual of the leading colour equation. The centre
and the quadratic remainder use one common contact polynomial. -/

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
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}


/-- The comoving derivative consists of the full local colour and
the residual quadratic. The signed time is the physical one. -/
def BroadColourDerivative (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (l : ℝ) (Q : CoreEnd) (v : EnergyCore) (v' : completedHilbert.E) : Prop :=
  let S := completedSectors.scaling l
  ∃ z : completedHilbert.E, Graph F.generator.operator (S v.1) z ∧
    v' = (Complex.I * ((-1/c.hbar : ℝ) : ℂ)) • (S.symm z + (Q v).1)

/-- An explicit residual on the ordinary energy core for use in
the signed orbit estimate. -/
def BroadColourResidual (c : Constants) (G : Spectrum completedHilbert) (l : ℝ) (f g : Amp)
    (β : ℝ) (v v' : completedHilbert.E) (ε : ℝ) : Prop :=
  let T := completedSectors.scaling l
  let U := (completedSectors.displacement f).trans T
  ∃ (A : Spectrum completedHilbert) (z y a : completedHilbert.E),
    Stone A (fun t => completedSectors.displacement (t • g)) ∧
    Graph ((completedSectors.fock c.hbar).energy.power 1) v z ∧
    Graph A.operator v y ∧ Graph G.operator (U v) (U a) ∧
    ‖v' + Complex.I • (y + (pairAmp f g).im • v) +
      (Complex.I * (β : ℂ)) • v - (Complex.I * ((-1/c.hbar : ℝ) : ℂ)) • a‖ ≤ ε

theorem BroadInputs.colourResidual (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1))
    (hjL : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(102/100:ℝ)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool)
        (α : ℝ) (g : Amp) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic cube Z.window δ a (j n) b hl hf α g Q →
        BroadColourDerivative (F b) (L n) Q (v n) v' →
      ∀ G : BroadRawGroup Y true b (j n),
        let f := L n • toAmp c (y n)
        BroadColourResidual c G.generator (L n) f g (α - (pairAmp f g).im) (v n).1 v'
          (|(-1/c.hbar : ℝ)| * (2*(L n^(-93/100:ℝ)*R n^(3/2:ℝ)*D n))) := by
  filter_upwards [BroadInputs.localComparison Y hF (v := v) hL hj hδ ha hy hI hw h hjL]
    with n localBound
  intro hN hl hf b α g Q v' hQ hd G f
  obtain ⟨_,P,hP,hLine⟩ := hQ
  obtain ⟨z,hz,hd⟩ := hd
  obtain ⟨x,w,hx,hw',hBound⟩ := localBound hN hl hf b P hP G
  rw [graphUnique hw' hz] at hBound
  let S := completedSectors.scaling (L n)
  let U := (completedSectors.displacement f).trans S
  obtain ⟨A,u,hA,hu,hLine⟩ := hLine.2 (v n)
  have hE := movingCorePower_graph (completedSectors.fock c.hbar).energy 1 (v n)
  rw [Nat.cast_one] at hE
  refine ⟨A,_,u,U.symm x,hA,hE,hu,?_,broad_contact_drift S U hBound hd hLine rfl⟩
  change Graph G.generator.operator _ (U (U.symm x))
  rwa [U.apply_symm_apply]

end QG.Scalar.Dynamics.Radiation
