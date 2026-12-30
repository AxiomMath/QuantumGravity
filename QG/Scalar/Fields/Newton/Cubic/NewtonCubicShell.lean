import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCompression
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPure
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell

/-! A single family of physical shell limits for the Newton motion.
The same limits give the projected dated shell, its number price and
its quadratic transfer. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_spec profile_edges)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

private theorem reference_rows :
    ∃ V : ℕ → ℕ → Op completedHilbert, ∀ k i : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C (ramp c) (profile c) w completedSectors d i
        (idealColourCutReferenceCap w d i) (idealColourCutReferenceProfile w d i) (V k i) := by
  have hw : 0 ≤ 2*w.C₁+1 := by linarith [w.energy, c.quantum]
  choose V hV using fun k : ℕ => idealColourCut_reference_rows C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
    ((2*w.C₁+1)*((k : ℝ)+1)) (by positivity)
  exact ⟨V,hV⟩

/-- The actual zero-spectator contacts on the registered windows. -/
def newtonCubicContact : ℕ → Op completedHilbert :=
  (pulseContacts_exists C (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    w completedSectors).choose

theorem newton_cubic_contacts :
    PulseContacts C (ramp c) (profile c) w completedSectors (newtonCubicContact C w) :=
  (pulseContacts_exists C (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    w completedSectors).choose_spec

/-- The Hermitian contact used for every translation at this shell. -/
def newtonCubicBlock (i : ℕ) : Op completedHilbert :=
  wickVertexDyadic_physicalSymmetry completedSectors (newtonCubicContact C w i)

/-- Remove the reference windows in the original energy graph. -/
def newtonCubicShell :
    ℕ → (idealColourEnergyPower completedSectors c).domain →ₗ[ℂ] completedHilbert.E :=
  (pulse_contact_bands C (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    w completedSectors (newton_cubic_contacts C w)
    (reference_rows C w).choose (reference_rows C w).choose_spec).choose

theorem newton_cubic_reference :
    ∃ V : ℕ → ℕ → Op completedHilbert, (∀ k i : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C (ramp c) (profile c) w completedSectors d i
        (idealColourCutReferenceCap w d i) (idealColourCutReferenceProfile w d i) (V k i)) ∧
      ∀ i (v : (idealColourEnergyPower completedSectors c).domain),
        Tendsto (fun k => idealColourCutShell w completedSectors i (V k i) (v : completedHilbert.E))
          atTop (𝓝 (newtonCubicShell C w i v)) := by
  obtain ⟨_,_,limit,_⟩ := (pulse_contact_bands C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
    (newton_cubic_contacts C w) (reference_rows C w).choose (reference_rows C w).choose_spec).choose_spec
  exact ⟨(reference_rows C w).choose,(reference_rows C w).choose_spec,limit⟩

/-- The graph and the quadratic band use the very same physical block. -/
theorem newton_cubic_bands :
    ∃ K ≥ (0:ℝ), ∀ i,
      IdealColourGraphBound completedSectors c (newtonCubicShell C w i) ∧
      IsSelfAdjoint (newtonCubicBlock C w i) ∧
      IdealColourCoherentSymbol completedSectors (newtonCubicShell C w i) (newtonCubicBlock C w i) ∧
      ∀ {X : Amp} (hX : Amplitude X) (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
        PulseQuadraticBand completedSectors c
          (idealColourQuadratic completedSectors c (newtonCubicShell C w i) hX hW)
          (idealColourCutRadius w i) (pulseShellWidth w) (K * pulseShellCost w i X) := by
  obtain ⟨K,hK,_,bands⟩ := (pulse_contact_bands C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
    (newton_cubic_contacts C w) (reference_rows C w).choose (reference_rows C w).choose_spec).choose_spec
  exact ⟨K,hK,bands⟩

theorem newton_cubic_number :
    ∃ K ≥ (0:ℝ), ∀ i (v : (idealColourEnergyPower completedSectors c).domain) {y : completedHilbert.E},
      Graph ((completedSectors.fock c.hbar).number.power 3) (v : completedHilbert.E) y →
      ‖newtonCubicShell C w i v‖ ≤ K * wickVertexDyadicStageLength (w.J i)^122 *
        (idealColourCutRadius w i)⁻¹ * ‖y‖ := by
  obtain ⟨V,hV,hT⟩ := newton_cubic_reference C w
  exact newton_cubic_pure C (ramp c) (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    w completedSectors V hV (newtonCubicShell C w) hT

/-- Compression is exact even after the outer physical multiplier. -/
theorem newton_cubic_projected {j₀ : ℕ} {W : Windows} (hW : Scheduled W j₀ w)
    {U : ℝ → ℕ → Op completedHilbert} (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ, b*L ≤ d → d ≤ A*L →
      ∀ z i, newtonProfileRegion w z L i →
        ∀ {M}, NewtonColourMask c M → ∀ v : (idealColourEnergyPower completedSectors c).domain,
          let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
          P (M (w.datedShell completedSectors (U (2*d)) i (v : completedHilbert.E))) =
            P (M (newtonCubicShell C w i v)) := by
  obtain ⟨V,hV,hT⟩ := newton_cubic_reference C w
  filter_upwards [newton_cubic_compression hW hU V hV (newtonCubicShell C w) hT hb hA]
    with L h d lo hi z i active M hM v P
  have commute (x : completedHilbert.E) : P (M x) = M (P x) :=
    DFunLike.congr_fun (hM.energy (A := newtonColourBand d 10) measurableSet_Icc).eq.symm x
  rw [commute, commute, h d lo hi z i active v]

end QG.Scalar.Fields
