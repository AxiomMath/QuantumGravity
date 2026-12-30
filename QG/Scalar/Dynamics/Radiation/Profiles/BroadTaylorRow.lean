import QG.Scalar.Dynamics.Radiation.Profiles.BroadContractionPrice
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileSpectral
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadSandwichRate
import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalSmooth

/-! The second-order polynomial of a global colour contact. Both charge
factors are kept in their physical order on each side of the contact. -/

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

/-- A realization on the original free-energy core. The same realization is
used for all radii, graph estimates and comparisons of a given column. -/
def BroadTaylorRow (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (i : ℕ)
    (δ a B : ℝ) (hL : 1 ≤ L) (hf : Amplitude f) (Y : Module.End ℂ EnergyCore) : Prop :=
  let s := idealColourCutRadius w i
  let j := w.J i
  let χ := newtonColourLogFactor δ a j
  let ψ := newtonColourAffineFactor δ j
  let x := newtonProfileCentre c L B (1/s) f
  let z := newtonProfileCentre c L B (j^32/s) f
  ∃ (T Q : Module.End ℂ EnergyCore), BroadContractions C w i hL hf T Q ∧
    ∃ (P : NewtonProfileInsertion completedSectors c L B (1/s) f)
      (V : NewtonProfileInsertion completedSectors c L B (j^32/s) f),
    Y = broadTaylor L (χ x*ψ z) (newtonCubicScalar C w i L f/L^2)
      (broadProfileFirst χ ψ x z P.linear V.linear)
      (broadProfileSecond χ ψ x z P.additive P.linear V.additive V.linear)
      (newtonCubicLine c L T) Q

theorem broad_taylor_row (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) (δ a B : ℝ) (hL : 1 ≤ L) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    ∃ Y, BroadTaylorRow C w i δ a B hL hf Y := by
  obtain ⟨T,Q,h⟩ := broad_contractions C w i hL hy hf
  obtain ⟨P⟩ := broad_insertion c hL B (1/idealColourCutRadius w i) hy hf
  obtain ⟨V⟩ := broad_insertion c hL B ((w.J i)^32/idealColourCutRadius w i) hy hf
  exact ⟨_,T,Q,h,P,V,rfl⟩

/-- A bound after rescaling the energy graphs is evaluated on unscaled vectors. -/
theorem broad_graph_apply {R : ℝ} (hR : 1 ≤ R)
    {T : Module.End ℂ EnergyCore} {m n : ℕ} {K : ℝ}
    (h : movingCoreBound ((broadCoreScale c hR).conj T) m n K) (v : EnergyCore) :
    let E := (completedSectors.fock c.hbar).energy
    let e := broadCoreScale c hR
    ‖movingCorePower E m (e (T v))‖ ≤ K * ‖movingCorePower E n (e v)‖ := by
  intro E e
  have he : e.conj T (e v) = e (T v) := by
    change e (T (e.symm (e v))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [← he]
  exact h (e v)

theorem broad_graph_norm {R : ℝ} (hR : 1 ≤ R)
    {T : Module.End ℂ EnergyCore} {n : ℕ} {K : ℝ}
    (h : movingCoreBound ((broadCoreScale c hR).conj T) 0 n K) (v : EnergyCore) :
    ‖(T v).1‖ ≤ K * ‖movingCorePower (completedSectors.fock c.hbar).energy n
      (broadCoreScale c hR v)‖ := by
  have hPrice := broad_graph_apply hR h v
  dsimp only at hPrice
  let E := (completedSectors.fock c.hbar).energy
  have h₀ (u : EnergyCore) : u.1 = movingCorePower E 0 u :=
    (powerZero _ _ _).mp (by simpa only [Nat.cast_zero] using movingCorePower_graph E 0 u)
  rw [← h₀,broadCoreScale_apply,LinearIsometryEquiv.norm_map] at hPrice
  exact hPrice

end QG.Scalar.Dynamics.Radiation
