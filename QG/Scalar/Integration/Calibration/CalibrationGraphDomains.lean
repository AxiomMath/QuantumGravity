import QG.Scalar.Integration.Calibration.CalibrationStaticGraph
import QG.Scalar.Geometry.Normalization.PriorGaussianLoadedPower

/-! Operator domains in the original density coordinates for the exact
static spectral comparisons. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian QG.Spectral
open private applyGraphControl from QG.Scalar.Geometry.Normalization.PriorGaussianLoadedPower

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The common fitted unitary and physical Weyl preserve availability of
every fixed energy-power graph. The recentering label uses the original
carrier and has no configuration shift. -/
theorem calibrationReadFrame_graphControl {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    {R : ℝ} (hL : 0 < length c R) {f s : Amp} (hs : recentered D x R s)
    (hf : Amplitude f) (hfWeight : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    GraphControl x.F.energy (calibrationReadFrame E S B f (dilate (length c R) s)) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hRecenter : x.F.D (dilate (length c R) s) = E.W S B (dilate (length c R) s) := by
    ext u
    rw [E.W_apply, recentered_shift_zero D hL hs, E.twist_zero, hF]
    rfl
  have hsGraph : GraphControl x.F.energy (x.F.D (dilate (length c R) s)) := by
    rw [hRecenter, hF]
    exact cutAmplitude_energy_graphControl E S B (dilate_valid hL hs.1)
      (recentered_weighted D hL hs)
  have hfGraph : GraphControl x.F.energy (E.W S B f) := by
    rw [hF]
    exact cutAmplitude_energy_graphControl E S B hf hfWeight
  change GraphControl x.F.energy
    ((((x.F.D (dilate (length c R) s)).trans (E.W S B f)).trans x.J).trans x.energyMap)
  rw [← LinearIsometryEquiv.trans_assoc]
  exact Canonical.graphControl_trans (Canonical.graphControl_trans hsGraph hfGraph) hAssigned.2.2.2.1

/-- At every positive radius, the explicit finite carrier has an actual
square-summed spectral operator output at the requested weighted label.
The output is written in the common input frame used to subtract two readings. -/
theorem exists_calibrationCarrierPulledGraph {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    (κ : Density (fockCarrier x.F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl x.F (carrier D) f) = Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ))
    {R : ℝ} (hL : 0 < length c R) {f s : Amp} (hs : recentered D x R s)
    (hf : Amplitude f) (hfWeight : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    let ρ := installCarrierDensity x.F (carrier D) κ (length c R)
    let U := calibrationReadFrame E S B f (dilate (length c R) s)
    ∃ z : lp (fun _ : ℕ => x.H.E) 2,
      ∀ j, Graph x.F.energy.operator (U (ρ.vec j)) (U (z j)) := by
  intro ρ U
  have hG := calibrationReadFrame_graphControl hAssigned E S B hx D hL hs hf hfWeight
  obtain ⟨y, hy, hySum⟩ := applyGraphControl hG ρ.vec
    (installedCarrier_power_columns x.F c.quantum.le D κ hκ hL) 1 zero_le_one
  let yBack : lp (fun _ : ℕ => x.H.E) 2 :=
    ⟨fun j => U.symm (y j), memℓp_gen (by simpa [U.symm.norm_map] using hySum)⟩
  let input : lp (fun _ : ℕ => x.H.E) 2 := ⟨ρ.vec, memℓp_gen (by simpa using ρ.trace_one.summable)⟩
  refine ⟨yBack - input, fun j => ?_⟩
  have hImage : U ((yBack - input) j) = y j - U (ρ.vec j) := by
    change U (U.symm (y j) - ρ.vec j) = _
    rw [map_sub, U.apply_symm_apply]
  rw [hImage]
  apply (powerOne x.F.energy _ _).mp
  simpa only [sub_add_cancel] using hy j

end QG.Scalar.Integration
