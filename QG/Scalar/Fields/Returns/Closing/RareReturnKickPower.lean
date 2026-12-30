import QG.Scalar.Fields.Operators.CutGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Spectral.SparseDisplacement

/-! The physical kick orbit on vacuum and its conversion to comoving energy graphs. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open Filter MeasureTheory

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem fieldMap_preserves_vacuum (hAssigned : Assigned x f) : x.J x.o = x.o := by
  have hFix (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) : U x.o = x.o := by
    change U x.C.D.S.vacuum = x.C.D.S.vacuum
    rw [x.Q.vacuum]
    exact (f.symmetries U hU).1
  have hClock : f.clockRotation.symm x.o = x.o :=
    f.clockRotation.symm_apply_eq.mpr (hFix f.clockRotation (by simp)).symm
  rw [hAssigned.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    hFix f.emission (by simp), hFix f.occupied (by simp), hClock, hFix f.binding (by simp),
    hFix f.placement (by simp), hFix f.regular (by simp), hFix f.particle (by simp)]

/-- The assigned physical kick has a vacuum Stone column. Along the full
real line, including the entire unit interval in the scaled strength, its
Hilbert-space derivative has constant norm. -/
theorem rareReturn_physicalKick_vacuum_orbit (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {g : Amp} (hg : Amplitude g) :
    ∃ v : x.H.E, Graph (w.Φ g).operator x.o v ∧
      ∀ a : ℝ,
        HasDerivAt (fun μ : ℝ => w.W (μ • g) x.o) (Complex.I • w.W (a • g) v) a ∧
        ‖Complex.I • w.W (a • g) v‖ = ‖v‖ := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum]
    rw [hx]
    rfl
  have hcfg : S.expVec (configuration 0) = S.vac :=
    S.expVec_congr (config_valid 0) zero_amplitude config_zero
  obtain ⟨v, hv, _⟩ := fieldAt_graph x A S B hx w hg 0
  rw [hcfg, ← ho, fieldMap_preserves_vacuum hAssigned] at hv
  refine ⟨v, hv, fun a => ⟨(stoneAlong (w.physical g hg) hv a).2, ?_⟩⟩
  rw [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]

/-- Both vacuum generator domains for the exact two-kick word follow
from the assigned shear boundary. -/
theorem rareReturn_twoKick_derivative_of_assigned (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let f₁ := L • dilate L (amplitude c.hbar z)
    let f₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let V := x.energyMap.trans (x.F.scaling L).symm
    ∃ v₁ v₂ : x.H.E, Graph (w.Φ f₁).operator x.o v₁ ∧ Graph (w.Φ f₂).operator x.o v₂ ∧
      HasDerivAt (fun b : ℝ => V (exitRun w (closingPulse c T z hz) L b x.o))
        (x.F.free T (V (Complex.I • v₁)) + V (Complex.I • v₂)) 0 := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨v₁, h₁, _⟩ := rareReturn_physicalKick_vacuum_orbit hAssigned w A S B hx
    (line_valid (dilate_valid hL hz.1) L)
  obtain ⟨v₂, h₂, _⟩ := rareReturn_physicalKick_vacuum_orbit hAssigned w A S B hx
    (line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) L)
  exact ⟨v₁, v₂, h₁, h₂, rareReturn_twoKick_derivative w S hF z hz T hL h₁ h₂⟩

/-- The lab graph supplied by assignment lifts a cut-space kick estimate
to the exact physical output. In comoving coordinates the direct lifting
costs `(max 1 L)^p` and requires the input order selected by assignment. -/
theorem rareReturn_physicalKick_power_of_cut (hAssigned : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {p : ℝ} (hp : 0 ≤ p) :
    ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧
      ∀ {L : ℝ}, 0 < L → ∀ {g : Amp}, Amplitude g → ∀ v y : x.H.E,
        Graph (x.F.energy.power q) (A.W S B g v) y →
        x.F.energy.graphBound p
          ((x.F.scaling L).symm (x.energyMap (w.W g (x.J v))))
          ((max 1 L) ^ p * (C * ‖y‖)) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨q, C, hq, hC, hForward⟩ := hAssigned.2.2.2.1 p hp
  refine ⟨q, C, hq, hC, fun {L} hL {g} hg v y hy => ?_⟩
  obtain ⟨u, hu, hnorm⟩ := hForward ⟨A.W S B g v, hy.choose⟩
  change Graph (x.F.energy.power p) (x.energyMap (x.J (A.W S B g v))) u at hu
  rw [graphValue hy _] at hnorm
  rw [field_action x A S B hx w hg]
  rw [hF] at hu ⊢
  obtain ⟨v', hv', hvn⟩ := sharpReturn_inverseScaling_power c S hL hp hu
  exact ⟨v', hv', hvn.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))⟩

/-- On a vector with a positive lab energy floor, undilation can cost
a full power of the scale. The estimate is on the charge law of that
vector, with no upper energy cutoff. -/
theorem rareReturn_comoving_power_lower {H : Hilbert} (c : Constants) (S : Sectors H)
    {L δ p : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hp : 0 ≤ p) {v y : H.E}
    (hSupport : ∀ᵐ a ∂(S.fock c.hbar).charge.law v, δ ≤ a.1)
    (hy : Graph ((S.fock c.hbar).energy.power p) ((S.scaling L).symm v) y) :
    (1 + L * δ) ^ p * ‖v‖ ≤ ‖y‖ := by
  let F := S.fock c.hbar
  let u := (S.scaling L).symm v
  let D := (1 + L * δ) ^ p
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hSupport' : ∀ᵐ a ∂F.charge.law u, L * δ ≤ a.1 := by
    change ∀ᵐ a ∂(S.fock c.hbar).charge.law ((S.scaling L).symm v), L * δ ≤ a.1
    rw [← scaled_charge_law c S hL]
    apply (ae_map_iff
      (show Measurable (fun a : Four => L • a) by fun_prop).aemeasurable
      (measurableSet_le measurable_const measurable_fst)).mpr
    exact hSupport.mono fun a ha => mul_le_mul_of_nonneg_left ha hL.le
  have hmul := (charge_power F p u y).mp hy
  obtain ⟨z, hz, hnorm⟩ := graphOfDomination
    (measurable_const (a := (D : ℂ))) ((powerMeas p).comp measurable_fst)
    hmul zero_le_one (hSupport'.mono fun a ha => by
      have he : 0 ≤ a.1 := (mul_nonneg hL.le hδ).trans ha
      have hb : 0 ≤ (1 + a.1) ^ p := Real.rpow_nonneg (by positivity) _
      simp only [Complex.norm_real, Real.norm_of_nonneg hD, Function.comp_apply,
        powerSymbol, Real.norm_of_nonneg hb, one_mul]
      exact Real.rpow_le_rpow (by positivity) (add_le_add_right ha 1) hp)
  rw [graphUnique hz (graphConst F.charge u (D : ℂ)), norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hD, one_mul] at hnorm
  simpa only [u, LinearIsometryEquiv.norm_map, D] using hnorm

/-- A lab cutoff at `R/L` needs only an unweighted bound on its low-energy
part. The high part needs a lab power-graph bound at the requested order. -/
theorem rareReturn_comoving_power_of_split {H : Hilbert} (c : Constants) (S : Sectors H)
    {L R p : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hp : 0 ≤ p) {v₀ v₁ y₁ : H.E}
    (hLow : ∀ᵐ a ∂(S.fock c.hbar).charge.law v₀, L * a.1 ≤ R)
    (hHigh : Graph ((S.fock c.hbar).energy.power p) v₁ y₁) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm (v₀ + v₁))
      ((1 + R) ^ p * ‖v₀‖ + (max 1 L) ^ p * ‖y₁‖) := by
  let F := S.fock c.hbar
  let U := (S.scaling L).symm
  have hLow' : ∀ᵐ a ∂F.charge.law (U v₀), a.1 ≤ R := by
    change ∀ᵐ a ∂(S.fock c.hbar).charge.law ((S.scaling L).symm v₀), a.1 ≤ R
    rw [← scaled_charge_law c S hL]
    exact (ae_map_iff
      (show Measurable (fun a : Four => L • a) by fun_prop).aemeasurable
      (measurableSet_le measurable_fst measurable_const)).mpr hLow
  have hCone : ∀ᵐ a ∂F.charge.law (U v₀), a ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl _).mpr (by rw [charge_future F c.quantum.le, zero_apply])
  have hD : 0 ≤ (1 + R) ^ p := Real.rpow_nonneg (by positivity) _
  obtain ⟨y₀, hy₀, hn₀⟩ := graphOfDomination ((powerMeas p).comp measurable_fst) bbOne.1
    (graphOne F.charge (U v₀)) hD (by
      filter_upwards [hLow', hCone] with a ha hc
      have he : 0 ≤ a.1 := (norm_nonneg a.2).trans hc
      have hb : 0 ≤ (1 + a.1) ^ p := Real.rpow_nonneg (by positivity) _
      simp only [Function.comp_apply, powerSymbol, Complex.norm_real, Real.norm_of_nonneg hb,
        Pi.one_apply, norm_one, mul_one]
      exact Real.rpow_le_rpow (by positivity) (add_le_add_right ha 1) hp)
  obtain ⟨u₁, hu₁, hnu₁⟩ := sharpReturn_inverseScaling_power c S hL hp hHigh
  rw [map_add U]
  refine ⟨y₀ + u₁, graphMem.mpr ((F.energy.power p).graph.add_mem
    (graphMem.mp ((charge_power F p _ _).mpr hy₀)) (graphMem.mp hu₁)), ?_⟩
  rw [U.norm_map] at hn₀
  exact (norm_add_le _ _).trans (add_le_add hn₀ hnu₁)

end QG.Scalar.Fields
