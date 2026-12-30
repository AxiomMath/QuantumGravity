import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameProbe

/-! One family supplies both the physical probe and all the
short secants of the signed field. The placement is removed at
the two clear faces of the same block. -/

noncomputable section

open Filter Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {c : Constants}

def bareProbe (A : Shear c) (B : WhiteBasis) (z : Label) : ProbeFamily :=
  fun a => A.W completedSectors B (a.b • dilate a.L (amplitude c.hbar z))

namespace ShiftRows

variable {R : ShiftRows c}

theorem Enclosed.placed_family (hr : R.Enclosed) {U : ProbeFamily}
    {V : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (h : ShellFamily c U) (g : CappedMotion c U) (b : ProbePoint → ProbePoint) :
    R.PricedFamily (fun a => (V.symm.trans (U (b a))).trans V) := by
  have shell : ShellFamily c (fun a => U (b a)) := by
    intro C C₀ θ θ' α β η hC hC₀ hθ hGap hθ' hα hα' hβ hβ' hη
    obtain ⟨D,hD,step⟩ := h hC hC₀ hθ hGap hθ' hα hα' hβ hβ' hη
    exact ⟨D,hD,fun N hN => (step N hN).mono fun _ hj a => hj (b a)⟩
  have cap : CappedMotion c (fun a => U (b a)) := by
    intro K hK
    obtain ⟨D,hD,step⟩ := g K hK
    exact ⟨D,hD,fun N hN => (step N hN).mono fun _ hj a => hj (b a)⟩
  have raw : R.PricedFamily (fun a => U (b a)) :=
    ⟨_,_,shell,cap,fun _ _ => ⟨.refl _ _,.refl _ _⟩⟩
  have left := hr.priced_placement (P := V.symm)
    (fun v hv => V.symm_apply_eq.mpr (hFix v hv).symm)
  exact (PricedFamily.trans left raw).trans (hr.priced_placement hFix)

variable {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}

theorem Enclosed.probe_family (hr : R.Enclosed) (w : Field (finalCut F p o))
    (z : Label)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v)
    (h : ShellFamily c (bareProbe (lateShear c) whiteBasis z))
    (g : CappedMotion c (bareProbe (lateShear c) whiteBasis z)) :
    let Γ := priceFrame (registeredFactors F p o)
    R.PricedFamily (fun a =>
      (Γ.trans (w.W (a.b • dilate a.L (amplitude c.hbar z)))).trans Γ.symm) := by
  intro Γ
  have he (a : ProbePoint) := priceFrame_probe (registeredFactors F p o) w (lateShear c)
    completedSectors whiteBasis rfl
    (line_valid (dilate_valid (zero_lt_one.trans_le a.hL) (amplitude_valid c.quantum z)) a.b)
  exact (congrArg R.PricedFamily (funext he)).mpr (hr.placed_family hFix h g id)

/-- The graph test is only needed at the shortened probe times. -/
theorem PriceWord.probe_of_order (hr : R.Enclosed)
    (V : Unitary completedHilbert completedHilbert) (A : Shear c) (B : WhiteBasis) (z : Label)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (h : ShellFamily c (bareProbe A B z)) (g : CappedMotion c (bareProbe A B z))
    (order : ∀ q : ℝ, 0 < q → UniformOrder (base c).F.energy (fun L =>
      (V.symm.trans (A.W completedSectors B (responseProbe L (amplitude c.hbar z)))).trans V) q) :
    R.PriceWord (fun L =>
      (V.symm.trans (A.W completedSectors B (responseProbe L (amplitude c.hbar z)))).trans V) := by
  let b (a : ProbePoint) : ProbePoint :=
    ⟨a.L,a.L⁻¹,a.hL,(abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans a.hL))).le⟩
  exact .ordinary ⟨hr.placed_family hFix h g b,order⟩

theorem PriceWord.probe (hr : R.Enclosed)
    (V Z U : Unitary completedHilbert completedHilbert) (A : Shear c) (B : WhiteBasis) (z : Label)
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (h : ShellFamily c (bareProbe A B z)) (g : CappedMotion c (bareProbe A B z))
    (hI : let J := (V.trans Z).trans U
      OrdinaryBeforeBinding c completedSectors (fun L t =>
        (J.symm.trans (A.W completedSectors B (dilate L ((L*t) • amplitude c.hbar z)))).trans J))
    (hZ : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy Z univ p p ∧
      PowerOrderOn (base c).F.energy Z.symm univ p p)
    (hU : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy U univ p p ∧
      PowerOrderOn (base c).F.energy U.symm univ p p) :
    R.PriceWord (fun L =>
      (V.symm.trans (A.W completedSectors B (responseProbe L (amplitude c.hbar z)))).trans V) := by
  exact PriceWord.probe_of_order hr V A B z hFix h g fun p hp =>
    placed_probe_order A B z V Z U hI hp (hZ p hp) (hU p hp)

end ShiftRows
end QG.Scalar.Dynamics.Radiation
