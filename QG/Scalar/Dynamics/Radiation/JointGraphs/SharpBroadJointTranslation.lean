import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorRow
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph

/-! The translated shell and its two retained rows on the joint core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore (completedSectors.jointEnergy c.hbar 1)
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

variable {l : ℝ} {y : Amp} {hl : 1 ≤ l} {hf : Amplitude (toAmp c y)} {i : ℕ}

private theorem broad_contracted_restrict {l α : ℝ} {W Q : EndJ} {W' Q' : EndE}
    (hW : BroadRestriction c W W') (hQ : BroadRestriction c Q Q') :
    BroadRestriction c (broadContracted l α W Q) (broadContracted l α W' Q') := by
  have hOne : BroadRestriction c 1 1 := fun _ => rfl
  exact ((hOne.smul _).add (hW.smul _)).add hQ

/-- Translation of the unmasked shell by the physical displacement and dilation. -/
theorem broad_joint_translation {T V Q : EndJ} (hy : SmoothEnergy y)
    (hV : BroadLine c (newtonCubicVelocity C w i hl hf) V) (hQ : BroadKernel C w i hl hf Q)
    (hT : ∀ v, (T v).1 = (completedSectors.scaling l).symm
      (newtonCubicShell C w i (newtonCubicScaled c hl (newtonJointToFree completedSectors c v))))
    (v : CoreJ) :
    let S := completedSectors
    let U := (S.displacement (l • toAmp c y)).trans (S.scaling l)
    let P := newtonCubicNormal l (newtonCubicScalar C w i l (toAmp c y)/l^2)
      (newtonCubicLine c l V) Q ((l:ℂ) • T)
    ∃ h : U v.1 ∈ (idealColourEnergyPower S c).domain,
      newtonCubicShell C w i ⟨U v.1,h⟩ = U (P v).1 := by
  intro S U P
  obtain ⟨V',Q',h⟩ := broad_contractions C w i hl hy hf
  obtain ⟨hDomain,hAction⟩ := h.translate (broad_cubic_soft c hl hy hf) (newtonJointToFree S c v)
  have hQ' := hQ.restrict h
  obtain ⟨G,hG,hV',_⟩ := h
  have hLine : BroadRestriction c (newtonCubicLine c l V) (newtonCubicLine c l V') :=
    (hV.restrict hG hV').smul ((-c.hbar/l:ℝ):ℂ)
  let α := newtonCubicScalar C w i l (toAmp c y)/l^2
  have hP := broad_contracted_restrict (l := l) (α := α) hLine hQ'
  have hNormal : P = broadContracted l α (newtonCubicLine c l V) Q + T := by
    have hl₀ := zero_lt_one.trans_le hl
    dsimp only [P,newtonCubicNormal,broadContracted,α]
    rw [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl₀.ne'), one_smul]
  refine ⟨hDomain,hAction.trans (congrArg U ?_)⟩
  change (S.scaling l).symm
    (newtonCubicShell C w i (newtonCubicScaled c hl (newtonJointToFree S c v))) +
      (broadContracted l α (newtonCubicLine c l V') Q' (newtonJointToFree S c v)).1 = (P v).1
  rw [← hT v, ← hP v, hNormal]
  simp only [LinearMap.add_apply, Submodule.coe_add, add_comm]

/-- The original ordered Taylor row restricts to its joint-core realization. -/
theorem BroadTaylorRow.restrict {δ a d : ℝ} {Y : EndE}
    (h : BroadTaylorRow C w i δ a d hl hf Y) {A R B S V Q : EndJ}
    (hR : BroadCharge c l d (1/idealColourCutRadius w i) (toAmp c y) A R)
    (hS : BroadCharge c l d ((w.J i)^32/idealColourCutRadius w i) (toAmp c y) B S)
    (hV : BroadLine c (newtonCubicVelocity C w i hl hf) V) (hQ : BroadKernel C w i hl hf Q) :
    let s := idealColourCutRadius w i
    let j := w.J i
    let χ := newtonColourLogFactor δ a j
    let ψ := newtonColourAffineFactor δ j
    let x := newtonProfileCentre c l d (1/s) (toAmp c y)
    let z := newtonProfileCentre c l d (j^32/s) (toAmp c y)
    BroadRestriction c (broadTaylor l (χ x*ψ z) (newtonCubicScalar C w i l (toAmp c y)/l^2)
      (broadProfileFirst χ ψ x z R S) (broadProfileSecond χ ψ x z A R B S)
      (newtonCubicLine c l V) Q) Y := by
  intro s j χ ψ x z
  obtain ⟨V',Q',h,P,U,rfl⟩ := h
  obtain ⟨hA',hR'⟩ := hR.restrict P
  obtain ⟨hB',hS'⟩ := hS.restrict U
  have hQ' := hQ.restrict h
  obtain ⟨G,hG,hGraph,_⟩ := h
  have hV' := hV.restrict hG hGraph
  have hOne : BroadRestriction c 1 1 := fun _ => rfl
  have hFirst : BroadRestriction c (broadProfileFirst χ ψ x z R S)
      (broadProfileFirst χ ψ x z P.linear U.linear) :=
    ((hOne.smul _).mul (hS'.smul _)).add ((hR'.smul _).mul (hOne.smul _))
  have hSecond := BroadRestriction.second χ ψ x z (newtonCubicScalar C w i l (toAmp c y)/l^2)
    (-c.hbar/l) hA' hR' hB' hS' hV' hQ'
  exact broad_contracted_restrict
    ((hFirst.smul _).add ((hV'.smul ((-c.hbar/l:ℝ):ℂ)).smul _)) hSecond

/-- The original low row restricts to the same joint scalar, line, and kernel. -/
theorem BroadLowRow.restrict {Y : EndE} (h : BroadLowRow C w i hl hf Y) {V Q : EndJ}
    (hV : BroadLine c (newtonCubicVelocity C w i hl hf) V) (hQ : BroadKernel C w i hl hf Q) :
    BroadRestriction c (broadContracted l (newtonCubicScalar C w i l (toAmp c y)/l^2)
      (newtonCubicLine c l V) Q) Y := by
  obtain ⟨V',Q',h,rfl⟩ := h
  have hQ' := hQ.restrict h
  obtain ⟨G,hG,hV',_⟩ := h
  exact broad_contracted_restrict ((hV.restrict hG hV').smul ((-c.hbar/l:ℝ):ℂ)) hQ'

end QG.Scalar.Dynamics.Radiation
