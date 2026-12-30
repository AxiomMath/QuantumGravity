import QG.Scalar.Fields.Slices.ADMScalarLowerCompact
import QG.Scalar.Fields.Reconstruction.WaveStaticMultiplier
import QG.Scalar.Fields.Reconstruction.WaveSignedSolve
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! The smooth symmetric solve for the actual framed principal and lower
coefficients of a compact ADM extension. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix

namespace QG.Scalar.Fields
open ScalarModel

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

def framePrincipal (A : ADMCompactExtension G N V K) (k : Axis) (p : Four) :
    Matrix ADMWaveSlot ADMWaveSlot ℝ :=
  admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis k j)

private def flatPrincipal (k : Axis) : Matrix ADMWaveSlot ADMWaveSlot ℝ :=
  admFramePrincipal 1 1 0 (fun j => axis k j)

private def principalDelta (A : ADMCompactExtension G N V K)
    (k : Axis) (i j : ADMWaveSlot) (p : Four) : ℝ :=
  flatPrincipal k i j - framePrincipal A k p i j

private def lowerDelta (A : ADMCompactExtension G N V K)
    (i j : ADMWaveSlot) (p : Four) : ℝ :=
  admFrameLower A.metric A.frame A.lapse A.shift p i j - admFlatLower i j

private theorem principalDelta_smoothCompact (A : ADMCompactExtension G N V K)
    (k : Axis) (i j : ADMWaveSlot) :
    ContDiff ℝ ∞ (principalDelta A k i j) ∧ HasCompactSupport (principalDelta A k i j) := by
  obtain ⟨hs,hc⟩ := A.principalCorrection (fun j => axis k j) i j
  have h : principalDelta A k i j =
      -(fun p : Four => framePrincipal A k p i j - flatPrincipal k i j) := by
    funext p
    change flatPrincipal k i j - framePrincipal A k p i j =
      -(framePrincipal A k p i j - flatPrincipal k i j)
    ring
  rw [h]
  exact ⟨hs.neg,hc.neg⟩

/-- The exact symmetric first-order system for the scalar wave on the
compact ADM extension, with principal matrix moved to the right-hand side. -/
def scalarWaveSystem (A : ADMCompactExtension G N V K) : WaveSmoothSystem ADMWaveSlot :=
  WaveSmoothSystem.ofConstantCompact (fun k i j => -flatPrincipal k i j) admFlatLower
    (principalDelta A) (lowerDelta A)
    (fun k i j => (principalDelta_smoothCompact A k i j).1)
    (fun i j => (A.lowerCorrection i j).1)
    (fun k i j => (principalDelta_smoothCompact A k i j).2)
    (fun i j => (A.lowerCorrection i j).2)
    (fun k p => by
      have hs : (Matrix.of fun i j => -flatPrincipal k i j + principalDelta A k i j p) =
          -(framePrincipal A k p) := by
        ext i j
        simp only [Matrix.of_apply, principalDelta, Matrix.neg_apply]
        ring
      rw [hs]
      exact (admFramePrincipal_symm _ _ _ _).neg)

@[simp] theorem scalarWaveSystem_principal (A : ADMCompactExtension G N V K)
    (k : Axis) (i j : ADMWaveSlot) (p : Four) :
    (A.scalarWaveSystem.principal k i j).point [] p.1 p.2 = -framePrincipal A k p i j := by
  change -flatPrincipal k i j + principalDelta A k i j p = _
  unfold principalDelta
  ring

@[simp] theorem scalarWaveSystem_lower (A : ADMCompactExtension G N V K)
    (i j : ADMWaveSlot) (p : Four) :
    (A.scalarWaveSystem.lower i j).point [] p.1 p.2 =
      admFrameLower A.metric A.frame A.lapse A.shift p i j := by
  change admFlatLower i j + lowerDelta A i j p = _
  unfold lowerDelta
  ring

theorem scalarWaveSystem_principal_smooth (A : ADMCompactExtension G N V K)
    (k : Axis) (i j : ADMWaveSlot) :
    ContDiff ℝ ∞ (fun p : Four => (A.scalarWaveSystem.principal k i j).point [] p.1 p.2) := by
  simp_rw [scalarWaveSystem_principal]
  have h : ContDiff ℝ ∞ (fun p : Four => -flatPrincipal k i j + principalDelta A k i j p) :=
    contDiff_const.add (principalDelta_smoothCompact A k i j).1
  rwa [show (fun p : Four => -flatPrincipal k i j + principalDelta A k i j p) =
    (fun p => -framePrincipal A k p i j) by funext p; unfold principalDelta; ring] at h

theorem scalarWaveSystem_lower_smooth (A : ADMCompactExtension G N V K)
    (i j : ADMWaveSlot) :
    ContDiff ℝ ∞ (fun p : Four => (A.scalarWaveSystem.lower i j).point [] p.1 p.2) := by
  simp_rw [scalarWaveSystem_lower]
  have h : ContDiff ℝ ∞ (fun p : Four => admFlatLower i j + lowerDelta A i j p) :=
    contDiff_const.add (A.lowerCorrection i j).1
  rwa [show (fun p : Four => admFlatLower i j + lowerDelta A i j p) =
    (fun p => admFrameLower A.metric A.frame A.lapse A.shift p i j) by
      funext p; unfold lowerDelta; ring] at h

/-- Pointwise first-order equation before recovering the gradient
constraint, in the exact smooth ADM frame. -/
def FramedScalarEquation (A : ADMCompactExtension G N V K) (F : Function4)
    (z : Four → ADMWaveSlot → ℝ) (p : Four) : Prop :=
  (fun i => d4 (fun q => z q i) 0 p) +
    (∑ k : Axis, framePrincipal A k p *ᵥ (fun i => d4 (fun q => z q i) k.succ p)) =
    admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z p + admFrameForcing (A.lapse p) (F p)

/-- The same compact ADM extension gives the first-order scalar wave
from either prescribed signed slice. -/
theorem exists_framedScalarState (A : ADMCompactExtension G N V K) {a b : ℝ} (hab : a ≤ b)
    (forward : Bool) (g : ADMWaveSlot → Function4) (F : Function4)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgK : ∀ i, HasCompactSupport (g i))
    (hF : ContDiff ℝ ∞ F) (hFK : HasCompactSupport F) :
    ∃ z : Four → ADMWaveSlot → ℝ,
      (∀ i x, z ((if forward then a else b),x) i = g i ((if forward then a else b),x)) ∧
      (∀ i, ContinuousOn (fun p => z p i) (Icc a b ×ˢ univ)) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p => z p i) (Ioo a b ×ˢ univ)) ∧
      (∀ p ∈ Ioo a b ×ˢ (univ : Set Space3), A.FramedScalarEquation F z p) ∧
      (∀ d ∈ Icc a b, (∀ i x, g i ((if forward then a else b),x) = 0) →
        (∀ t ∈ (if forward then Icc a d else Icc d b), ∀ x, F (t,x) = 0) →
        ∀ t ∈ (if forward then Icc a d else Icc d b), ∀ x, z (t,x) = 0) := by
  let f (i : ADMWaveSlot) (p : Four) := admFrameForcing (A.lapse p) (F p) i
  have h₁ := fun k i j => (A.scalarWaveSystem_principal_smooth k i j).contDiffOn
    (s := Ioo a b ×ˢ (univ : Set Space3))
  have h₂ := fun i j => (A.scalarWaveSystem_lower_smooth i j).contDiffOn
    (s := Ioo a b ×ˢ (univ : Set Space3))
  have h₃ (i : ADMWaveSlot) : ContDiff ℝ ∞ (f i) := (A.forcing_smoothCompact hF hFK i).1
  have h₄ (i : ADMWaveSlot) : HasCompactSupport (f i) := (A.forcing_smoothCompact hF hFK i).2
  obtain ⟨u,hg,hc,hs,_,hx,ht,hZ⟩ :=
    A.scalarWaveSystem.exists_realSmoothPointwise_signed hab forward g f h₁ h₂ hg h₃ hgK h₄
  let z (p : Four) (i : ADMWaveSlot) := u [] i p
  refine ⟨z,hg,fun i => hc [] i,fun i => hs [] i,?_,?_⟩
  · intro p hp
    have hO : IsOpen (Ioo a b ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
    have hd (i : ADMWaveSlot) : DifferentiableAt ℝ (fun q => z q i) p :=
      ((hs [] i).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
    have hX (i : ADMWaveSlot) (k : Axis) : d4 (fun q => z q i) k.succ p = u [k] i p :=
      (QG.Scalar.Geometry.ADM.d4_space (hd i) k).trans
        (hx p.1 (Ioo_subset_Icc_self hp.1) [] i k p.2)
    unfold FramedScalarEquation
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, hX]
    rw [QG.Scalar.Geometry.ADM.d4_time (hd i), (ht p.1 hp.1 i p.2).deriv]
    simp only [scalarWaveSystem_principal, scalarWaveSystem_lower, neg_mul,
      Finset.sum_neg_distrib, f, z]
    ring
  · intro d hd hg₀ hF₀ t hti x
    funext i
    exact hZ d hd hg₀ (fun r hr j y => by
      rcases j with _ | (_ | j) <;> simp [f, admFrameForcing, hF₀ r hr y]) t hti [] i x

end ADMCompactExtension
end QG.Scalar.Fields
