import QG.Scalar.Integration.Propagation.RegisteredImpulseExchange
import QG.Scalar.Integration.Propagation.RegisteredImpulseFixed
import QG.Scalar.Integration.Propagation.RegisteredImpulseRotation
import QG.Scalar.Integration.Propagation.RegisteredImpulseTransfer
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs

/-! `sp:I:th:impulse`. Move the ordinary estimate on the original placement through the
four subsequent changes of frame. The two shifts and the exponent of the incident increment
are retained. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredImpulse

open ScalarModel Boson Fields Witness QG.Approximation Scattering QG.Scalar.Measurements.Laboratory QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (UpperMesh Windows)
open RegisteredSplitting

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants}

private theorem after_fixed (P : Unitary completedHilbert completedHilbert) {d : ℝ}
    (hd : 0 < d) (low : ∀ v, boundedEnergy (base c) d v → P v = v)
    (orders : ∀ p : ℝ, 0 ≤ p → PowerOrderOn (base c).F.energy P univ p p ∧
      PowerOrderOn (base c).F.energy P.symm univ p p)
    {X : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (hX : OrdinaryBeforeBinding c completedSectors X) :
    OrdinaryBeforeBinding c completedSectors (fun L t => (P.symm.trans (X L t)).trans P) := by
  refine transfer (c := c) P ?_ hX
  intro U hU k hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases Set.mem_insert_iff.mp hU with hU | hU
  · subst U
    exact fixed (x := base c) completedSectors rfl P hd hp low (orders _ hp.le).1
  · have hu := Set.mem_singleton_iff.mp hU
    subst U
    exact fixed (x := base c) completedSectors rfl P.symm hd hp
      (fun v hv => P.symm_apply_eq.mpr (low v hv).symm) (orders _ hp.le).2

/-- A single impulse at the original placement supplies the same
estimate after the measured laboratory exchange, splitting, outer
word and particle calibration. -/
theorem principal {P₁ P₂ : ℕ → JointPrice} {mesh : UpperMesh}
    (lab : ElementaryPlan c P₁ P₂) (bins : ∀ j, lab.start ≤ j → Bins mesh j)
    {N j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily N} {W : Windows}
    (Z : Choice c cube 25 η j₀ W) (Q particle V₀ : FactorMap (elementaryBoundary c))
    {B K : ℝ} (hB : 0 < B) (bands : OuterBands c B K Q.map)
    (low : ∀ v, boundedEnergy (base c) 1 v → particle.map v = v)
    (orders : ∀ p : ℝ, 0 ≤ p → PowerOrderOn (base c).F.energy particle.map univ p p ∧
      PowerOrderOn (base c).F.energy particle.map.symm univ p p)
    {X : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (hX : OrdinaryBeforeBinding c completedSectors
      (fun L t => (V₀.map.symm.trans (X L t)).trans V₀.map)) :
    let V := V₀.trans (lab.factor bins)
    let J := (V.map.trans (Z.regular Q).map).trans particle.map
    OrdinaryBeforeBinding c completedSectors (fun L t => (J.symm.trans (X L t)).trans J) := by
  intro V J
  let T := (lab.factor bins).map
  let Z₀ := Z.inner.map
  let X₀ (L t : ℝ) := (V₀.map.symm.trans (X L t)).trans V₀.map
  let X₁ (L t : ℝ) := (T.symm.trans (X₀ L t)).trans T
  let X₂ (L t : ℝ) := (Z₀.symm.trans (X₁ L t)).trans Z₀
  let X₃ (L t : ℝ) := (Q.map.symm.trans (X₂ L t)).trans Q.map
  have swap : OrdinaryBeforeBinding c completedSectors X₁ :=
    after_fixed (c := c) T (planck_pos c) (exchange lab bins)
      (lab.motion_swap bins).powers (X := X₀) hX
  have inner : OrdinaryBeforeBinding c completedSectors X₂ :=
    transfer (c := c) Z₀ (rotation Z) (X := X₁) swap
  have outer : OrdinaryBeforeBinding c completedSectors X₃ :=
    after_fixed (c := c) Q.map (half_pos hB) (fun v hv => (bands.low v hv).1)
      (fun p hp => ⟨affine (x := base c) (U := Q.map) (le_max_left 1 K) bands.affine hp,
        affine (x := base c) (U := Q.map.symm) (le_max_left 1 K) bands.inverse.affine hp⟩)
      (X := X₂) inner
  have hEq : (fun L t => (J.symm.trans (X L t)).trans J) =
      (fun L t => (particle.map.symm.trans (X₃ L t)).trans particle.map) := by
    funext L t
    exact LinearIsometryEquiv.ext fun _ => rfl
  rw [hEq]
  exact after_fixed (c := c) particle.map zero_lt_one low orders (X := X₃) outer

end QG.Scalar.Integration.RegisteredImpulse
