import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityRestComparison

/-! The concrete three-particle rest carrier with both length cuts retained. -/

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

set_option maxHeartbeats 1500000

/-- The regular triple rest sector for one scalar parity, in its two length
cuts with the Hilbert sum norm. The disregarded singular triples are null. -/
abbrev TripleRestParity (odd : Bool) :=
  PiLp 2 (fun b : Bool => tripleBodyParity b odd)

/-- Proper rotation on all regular triples of the specified scalar parity. -/
def tripleRestRotation (odd : Bool) (h : VacancySO3) :
    TripleRestParity odd ≃ₗᵢ[ℂ] TripleRestParity odd :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun b => tripleParityRotation b odd h)

/-- Momentum reversal on the screened triple rest sector. -/
def tripleRestMate (odd : Bool) : TripleRestParity odd ≃ₗᵢ⋆[ℂ] TripleRestParity odd where
  toEquiv :=
    { toFun := fun x => WithLp.toLp 2 fun b => tripleParityMate b odd (x.ofLp b)
      invFun := fun x => WithLp.toLp 2 fun b => tripleParityMate b odd (x.ofLp b)
      left_inv := fun x => WithLp.ofLp_injective 2
        (funext fun b => tripleParityMate_involutive b odd (x.ofLp b))
      right_inv := fun x => WithLp.ofLp_injective 2
        (funext fun b => tripleParityMate_involutive b odd (x.ofLp b)) }
  map_add' x y :=
    WithLp.ofLp_injective 2 (funext fun b => (tripleParityMate b odd).map_add (x.ofLp b) (y.ofLp b))
  map_smul' a x :=
    WithLp.ofLp_injective 2 (funext fun b => (tripleParityMate b odd).map_smulₛₗ a (x.ofLp b))
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun b => tripleParityMate b odd (x.ofLp b) : TripleRestParity odd)‖ = ‖x‖
    simp only [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      LinearIsometryEquiv.norm_map]

theorem measurable_tripleRestRotation (odd : Bool) (x : TripleRestParity odd) :
    Measurable (fun h : VacancySO3 => tripleRestRotation odd h x) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun b =>
    measurable_tripleParityRotation b odd (x.ofLp b))

theorem tripleRestRotation_mul (odd : Bool) (h k : VacancySO3) (x : TripleRestParity odd) :
    tripleRestRotation odd (h * k) x = tripleRestRotation odd h (tripleRestRotation odd k x) := by
  apply WithLp.ofLp_injective 2
  exact funext fun b => tripleParityRotation_mul b odd h k (x.ofLp b)

theorem tripleRestMate_involutive (odd : Bool) : Involutive (tripleRestMate odd) := by
  intro x
  apply WithLp.ofLp_injective 2
  exact funext fun b => tripleParityMate_involutive b odd (x.ofLp b)

theorem tripleRestMate_commutes (odd : Bool) (h : VacancySO3) :
    Function.Commute (tripleRestMate odd) (tripleRestRotation odd h) := by
  intro x
  apply WithLp.ofLp_injective 2
  exact funext fun b => tripleParityMate_commutes b odd h (x.ofLp b)

private def restCutInclusion (V : Bool → Type*) [∀ b, NormedAddCommGroup (V b)]
    [∀ b, NormedSpace ℂ (V b)] (b : Bool) : V b →ₗᵢ[ℂ] PiLp 2 V where
  toLinearMap :=
    (WithLp.linearEquiv 2 ℂ ((i : Bool) → V i)).symm.toLinearMap.comp (LinearMap.single ℂ V b)
  norm_map' x := PiLp.norm_single 2 V b x

private def tripleRestCutInclusion (b odd : Bool) :
    tripleBodyParity b odd →ₗᵢ[ℂ] TripleRestParity odd :=
  restCutInclusion (fun i => ↥(tripleBodyParity i odd)) b

private theorem tripleRestCutInclusion_rotate (b odd : Bool) (h : VacancySO3)
    (x : tripleBodyParity b odd) :
    tripleRestCutInclusion b odd (tripleParityRotation b odd h x) =
      tripleRestRotation odd h (tripleRestCutInclusion b odd x) :=
  (LinearIsometryEquiv.piLpCongrRight_single (p := 2)
    (fun i => tripleParityRotation i odd h) b x).symm

private theorem tripleRestCutInclusion_mate (b odd : Bool) (x : tripleBodyParity b odd) :
    tripleRestCutInclusion b odd (tripleParityMate b odd x) =
      tripleRestMate odd (tripleRestCutInclusion b odd x) := by
  apply WithLp.ofLp_injective 2
  funext j
  change (PiLp.single 2 b (tripleParityMate b odd x) : TripleRestParity odd).ofLp j =
    tripleParityMate j odd ((PiLp.single 2 b x : TripleRestParity odd).ofLp j)
  exact (Pi.apply_single (fun i => tripleParityMate i odd)
    (fun i => (tripleParityMate i odd).toLinearEquiv.map_zero) b x j).symm

/-- A single length cut maps onto the full three-particle rest sector of
the same parity tensored with its prescribed velocity range. -/
theorem exists_fullTripleVelocityCutComparison (b odd : Bool) :
    ∃ E : tripleBodyParity b odd ≃ₗᵢ[ℂ] RestVelocityCut b (TripleRestParity odd),
      (∀ h x, E (tripleParityRotation b odd h x) =
        restVelocityRotation b h (tripleRestRotation odd h) (E x)) ∧
      (∀ x, E (tripleParityMate b odd x) =
        restVelocityMate b (tripleRestMate odd) (tripleRestMate_involutive odd) (E x)) := by
  let : ∀ i, InnerProductSpace ℂ ↥(tripleBodyParity i odd) :=
    fun i => Submodule.innerProductSpace (tripleBodyParity i odd)
  let : InnerProductSpace ℂ (TripleRestParity odd) :=
    PiLp.innerProductSpace (fun i => ↥(tripleBodyParity i odd))
  have comparison := @exists_restVelocityCutComparison (TripleRestParity odd)
    inferInstance (inferInstance : InnerProductSpace ℂ (TripleRestParity odd))
    inferInstance inferInstance inferInstance inferInstance b odd
  have h := comparison (tripleRestRotation odd) (tripleRestMate odd)
    (measurable_tripleRestRotation odd) (tripleRestRotation_mul odd)
    (tripleRestMate_involutive odd) (tripleRestMate_commutes odd)
    (tripleRestCutInclusion b odd) (tripleRestCutInclusion_rotate b odd)
    (tripleRestCutInclusion_mate b odd)
  exact h

end QG.Scalar.Scattering.AnnularFrame
