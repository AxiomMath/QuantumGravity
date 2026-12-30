import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixRotationUniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic

/-! Turn the local rotation uniqueness of the strong phase graph into
radiality of the physical scalar auxiliary fields. -/

noncomputable section

open Filter Metric Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.ScalarModel.BH (units Schedule)
open QG.Canonical.BH.FractionSymbol
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private phaseSixAuxiliary_zero from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

local notation "Rotation" => (Space3 ≃ₗᵢ[ℝ] Space3)
local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private theorem radial_of_local_rotations {Y : Type} (f : Space3 → Y)
    (hfix : ∀ {α : Type} [TopologicalSpace α] {r₀ : α} (U : α → Rotation),
      (∀ i : Axis, Continuous (fun r => U r (axis i))) →
      U r₀ = LinearIsometryEquiv.refl ℝ Space3 →
      ∀ᶠ r in 𝓝 r₀, ∀ x, f ((U r).symm x) = f x) :
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ → f x = f x' := by
  intro x x' h
  by_cases hx : ‖x‖ = 0
  · rw [norm_eq_zero.mp hx, norm_eq_zero.mp (h.symm.trans hx)]
  let T := sphere (0 : Space3) ‖x‖
  have hRank : 1 < Module.rank ℝ Space3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PreconnectedSpace T :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hRank 0 ‖x‖)
  let F (w : T) := f (w : Space3)
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).mpr (by
    intro w
    have hnorm (y : T) : ‖(y : Space3)‖ = ‖x‖ := mem_sphere_zero_iff_norm.mp y.property
    have hw : (w : Space3) ≠ 0 := norm_ne_zero_iff.mp ((hnorm w).trans_ne hx)
    let V : Set T := {y | (w : Space3) + y ≠ 0}
    have hAdd : Continuous (fun y : T => (w : Space3) + y) :=
      continuous_const.add continuous_subtype_val
    have hV : IsOpen V := isOpen_ne.preimage hAdd
    have hwV : w ∈ V := by
      change (w : Space3) + w ≠ 0
      rw [← two_smul ℝ]
      exact smul_ne_zero two_ne_zero hw
    let w₀ : V := ⟨w, hwV⟩
    let D (y : V) : Space3 := (w : Space3) + ((y : T) : Space3)
    have hD : Continuous D := hAdd.comp continuous_subtype_val
    let R := (ℝ ∙ (w : Space3))ᗮ.reflection
    let U (y : V) : Rotation := R.trans (ℝ ∙ D y)ᗮ.reflection
    have hU (i : Axis) : Continuous (fun y => U y (axis i)) := by
      simp only [U, LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonal_apply,
        Submodule.reflection_singleton_apply]
      exact (((continuous_const (y := (2 : ℕ))).smul
        (((hD.inner continuous_const).div (hD.norm.pow 2)
          (fun y => pow_ne_zero _ (norm_ne_zero_iff.mpr y.property))).smul hD)).sub
            continuous_const).neg
    have hU₀ : U w₀ = LinearIsometryEquiv.refl ℝ Space3 := by
      have hSpan : ℝ ∙ D w₀ = ℝ ∙ (w : Space3) := by
        change ℝ ∙ ((w : Space3) + w) = ℝ ∙ (w : Space3)
        rw [← two_smul ℝ, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr two_ne_zero)]
      rw [show U w₀ = R.trans (ℝ ∙ D w₀)ᗮ.reflection from rfl,
        congrArg (fun K : Submodule ℝ Space3 => Kᗮ.reflection) hSpan]
      exact Submodule.reflection_trans_reflection _
    have hSend (y : V) : U y (w : Space3) = ((y : T) : Space3) := by
      have hNorm : ‖(w : Space3)‖ = ‖-((y : T) : Space3)‖ := by
        rw [norm_neg, hnorm w, hnorm (y : T)]
      have hR := Submodule.reflection_sub hNorm
      rw [sub_neg_eq_add] at hR
      change (ℝ ∙ D y)ᗮ.reflection (R (w : Space3)) = _
      rw [show R (w : Space3) = -(w : Space3) from
        Submodule.reflection_orthogonalComplement_singleton_eq_neg _,
        map_neg, show (ℝ ∙ D y)ᗮ.reflection (w : Space3) = _ from hR, neg_neg]
    have hConst : ∀ᶠ y : V in 𝓝 w₀, F (y : T) = F w :=
      (hfix U hU hU₀).mono (fun y hy => by
        have he := hy ((y : T) : Space3)
        rw [← hSend y, LinearIsometryEquiv.symm_apply_apply, hSend y] at he
        exact he.symm)
    change {y : T | F y = F w} ∈ Filter.map (Subtype.val : V → T) (𝓝 w₀) at hConst
    rw [map_nhds_subtype_val, hV.nhdsWithin_eq hwV] at hConst
    exact hConst)
  let x₀ : T := ⟨x, mem_sphere_zero_iff_norm.mpr rfl⟩
  let x₁ : T := ⟨x', mem_sphere_zero_iff_norm.mpr h.symm⟩
  exact hF.apply_eq_of_preconnectedSpace x₀ x₁

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The conformal and lapse slots of any physical scalar radial stationary
endpoint in the actual strong graph ball are constant on physical spheres. -/
theorem continuationCentre_phaseSix_radial_scalar_slots
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) :
    ∃ d > (0 : ℝ), ∀ {y : Amp} {b : Aux} {p : Phase} {v : StrongAux},
      (p, v) ∈ ball (0 : StrongPhaseSixParameter) d →
      SmoothEnergy y → ScalarOnly y → coordinates 6 (A.y t) + p = coordinates 6 y →
      phaseSixAuxiliary (A.a t) (p, v) = b → Energy.Stationary units y 0 b →
      (∀ (U : Rotation) x, position y sc (U x) = position y sc x) →
      (∀ (U : Rotation) x, velocity y sc (U x) = velocity y sc x) →
      ∀ x x' : Space3, ‖x‖ = ‖x'‖ → b.1.1 x = b.1.1 x' ∧ b.2.1 x = b.2.1 x' := by
  obtain ⟨d, hd, hNear⟩ := continuationCentre_phaseSix_nearby_rotations_fix A t hC
  refine ⟨d, hd, fun {y b p v} hp hy hs hc hb hstat hpos hvel => ?_⟩
  let f (x : Space3) := (b.1.1 x, b.2.1 x)
  have hRadial := radial_of_local_rotations f (fun {α} _ {r₀} U hU hU₀ =>
    (hNear hp hy hs hc hb hstat U hU hU₀ (fun r => hpos (U r).symm)
      (fun r => hvel (U r).symm)).mono (fun r he x => by
      have h₁ : (rotatedAux (U r) b).1.1 x = b.1.1 ((U r).symm x) :=
        congrArg b.1.1 (rotation_point (U r) x)
      have h₂ : (rotatedAux (U r) b).2.1 x = b.2.1 ((U r).symm x) :=
        congrArg b.2.1 (rotation_point (U r) x)
      rw [he] at h₁ h₂
      exact Prod.ext h₁.symm h₂.symm))
  exact fun x x' h => Prod.ext_iff.mp (hRadial x x' h)

/-- The installed continuation entrance itself supplies the graph's
stationary endpoint at zero increment and has radial conformal and lapse
slots. -/
theorem continuationCentre_radial_scalar_slots
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∀ x x' : Space3, ‖x‖ = ‖x'‖ →
      (A.a t).1.1 x = (A.a t).1.1 x' ∧ (A.a t).2.1 x = (A.a t).2.1 x' := by
  obtain ⟨_, _, _, hBound⟩ := A.stationary {t} (isCompact_singleton (x := t)) 6
  have hInv := (hBound t (mem_singleton t)).2.2.1
  obtain ⟨d, hd, hRadial⟩ := continuationCentre_phaseSix_radial_scalar_slots A t hInv
  obtain ⟨hScalar, hSmooth, _, hFields, _, hStat, _⟩ := A.lift t
  have hPos (U : Rotation) (x : Space3) :
      position (A.y t) sc (U x) = position (A.y t) sc x := by
    rw [(hFields _).2.1, (hFields x).2.1, U.norm_map]
  have hVel (U : Rotation) (x : Space3) :
      velocity (A.y t) sc (U x) = velocity (A.y t) sc x := by
    rw [(hFields _).2.2, (hFields x).2.2]
    simp only [U.norm_map]
  exact hRadial (mem_ball_self hd : (0 : StrongPhaseSixParameter) ∈ _)
    hSmooth hScalar (add_zero _) (phaseSixAuxiliary_zero _) hStat hPos hVel

end QG.Scalar.Geometry.Dirichlet
