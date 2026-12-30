import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestMeasureAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleEnergy

/-! Bringing the extra hyperboloid leg of the velocity-extended carrier to
the rest frame of the packet's total momentum. -/

noncomputable section
open Filter MeasureTheory Set Function
open scoped ENNReal Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private restSpatialIsometry restFix_apply
  from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private velocityFour_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction
open private reverseFour reserve_boost_reverse
  from QG.Scalar.Scattering.Reserves.ReserveMate

set_option maxHeartbeats 280000

/-- Spatial coordinates of an external velocity in the rest frame of the
packet with total unit velocity `v`. -/
def velocityToRest (v u : Space3) : Space3 :=
  velocityAction (inverseBoost (rotationlessBoost v)) u

/-- Undo the rest labeling at the same total velocity. -/
def velocityFromRest (v u : Space3) : Space3 :=
  velocityAction (rotationlessBoost v) u

@[simp] theorem velocityToRest_fromRest (v u : Space3) :
    velocityToRest v (velocityFromRest v u) = u := by
  unfold velocityToRest velocityFromRest
  change ((rotationlessBoost v).L.symm
    (velocityFour (velocityAction (rotationlessBoost v) u))).2 = u
  rw [velocityFour_action, LinearEquiv.symm_apply_apply]
  rfl

@[simp] theorem velocityFromRest_toRest (v u : Space3) :
    velocityFromRest v (velocityToRest v u) = u := by
  unfold velocityToRest velocityFromRest
  change ((rotationlessBoost v).L
    (velocityFour (velocityAction (inverseBoost (rotationlessBoost v)) u))).2 = u
  rw [velocityFour_action]
  change ((rotationlessBoost v).L ((rotationlessBoost v).L.symm (velocityFour u))).2 = u
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem measurable_velocityToRest : Measurable (uncurry velocityToRest) := by
  change Measurable (fun p : Space3 × Space3 =>
    (rest (velocityFour p.1) (velocityFour p.2)).2)
  unfold rest boostTo velocityFour invariantMass minkowski
  fun_prop

theorem measurable_velocityFromRest : Measurable (uncurry velocityFromRest) := by
  change Measurable (fun p : Space3 × Space3 =>
    (boostTo (velocityFour p.1) (velocityFour p.2)).2)
  unfold boostTo velocityFour invariantMass minkowski
  fun_prop

theorem velocityToRest_action (A : Lorentz) (v u : Space3) :
    velocityToRest (velocityAction A v) (velocityAction A u) =
      velocityAction (velocityRestRotation A v) (velocityToRest v u) := by
  change ((rotationlessBoost (velocityAction A v)).L.symm
    (velocityFour (velocityAction A u))).2 =
      ((velocityRestRotation A v).L (velocityFour
        (velocityAction (inverseBoost (rotationlessBoost v)) u))).2
  rw [velocityFour_action, velocityFour_action]
  change ((rotationlessBoost (velocityAction A v)).L.symm (A.L (velocityFour u))).2 =
    ((rotationlessBoost (velocityAction A v)).L.symm
      (A.L ((rotationlessBoost v).L ((rotationlessBoost v).L.symm (velocityFour u))))).2
  rw [LinearEquiv.apply_symm_apply]

theorem velocityToRest_reverse (v u : Space3) :
    velocityToRest (-v) (-u) = -velocityToRest v u := by
  change (rest (velocityFour (-v)) (velocityFour (-u))).2 =
    -(rest (velocityFour v) (velocityFour u)).2
  rw [velocityFour_neg, velocityFour_neg]
  unfold rest
  have h (p : Four) : ((reverseFour p).1, -(reverseFour p).2) =
      reverseFour (p.1, -p.2) := rfl
  rw [h, reserve_boost_reverse]
  rfl

theorem velocityToRest_action_norm (A : Lorentz) (v u : Space3) :
    ‖velocityToRest (velocityAction A v) (velocityAction A u)‖ =
      ‖velocityToRest v u‖ := by
  rw [velocityToRest_action]
  let R := velocityRestRotation A v
  have hR := velocityRestRotation_unit A v
  change ‖(R.L (velocityFour (velocityToRest v u))).2‖ = _
  rw [restFix_apply R hR]
  exact (restSpatialIsometry R hR).norm_map _

abbrev ExtendedVelocitySpace (n : ℕ) := OccupationVelocitySpace n × Space3

def extendedVelocityMeasure (ϑ : Cutoff) (n : ℕ) : Measure (ExtendedVelocitySpace n) :=
  (occupationVelocityProduct ϑ n).prod velocityMeasure

private theorem measurable_extendedVelocityPair (n : ℕ) :
    Measurable (fun p : ExtendedVelocitySpace n => (p.1.2.1, p.2)) := by
  have hf : Measurable (Prod.fst : ExtendedVelocitySpace n → OccupationVelocitySpace n) :=
    measurable_fst
  have hs : Measurable (Prod.snd : ExtendedVelocitySpace n → Space3) := measurable_snd
  exact hf.snd.fst.prodMk hs

private theorem measurable_extendedVelocityChange (n : ℕ)
    (g : Space3 → Space3 → Space3) (hg : Measurable (uncurry g)) :
    Measurable (fun p : ExtendedVelocitySpace n => (p.1, g p.1.2.1 p.2)) := by
  have hf : Measurable (Prod.fst : ExtendedVelocitySpace n → OccupationVelocitySpace n) :=
    measurable_fst
  have hsecond : Measurable (fun p : ExtendedVelocitySpace n => g p.1.2.1 p.2) :=
    hg.comp (measurable_extendedVelocityPair n)
  exact hf.prodMk hsecond

/-- The full change of variables leaves log mass, total velocity and the
rest shell unchanged and converts only the extra hyperboloid coordinate. -/
def extendedVelocityCoordinates (n : ℕ) : ExtendedVelocitySpace n ≃ᵐ ExtendedVelocitySpace n where
  toFun p := (p.1, velocityToRest p.1.2.1 p.2)
  invFun p := (p.1, velocityFromRest p.1.2.1 p.2)
  left_inv _p := Prod.ext rfl (velocityFromRest_toRest _ _)
  right_inv _p := Prod.ext rfl (velocityToRest_fromRest _ _)
  measurable_toFun :=
    measurable_extendedVelocityChange n velocityToRest measurable_velocityToRest
  measurable_invFun :=
    measurable_extendedVelocityChange n velocityFromRest measurable_velocityFromRest

private instance extendedVelocityProduct_sfinite (ϑ : Cutoff) (n : ℕ) :
    SFinite (occupationVelocityProduct ϑ n) := by
  unfold occupationVelocityProduct
  infer_instance

theorem extendedVelocityCoordinates_measurePreserving (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (extendedVelocityCoordinates n) (extendedVelocityMeasure ϑ n)
      (extendedVelocityMeasure ϑ n) := by
  let e := extendedVelocityCoordinates n
  let μ := occupationVelocityProduct ϑ n
  let ν := velocityMeasure
  have : SFinite ν := by unfold ν velocityMeasure; infer_instance
  refine ⟨e.measurable, ?_⟩
  change Measure.map e (μ.prod ν) = μ.prod ν
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF e.measurable]
  have hcomp : Measurable (F ∘ e) := hF.comp e.measurable
  change (∫⁻ p, (F ∘ e) p ∂μ.prod ν) = ∫⁻ p, F p ∂μ.prod ν
  rw [lintegral_prod _ hcomp.aemeasurable, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro p
  let g : Space3 → Space3 := velocityToRest p.2.1
  have hg : MeasurePreserving g ν ν :=
    velocityAction_measurePreserving (inverseBoost (rotationlessBoost p.2.1))
  have htest : Measurable (fun u : Space3 => F (p,u)) := hF.comp measurable_prodMk_left
  change (∫⁻ u, F (p,g u) ∂ν) = ∫⁻ u, F (p,u) ∂ν
  exact hg.lintegral_comp htest

theorem extendedVelocityCoordinates_symm_measurePreserving (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (extendedVelocityCoordinates n).symm (extendedVelocityMeasure ϑ n)
      (extendedVelocityMeasure ϑ n) :=
  (extendedVelocityCoordinates_measurePreserving ϑ n).symm _

/-- The norm-preserving transport from the lab extra velocity to the rest
extra velocity, for any complex normed coefficient space. -/
def extendedVelocityLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (ϑ : Cutoff) (n : ℕ) :
    Lp G 2 (extendedVelocityMeasure ϑ n) ≃ₗᵢ[ℂ] Lp G 2 (extendedVelocityMeasure ϑ n) := by
  let e := extendedVelocityCoordinates n
  let he := extendedVelocityCoordinates_measurePreserving ϑ n
  let hei := extendedVelocityCoordinates_symm_measurePreserving ϑ n
  refine { Lp.compMeasurePreservingₗᵢ ℂ e.symm hei with
    invFun := Lp.compMeasurePreserving e he
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hei f) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hei)] with p hp hq
    exact hp.trans (hq.trans (congrArg f (e.symm_apply_apply p)))
  · intro f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e he f) hei,
      hei.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f he)] with p hp hq
    exact hp.trans (hq.trans (congrArg f (e.apply_symm_apply p)))

theorem ae_extendedVelocityLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (ϑ : Cutoff) (n : ℕ) (f : Lp G 2 (extendedVelocityMeasure ϑ n)) :
    extendedVelocityLp ϑ n f =ᵐ[extendedVelocityMeasure ϑ n] f ∘ (extendedVelocityCoordinates n).symm :=
  Lp.coeFn_compMeasurePreserving f (extendedVelocityCoordinates_symm_measurePreserving ϑ n)

theorem ae_extendedVelocityLp_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (ϑ : Cutoff) (n : ℕ) (f : Lp G 2 (extendedVelocityMeasure ϑ n)) :
    (extendedVelocityLp ϑ n).symm f =ᵐ[extendedVelocityMeasure ϑ n] f ∘ extendedVelocityCoordinates n :=
  Lp.coeFn_compMeasurePreserving f (extendedVelocityCoordinates_measurePreserving ϑ n)

/-- The rest ball and its complement pull back to the indicated lab
velocity condition, without dropping any part of the extended carrier. -/
theorem extendedVelocityLp_support_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (ϑ : Cutoff) (n : ℕ) (S : Set Space3) (f : Lp G 2 (extendedVelocityMeasure ϑ n)) :
    (∀ᵐ p ∂extendedVelocityMeasure ϑ n, p.2 ∉ S → extendedVelocityLp ϑ n f p = 0) ↔
    (∀ᵐ p ∂extendedVelocityMeasure ϑ n, velocityToRest p.1.2.1 p.2 ∉ S → f p = 0) := by
  let e := extendedVelocityCoordinates n
  let he := extendedVelocityCoordinates_measurePreserving ϑ n
  let hei := extendedVelocityCoordinates_symm_measurePreserving ϑ n
  have hcoe : extendedVelocityLp ϑ n f =ᵐ[extendedVelocityMeasure ϑ n] f ∘ e.symm :=
    ae_extendedVelocityLp ϑ n f
  constructor
  · intro h
    filter_upwards [he.quasiMeasurePreserving.ae h, he.quasiMeasurePreserving.ae hcoe]
      with p hp hq hS
    exact (congrArg f (e.symm_apply_apply p)).symm.trans (hq.symm.trans (hp hS))
  · intro h
    filter_upwards [hei.quasiMeasurePreserving.ae h, hcoe] with p hp hq hS
    apply hq.trans
    apply hp
    change (e (e.symm p)).2 ∉ S
    rwa [e.apply_symm_apply]

/-- Tonelli disintegration of the lab product using the rest velocity
coordinate on the extra leg. -/
theorem lintegral_extendedVelocityCoordinates (ϑ : Cutoff) (n : ℕ)
    (F : ExtendedVelocitySpace n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (extendedVelocityCoordinates n p) ∂extendedVelocityMeasure ϑ n) =
    ∫⁻ z, (∫⁻ u, F (z, u) ∂velocityMeasure) ∂occupationVelocityProduct ϑ n :=
  ((extendedVelocityCoordinates_measurePreserving ϑ n).lintegral_comp hF).trans
    (lintegral_prod F hF.aemeasurable)

end QG.Scalar.Scattering.AnnularFrame
