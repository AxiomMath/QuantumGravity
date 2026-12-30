import QG.Scalar.Scattering.Delay.DelayStarColumns
import QG.Scalar.Scattering.Delay.DelayStarQuarticAdjoint
import QG.Scalar.Scattering.Delay.DelayPieceProjection

/-! Bounded skew realization of the exact active-star entry on one piece. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private AllActiveColumns from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private activeCutQuartic_hermitian from QG.Scalar.Scattering.Delay.DelayStarQuarticAdjoint
open private originalActiveCutQuartic originalPairWeightedMarginals originalActiveCutQuartic_left
  originalActiveCutQuartic_right originalActiveCutQuartic_raw rawActiveColumns starActiveColumns from QG.Scalar.Scattering.Delay.DelayStarForms
open private rawActiveColumnsCLM starActiveColumnsCLM rawActiveColumnsCLM_eq starActiveColumnsCLM_eq
  from QG.Scalar.Scattering.Delay.DelayStarColumns
open private delayPna_boundedEnergy from QG.Scalar.Scattering.Delay.DelayCircleGenerator

private def pullbackActiveForm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (Q : G →L[ℂ] G →L⋆[ℂ] ℂ) (U V : E →L[ℂ] G) :
    E →L[ℂ] E →L⋆[ℂ] ℂ :=
  ((compSL E G ℂ (RingHom.id ℂ) (starRingEnd ℂ)).flip V).comp (Q.comp U)

private def rieszBoundedForm {H : Hilbert} (F : H.E →L[ℂ] H.E →L⋆[ℂ] ℂ) : Op H :=
  (InnerProductSpace.toDual ℂ H.E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((compSL H.E ℂ ℂ (starRingEnd ℂ) (starRingEnd ℂ))
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap)).comp F)

private theorem rieszBoundedForm_inner {H : Hilbert} (F : H.E →L[ℂ] H.E →L⋆[ℂ] ℂ)
    (u v : H.E) : ⟪v, rieszBoundedForm F u⟫_ℂ = F u v := by
  rw [← inner_conj_symm, rieszBoundedForm, comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_symm_apply]
  exact Complex.conj_conj _

private def delayStarForm (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) :
    x.H.E →L[ℂ] x.H.E →L⋆[ℂ] ℂ :=
  let P := Pna x d (2+n) a
  let D := delayPieceEnergyCap c d.windows (2+n) a
  let Q := originalActiveCutQuartic p A D n
  let U := (rawActiveColumnsCLM ϑ d.windows n).comp P
  let T := (starActiveColumnsCLM ϑ d.windows n).comp P
  (1 / 4 : ℂ) • (pullbackActiveForm Q U T - pullbackActiveForm Q T U)

/-- Exact bounded generator on occupation 2+n with both active masks
outside the anticommutator and the unchanged original kernel. -/
def delayStarGenerator (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) : Op x.H :=
  rieszBoundedForm (delayStarForm p A d ϑ n a)

private theorem delayStarGenerator_inner (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (u v : x.H.E) :
    let P := Pna x d (2+n) a
    let D := delayPieceEnergyCap c d.windows (2+n) a
    let Q := originalActiveCutQuartic p A D n
    let U := rawActiveColumns d.windows n
    let T := starActiveColumns ϑ d.windows n
    ⟪v, delayStarGenerator p A d ϑ n a u⟫_ℂ =
      (Q (U (P u)) (T (P v)) - Q (T (P u)) (U (P v))) / 4 := by
  rw [delayStarGenerator, rieszBoundedForm_inner]
  simp only [delayStarForm, pullbackActiveForm, smul_apply, sub_apply, comp_apply, compSL_apply,
    flip_apply, rawActiveColumnsCLM_eq, starActiveColumnsCLM_eq, smul_eq_mul]
  ring

theorem delayStarGenerator_skew (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) :
    delayStarGenerator p A d ϑ n a ∈ skewAdjoint (Op x.H) := by
  let X := delayStarGenerator p A d ϑ n a
  rw [skewAdjoint.mem_iff]
  change X.adjoint = -X
  ext u : 1
  apply ext_inner_left ℂ
  intro v
  rw [X.adjoint_inner_right, neg_apply, inner_neg_right, ← inner_conj_symm (X v) u]
  rw [delayStarGenerator_inner, delayStarGenerator_inner]
  simp only [map_div₀, map_sub, map_ofNat]
  let D := delayPieceEnergyCap c d.windows (2+n) a
  have h (U V : AllActiveColumns n) :
      conj (originalActiveCutQuartic p A D n U V) = originalActiveCutQuartic p A D n V U :=
    (activeCutQuartic_hermitian p (pairKernel A c false) (measurable_pairKernel A c false)
      (pairKernel_adjoint A c false) D (originalPairWeightedMarginals p A D) n U V).symm
  rw [h, h]
  ring

theorem delayStarGenerator_support (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) :
    let P := Pna x d (2+n) a
    let X := delayStarGenerator p A d ϑ n a
    P * X = X ∧ X * P = X := by
  let X := delayStarGenerator p A d ϑ n a
  let P := Pna x d (2+n) a
  have hP : P.adjoint = P := (delayPna_selfAdjoint x d (2+n) a).adjoint_eq
  constructor
  · ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [mul_apply_eq_comp, ← P.adjoint_inner_left, hP]
    rw [delayStarGenerator_inner, delayStarGenerator_inner, delayPna_idempotent]
  · ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [mul_apply_eq_comp, delayStarGenerator_inner, delayStarGenerator_inner, delayPna_idempotent]

/-- The realized generator gives the exact principal-value and conserving
section entry on arbitrary Hilbert columns of the fixed piece. -/
theorem delayStarGenerator_entry (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (u v : x.H.E) :
    Canonical.RadialPulse.star A p ϑ d n a u v ⟪v, delayStarGenerator p A d ϑ n a u⟫_ℂ := by
  let U := Pna x d (2+n) a u
  let V := Pna x d (2+n) a v
  have hU := delayPna_boundedEnergy x d (2+n) a u
  have hV := delayPna_boundedEnergy x d (2+n) a v
  refine ⟨delayMaskedStar_sections p A ϑ d n U V hU hV, ?_⟩
  rw [delayStarGenerator_inner, originalActiveCutQuartic_left _ _ _ _ _ _ _ hU hV,
    originalActiveCutQuartic_right _ _ _ _ _ _ _ hU hV]
  let K := pairKernel A c false
  let L (a : Spins n) (k : Shell n) := Canonical.RadialForms.entry p K
    (restrictPair c d.windows (2+n) (spectator x U k a))
    (transform ϑ none (restrictPair c d.windows (2+n) (spectator x V k a)))
  let R (a : Spins n) (k : Shell n) := Canonical.RadialForms.entry p K
    (transform ϑ none (restrictPair c d.windows (2+n) (spectator x U k a)))
    (restrictPair c d.windows (2+n) (spectator x V k a))
  let := conservation_sigmaFinite (p.coarea 2 2 (by decide) (by decide))
  have hi (a : Spins n) : Integrable (L a) volume ∧ Integrable (R a) volume :=
    let h := delayMaskedStar_contractions_integrable p A ϑ d.windows n U V hU hV a
    ⟨h.1.integral_prod_left, h.2.integral_prod_left⟩
  let B : ℂ := Canonical.RadialForms.coefficient 2 2 n
  change (B * (∑ a, ∫ k, L a k) - B * (∑ a, ∫ k, R a k)) / 4 =
    B * (∑ a, ∫ k, (L a k - R a k) / 4)
  have he (a : Spins n) : (∫ k, (L a k - R a k) / 4) =
      ((∫ k, L a k) - (∫ k, R a k)) / 4 := by
    rw [integral_div, integral_sub (hi a).1 (hi a).2]
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

theorem delayActiveCutQuartic_piece (p : Packets x) (A : CollisionData)
    (d : Design c M) (n : ℕ) (a : ℤ) (u v : x.H.E) :
    let P := Pna x d (2+n) a
    let D := delayPieceEnergyCap c d.windows (2+n) a
    let Q := originalActiveCutQuartic p A D n
    Q (rawActiveColumns d.windows n (P u)) (rawActiveColumns d.windows n (P v)) =
      ⟪v, (P * delayPieceQuartic p A d (2+n) a * P) u⟫_ℂ := by
  let P := Pna x d (2+n) a
  let D := delayPieceEnergyCap c d.windows (2+n) a
  have hU := delayPna_boundedEnergy x d (2+n) a u
  have hP : P.adjoint = P := (delayPna_selfAdjoint x d (2+n) a).adjoint_eq
  change originalActiveCutQuartic p A D n (rawActiveColumns d.windows n (P u))
    (rawActiveColumns d.windows n (P v)) = ⟪v, P (delayMaskedQuartic p A d.windows (2+n) D (P u))⟫_ℂ
  rw [originalActiveCutQuartic_raw p A d.windows n (P u) (P v) hU]
  rw [← P.adjoint_inner_left, hP]
  exact (delayMaskedQuartic_entry p A d.windows n D (P u) (P v)
    (Or.inl ⟨hU, delayPna_numberProjection x d (2+n) a u⟩)).2.symm

end QG.Scalar.Scattering
