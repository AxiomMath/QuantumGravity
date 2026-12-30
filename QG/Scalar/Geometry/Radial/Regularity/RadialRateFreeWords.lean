import QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryPhysicalWords
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower

/-! Whole-space continuity of ordered free position and velocity readouts. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

open private translateParameter translateParameter_contDiff translateParameter_coordinates
  from QG.Scalar.Geometry.Radial.Regularity.RadialRateTranslatedGraph
open private spatialWord_of_shift from QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryPhysicalWords

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 150000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The free centre at each finite physical word is continuous in the
uniform norm, and in Lebesgue L² for velocities and positive-order
position words. -/
theorem radial_free_centre_physical_words_continuousAt
    (A : Canonical.BH.Continuation g J) (t : ℝ) (c : ScalarModel.Component)
    (l : List Axis) (positionSlot : Bool) :
    let f (s : ℝ) := if positionSlot then position (A.y s) c else velocity (A.y s) c
    (∃ B : ℝ → BoundedField, ContinuousAt B t ∧ ∀ s, ⇑(B s) = spatialDerivative (f s) l) ∧
    (positionSlot = false ∨ 0 < l.length →
      ∃ Y : ℝ → RealL2, ContinuousAt Y t ∧ ∀ s, ⇑(Y s) =ᵐ[volume] spatialDerivative (f s) l) := by
  let q := l.length + 2
  let p (s : ℝ) := coordinates (6+q) (A.y s)
  have hp : ContinuousAt p t := (radial_free_centre_coordinates_continuous A (6+q)).continuousAt
  let G (r : Space3 × Phase) := translateParameter q r.1 r.2
  have hG : ContDiff ℝ (l.length : ℕ) G := translateParameter_contDiff l.length q le_rfl
  have hGphysical (s : ℝ) (x : Space3) :
      G (x,p s) = coordinates 6 (DS.translate (-x) (A.y s)) :=
    translateParameter_coordinates 6 q ((A.lift s).2.1 (6+q)) x
  let B (a : List Axis) (ha : a.length ≤ 4) : Phase →L[ℝ] BoundedField :=
    if positionSlot then phaseSixPositionDerivativeBounded a (ha.trans (by decide)) c
    else phaseSixVelocityDerivativeBounded a ha c
  let f (s : ℝ) := if positionSlot then position (A.y s) c else velocity (A.y s) c
  have hB (a : List Axis) (ha : a.length ≤ 4) (s : ℝ) (x : Space3) :
      ⇑(B a ha (G (x,p s))) = fun r => spatialDerivative (f s) a (r+x) := by
    rw [hGphysical]
    have hY := smoothEnergy_translate (A.lift s).2.1 (-x)
    have hFun (u : Function3) (b : List Axis) (h : ∀ j : ℕ, ContDiff ℝ j u) :
        spatialDerivative (fun r => u (r+x)) b = fun r => spatialDerivative u b (r+x) := by
      clear h
      induction b with
      | nil => rfl
      | cons i b ih =>
        change partialD (spatialDerivative (fun r => u (r+x)) b) i = _
        rw [ih]
        funext r
        change fderiv ℝ (fun y => spatialDerivative u b (y+x)) r (axis i) =
          fderiv ℝ (spatialDerivative u b) (r+x) (axis i)
        rw [fderiv_comp_add_right]
    cases positionSlot
    · simp only [B,f,Bool.false_eq_true,ite_false]
      rw [phaseSixVelocityDerivativeBounded_value a ha c hY,
        show velocity (DS.translate (-x) (A.y s)) c = (fun r => velocity (A.y s) c (r+x)) from
          funext (velocity_translate_neg _ c x)]
      exact hFun _ a (velocity_smooth_order (A.lift s).2.1 c)
    · simp only [B,f,ite_true]
      rw [phaseSixPositionDerivativeBounded_value a (ha.trans (by decide)) c hY,
        show position (DS.translate (-x) (A.y s)) c = (fun r => position (A.y s) c (r+x)) from
          funext (position_translate_neg _ c x)]
      exact hFun _ a (position_smooth_order (A.lift s).2.1 c)
  have hWord {a b : List Axis} (ha : a.length ≤ l.length) (hb : b.length ≤ 4) (s : ℝ) (r : Space3) :
      spatialDifferentialWord (fun x => B b hb (G (x,p s))) a 0 r =
        spatialDerivative (f s) (a++b) r := by
    let E : BoundedField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ r
    have hOne : ContDiff ℝ (l.length : ℕ) (fun x => (B b hb) (G (x,p s))) :=
      ((B b hb).contDiff.comp hG).comp₂ contDiff_id contDiff_const
    have he := spatialDifferentialWord_clm_at E (x := 0) a (hOne.contDiffAt.of_le
      (show (↑a.length : ℕ∞ω) ≤ ↑l.length by exact_mod_cast ha))
    change E (spatialDifferentialWord (fun x => B b hb (G (x,p s))) a 0) = _
    rw [← he]
    have hEval : E ∘ (fun x => B b hb (G (x,p s))) =
        fun x => spatialDerivative (f s) b (r+x) := funext fun x => congrFun (hB b hb s x) r
    rw [hEval]
    rw [spatialWord_of_shift]
    simp only [add_zero,spatialDerivative,List.foldr_append]
  refine ⟨⟨fun s => spatialDifferentialWord (fun x => B [] (by simp) (G (x,p s))) l 0,?_,?_⟩,?_⟩
  · apply spatialDifferentialWord_continuousAt_of_parameter (G := B [] (by simp) ∘ G) hp
      ((B [] (by simp)).contDiff.comp hG).contDiffAt
    exact .of_forall fun _ => rfl
  · intro s
    funext r
    simpa only [List.append_nil] using hWord (a := l) (b := []) le_rfl (by simp) s r
  · intro h
    have ⟨a,b,hEq,hb,hbPos⟩ : ∃ a b, l = a ++ b ∧ b.length ≤ 1 ∧
        (positionSlot = true → 1 ≤ b.length) := by
      cases positionSlot
      · exact ⟨l,[],by simp,by simp,by simp⟩
      · have hne : l ≠ [] := by
          rcases h with h | h
          · cases h
          · exact List.ne_nil_of_length_pos h
        exact ⟨l.dropLast,[l.getLast hne],(List.dropLast_append_getLast hne).symm,by simp,by simp⟩
    have ha : a.length ≤ l.length := by rw [hEq,List.length_append]; omega
    have hb₄ : b.length ≤ 4 := hb.trans (by decide)
    let R : Phase →L[ℝ] RealL2 :=
      if hs : positionSlot = true then phaseSixPositionDerivativeLp b (hbPos hs) (hb.trans (by decide)) c
      else phaseSixVelocityDerivativeLp b (hb.trans (by decide)) c
    let M := (B b hb₄).prod R
    let Z (s : ℝ) := spatialDifferentialWord (fun x => M (G (x,p s))) a 0
    have hZ : ContinuousAt Z t := by
      apply spatialDifferentialWord_continuousAt_of_parameter (G := M ∘ G) hp
        ((M.contDiff.comp hG).contDiffAt.of_le (by exact_mod_cast ha))
      exact .of_forall fun _ => rfl
    refine ⟨fun s => (Z s).2,continuous_snd.continuousAt.comp hZ,fun s => ?_⟩
    have hAc (x : Space3) : M (G (x,p s)) ∈ scalarReadoutAgreement := by
      change ⇑(R (G (x,p s))) =ᵐ[volume] ⇑(B b hb₄ (G (x,p s)))
      rw [hB b hb₄ s x,hGphysical]
      have hY := smoothEnergy_translate (A.lift s).2.1 (-x)
      cases positionSlot
      · simp only [R,f,Bool.false_eq_true,dite_false]
        exact (phaseSixVelocityDerivativeLp_ae b (hb.trans (by decide)) c hY).trans
          (.of_forall fun r => by
            have he := hB b hb₄ s x
            rw [hGphysical,show B b hb₄ = phaseSixVelocityDerivativeBounded b hb₄ c from rfl,
              phaseSixVelocityDerivativeBounded_value b hb₄ c hY] at he
            exact congrFun he r)
      · simp only [R,f,dite_true]
        exact (phaseSixPositionDerivativeLp_ae b (hbPos rfl) (hb.trans (by decide)) c hY).trans
          (.of_forall fun r => by
            have he := hB b hb₄ s x
            rw [hGphysical,show B b hb₄ = phaseSixPositionDerivativeBounded b (hb₄.trans (by decide)) c from rfl,
              phaseSixPositionDerivativeBounded_value b (hb₄.trans (by decide)) c hY] at he
            exact congrFun he r)
    have hSmooth : ContDiffAt ℝ (a.length : ℕ) (fun x => M (G (x,p s))) 0 :=
      (((M.contDiff.comp hG).comp₂ contDiff_id contDiff_const).of_le (by exact_mod_cast ha)).contDiffAt
    have hAgreement := scalarReadout_word_agreement a hSmooth (.of_forall hAc)
    change ⇑(Z s).2 =ᵐ[volume] ⇑(Z s).1 at hAgreement
    refine hAgreement.trans (.of_forall fun r => ?_)
    have hFirst := spatialDifferentialWord_clm_at (ContinuousLinearMap.fst ℝ BoundedField RealL2) a hSmooth
    change (Z s).1 r = _
    have he := congrArg (fun B : BoundedField => B r) hFirst
    change spatialDifferentialWord (fun x => B b hb₄ (G (x,p s))) a 0 r = (Z s).1 r at he
    rw [← he, hWord ha hb₄ s r, ← hEq]

end QG.Scalar.Geometry.Dirichlet
