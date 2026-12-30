import QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryOrbits
import QG.Scalar.Geometry.Radial.Regularity.RadialRateOrbitWords
import QG.Scalar.Geometry.Radial.Regularity.RadialRateReadoutAgreement

/-! Physical bounded and L² words of the time-continuous auxiliary orbits. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit
open private spatialDifferentialWord_eventuallyEq from QG.Scalar.Geometry.Radial.Regularity.RadialRateOrbitWords

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 150000

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem auxiliary_shift_slot (U : StrongAux) (x : Space3) (q : AuxiliarySlot) :
    ⇑(dirichletValue 4 (strongAuxiliaryShift x U q)) =
      fun r => auxiliarySlot (nativeAuxiliaryIncrement U) q (r+x) := by
  rw [← nativeAuxiliaryIncrement_slot,nativeAuxiliaryIncrement_shift,auxiliarySlot_shiftAuxFields]

private theorem auxiliary_shift_partialD (U : StrongAux) (x : Space3) (q : AuxiliarySlot) (i : Axis) :
    ⇑(strongScalarDerivativeBounded [i] (by simp) (strongAuxiliaryShift x U q)) =
      fun r => partialD (auxiliarySlot (nativeAuxiliaryIncrement U) q) i (r+x) := by
  rw [strongScalarDerivativeOne_value,auxiliary_shift_slot]
  funext r
  simp only [partialD,fderiv_comp_add_right]

private theorem spatialWord_of_shift {f : Function3} (l : List Axis) (r : Space3) :
    spatialDifferentialWord (fun x => f (r+x)) l =
      fun x => spatialDerivative f l (r+x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [spatialDifferentialWord_cons,ih]
    funext x
    change fderiv ℝ (fun y => spatialDerivative f l (r+y)) x (axis i) =
      fderiv ℝ (spatialDerivative f l) (r+x) (axis i)
    rw [show (fun y => spatialDerivative f l (r+y)) = (fun y => spatialDerivative f l (y+r)) by
      funext y
      rw [add_comm r y]]
    rw [fderiv_comp_add_right,add_comm x r]

/-- A strong auxiliary orbit backed by a smooth chart has continuous
physical bounded readouts at every available order and $L^2$ readouts
at every positive available order. -/
theorem auxiliary_orbit_physical_words
    {b : ℝ → StrongAux} {G : Space3 × Phase → StrongAux} {p : ℝ → Phase} {t : ℝ}
    (hp : ContinuousAt p t) {n : ℕ} (hG : ContDiffAt ℝ n G (0,p t))
    (hEq : ∀ᶠ z : ℝ × Space3 in 𝓝 (t,0), strongAuxiliaryShift z.2 (b z.1) = G (z.2,p z.1))
    (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ n) :
    (∃ B : ℝ → BoundedField, ContinuousAt B t ∧ ∀ᶠ s in 𝓝 t,
      ⇑(B s) = spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement (b s)) q) l) ∧
    (0 < l.length → ∃ Y : ℝ → RealL2, ContinuousAt Y t ∧ ∀ᶠ s in 𝓝 t,
      ⇑(Y s) =ᵐ[volume] spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement (b s)) q) l) := by
  let O (s : ℝ) (x : Space3) := strongAuxiliaryShift x (b s)
  have hLocal (j : ℕ) (hj : j ≤ n) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ j (O s) 0 := by
    have hG' : ContDiffAt ℝ j G (0,p t) := hG.of_le (by exact_mod_cast hj)
    obtain ⟨S,hS,hGS⟩ := hG'.contDiffOn (le_refl _) (by simp)
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hS
    have hNear : ∀ᶠ s in 𝓝 t, (0,p s) ∈ Metric.ball ((0 : Space3),p t) r := by
      have hC : ContinuousAt (fun s => ((0 : Space3),p s)) t := continuousAt_const.prodMk hp
      exact hC.eventually (Metric.ball_mem_nhds _ hr)
    rw [nhds_prod_eq] at hEq
    filter_upwards [hEq.curry,hNear] with s hs hsNear
    have hA : ContDiffAt ℝ j G (0,p s) :=
      (hGS.mono hSub).contDiffAt (Metric.isOpen_ball.mem_nhds hsNear)
    exact (hA.comp 0 (f := fun x : Space3 => (x,p s))
      (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq hs
  let L : StrongAux →L[ℝ] BoundedField := (dirichletValue 4).comp (ContinuousLinearMap.proj q)
  refine ⟨⟨fun s => spatialDifferentialWord (L ∘ O s) l 0,?_,?_⟩,?_⟩
  · exact spatialDifferentialWord_continuousAt_of_parameter (G := L ∘ G) hp
      (L.contDiff.contDiffAt.comp _ (f := G) (hG.of_le (by exact_mod_cast hl)))
      (hEq.mono fun _ hs => congrArg L hs)
  · filter_upwards [hLocal l.length hl] with s hs
    funext r
    let E : BoundedField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ r
    have hZ : ContDiffAt ℝ (l.length : ℕ) (L ∘ O s) 0 := L.contDiff.contDiffAt.comp 0 hs
    have he := spatialDifferentialWord_clm_at E l hZ
    change E (spatialDifferentialWord (L ∘ O s) l 0) = _
    rw [← he]
    have hFn : E ∘ L ∘ O s = fun x => auxiliarySlot (nativeAuxiliaryIncrement (b s)) q (r+x) :=
      funext fun x => congrFun (auxiliary_shift_slot (b s) x q) r
    rw [hFn,spatialWord_of_shift]
    simp only [add_zero]
  · intro hPos
    have hne : l ≠ [] := List.ne_nil_of_length_pos hPos
    obtain ⟨a,i,rfl⟩ : ∃ a i, l = a ++ [i] :=
      ⟨l.dropLast,l.getLast hne,(List.dropLast_append_getLast hne).symm⟩
    have ha : a.length ≤ n := by simp only [List.length_append,List.length_singleton] at hl; omega
    let M : StrongAux →L[ℝ] ScalarReadout :=
      ((strongScalarDerivativeBounded [i] (by simp)).prod
        (strongScalarDerivativeTwo [i] (by simp) (by simp))).comp (ContinuousLinearMap.proj q)
    let Y (s : ℝ) := spatialDifferentialWord (M ∘ O s) a 0
    have hC : ContinuousAt Y t :=
      spatialDifferentialWord_continuousAt_of_parameter (G := M ∘ G) hp
        (M.contDiff.contDiffAt.comp _ (f := G) (hG.of_le (by exact_mod_cast ha)))
        (hEq.mono fun _ hs => congrArg M hs)
    refine ⟨fun s => (Y s).2,continuous_snd.continuousAt.comp hC,?_⟩
    filter_upwards [hLocal a.length ha] with s hs
    have hZ : ContDiffAt ℝ (a.length : ℕ) (M ∘ O s) 0 := M.contDiff.contDiffAt.comp 0 hs
    have hMem : ∀ᶠ x in 𝓝 (0 : Space3), (M ∘ O s) x ∈ scalarReadoutAgreement :=
      .of_forall fun x => strongScalarDerivativeOne_agrees i (O s x q)
    have hA := scalarReadout_word_agreement a hZ hMem
    change ⇑(Y s).2 =ᵐ[volume] ⇑(Y s).1 at hA
    refine hA.trans (.of_forall fun r => ?_)
    let E : ScalarReadout →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ r).comp (ContinuousLinearMap.fst ℝ BoundedField RealL2)
    change E (Y s) = _
    have he := spatialDifferentialWord_clm_at E a hZ
    rw [show E (Y s) = _ from he.symm]
    have hFn : E ∘ M ∘ O s =
        fun x => partialD (auxiliarySlot (nativeAuxiliaryIncrement (b s)) q) i (r+x) :=
      funext fun x => congrFun (auxiliary_shift_partialD (b s) x q i) r
    rw [hFn,spatialWord_of_shift]
    simp only [add_zero,spatialDerivative,List.foldr_append,List.foldr_cons,List.foldr_nil]

/-- The actual stationary centre and fixed-direction tangent have strong
time-continuous bounded and positive-order L² spatial jets. -/
theorem radial_selected_auxiliary_physical_words_continuousAt
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ b v : ℝ → StrongAux,
      (∀ᶠ s in 𝓝 t, nativeAuxiliaryIncrement (b s) = A.a s ∧
        ∀ q x, HasDerivAt (fun u : ℝ => auxiliarySlot (A.solve s (A.y s + u • w)) q x)
          (auxiliarySlot (nativeAuxiliaryIncrement (v s)) q x) 0) ∧
      ∀ (a : Bool) (q : AuxiliarySlot) (l : List Axis), l.length ≤ n →
        let f (s : ℝ) := auxiliarySlot (nativeAuxiliaryIncrement (if a then v s else b s)) q
        (∃ B : ℝ → BoundedField, ContinuousAt B t ∧ ∀ᶠ s in 𝓝 t,
          ⇑(B s) = spatialDerivative (f s) l) ∧
        (0 < l.length → ∃ Y : ℝ → RealL2, ContinuousAt Y t ∧ ∀ᶠ s in 𝓝 t,
          ⇑(Y s) =ᵐ[volume] spatialDerivative (f s) l) := by
  obtain ⟨m,b,v,G,hG,hNative,hEq⟩ := radial_selected_auxiliary_orbits_in_frozen_chart A t w hw n
  have hp : ContinuousAt (fun s => coordinates m (A.y s)) t :=
    (radial_free_centre_coordinates_continuous A m).continuousAt
  refine ⟨b,v,hNative,fun a q l hl => ?_⟩
  cases a
  · exact auxiliary_orbit_physical_words (G := Prod.fst ∘ G) hp hG.fst
      (hEq.mono fun _ hs => congrArg Prod.fst hs) q l hl
  · exact auxiliary_orbit_physical_words (G := Prod.snd ∘ G) hp hG.snd
      (hEq.mono fun _ hs => congrArg Prod.snd hs) q l hl

end QG.Scalar.Geometry.Dirichlet
