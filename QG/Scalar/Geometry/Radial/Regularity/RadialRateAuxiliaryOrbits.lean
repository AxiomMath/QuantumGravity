import QG.Scalar.Geometry.Radial.Regularity.RadialRateTranslatedGraph

/-! Spatial translation orbits of the actual selected auxiliary variations. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation
open private translate_smul from QG.Scalar.Geometry.Dirichlet.TranslationLaw
open private translate_zero from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual
open private shiftL shiftL_apply phaseSixAuxiliary_eq_native
  translateParameter translateParameter_contDiff translateParameter_coordinates from QG.Scalar.Geometry.Radial.Regularity.RadialRateTranslatedGraph

set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The full auxiliary centre and its selected tangent have a common
order-six translation formula. Arbitrary finite spatial smoothness uses
a finite number of additional weights on the free centre. -/
theorem radial_selected_auxiliary_orbits_in_frozen_chart
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ (m : ℕ) (b v : ℝ → StrongAux) (G : Space3 × Phase → StrongAux × StrongAux),
      ContDiffAt ℝ n G (0,coordinates m (A.y t)) ∧
      (∀ᶠ s in 𝓝 t, nativeAuxiliaryIncrement (b s) = A.a s ∧
        ∀ q x, HasDerivAt (fun u : ℝ => auxiliarySlot (A.solve s (A.y s + u • w)) q x)
          (auxiliarySlot (nativeAuxiliaryIncrement (v s)) q x) 0) ∧
      ∀ᶠ z : ℝ × Space3 in 𝓝 (t,0),
        (strongAuxiliaryShift z.2 (b z.1), strongAuxiliaryShift z.2 (v z.1)) =
          G (z.2,coordinates m (A.y z.1)) := by
  obtain ⟨ε,hε,Z,U,_,hZ,hU,hSelected,hShift⟩ :=
    radial_selected_affine_germs_shift_in_frozen_chart A t w hw (n+1)
  let l := n+2
  let m := 6+l
  let p (s : ℝ) := coordinates 6 (A.y s) - coordinates 6 (A.y t)
  let W := coordinates 6 w
  let b (s : ℝ) := U + Z (p s)
  let v (s : ℝ) := fderiv ℝ Z (p s) W
  let K (r : Space3 × Phase) := translateParameter l r.1 r.2 - coordinates 6 (A.y t)
  let D (x : Space3) := translateParameter l x (coordinates m w)
  let G (r : Space3 × Phase) := (U + Z (K r), fderiv ℝ Z (K r) (D r.1))
  have hAt : ContDiffAt ℝ (n+1 : ℕ) Z 0 :=
    hZ.contDiffAt (ball_mem_nhds (0 : Phase) hε)
  have hTranslate : ContDiff ℝ n (fun r : Space3 × Phase => translateParameter l r.1 r.2) :=
    translateParameter_contDiff n l (show n+2 ≤ l from le_rfl)
  have hKc : ContDiff ℝ n K := hTranslate.sub (contDiff_const (c := coordinates 6 (A.y t)))
  have hIncl : ContDiff ℝ n (fun x : Space3 => (x,coordinates m w)) :=
    contDiff_id.prodMk contDiff_const
  have hDc : ContDiff ℝ n D := by
    have h := hTranslate.comp (f := fun x : Space3 => (x,coordinates m w)) hIncl
    simpa only [D, Function.comp_def,Prod.fst,Prod.snd] using h
  have hpK (s : ℝ) (x : Space3) :
      K (x,coordinates m (A.y s)) = coordinates 6 (DS.translate (-x) (A.y s)) - coordinates 6 (A.y t) := by
    dsimp only [K]
    rw [translateParameter_coordinates 6 l ((A.lift s).2.1 m)]
  have hD (x : Space3) : D x = coordinates 6 (DS.translate (-x) w) :=
    translateParameter_coordinates 6 l (hw m) x
  have hK₀ : K (0,coordinates m (A.y t)) = 0 := by rw [hpK,neg_zero,translate_zero,sub_self]
  have hG : ContDiffAt ℝ n G (0,coordinates m (A.y t)) := by
    have hZd : ContDiffAt ℝ n (fderiv ℝ Z) (K (0,coordinates m (A.y t))) := by
      rw [hK₀]
      exact hAt.fderiv_right (by simp)
    have hZc : ContDiffAt ℝ n Z (K (0,coordinates m (A.y t))) := by
      rw [hK₀]
      exact hAt.of_le (by simp)
    have hDcomp : ContDiff ℝ n (fun r : Space3 × Phase => D r.1) :=
      hDc.comp (f := Prod.fst) contDiff_fst
    have hC : ContDiffAt ℝ n (fun r => fderiv ℝ Z (K r)) (0,coordinates m (A.y t)) :=
      hZd.comp _ (f := K) hKc.contDiffAt
    have hR : ContDiffAt ℝ n (fun r : Space3 × Phase => fderiv ℝ Z (K r) (D r.1))
        (0,coordinates m (A.y t)) := hC.clm_apply hDcomp.contDiffAt
    exact (contDiffAt_const.add (hZc.comp _ (f := K) hKc.contDiffAt)).prodMk hR
  have hp : Continuous p := (radial_free_centre_coordinates_continuous A 6).sub continuous_const
  have hpNear : ∀ᶠ s in 𝓝 t, p s ∈ ball 0 ε :=
    hp.continuousAt.eventually ((show p t = 0 from sub_self _).symm ▸ ball_mem_nhds 0 hε)
  have hRay (a e : Phase) (ha : a ∈ ball 0 ε) :
      HasDerivAt (fun u : ℝ => U + Z (a + u • e)) (fderiv ℝ Z a e) 0 := by
    have he : HasDerivAt (fun u : ℝ => a + u • e) e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add a
    have hF : HasFDerivAt Z (fderiv ℝ Z a) (a + (0 : ℝ) • e) := by
      rw [zero_smul,add_zero]
      exact ((hZ.contDiffAt (isOpen_ball.mem_nhds ha)).differentiableAt
        (show (↑(n+1) : ℕ∞ω) ≠ 0 by simp)).hasFDerivAt
    exact (hF.comp_hasDerivAt 0 he).const_add U
  have hCentre (s : ℝ) : A.solve s (A.y s) = A.a s := by
    obtain ⟨I,_,_,hI,_,_,_,_,_,_,_,_,_,hSolve,_,_⟩ := A.moves ({s} : Set ℝ) isCompact_singleton
    exact hSolve s (hI (mem_singleton s))
  refine ⟨m,b,v,G,hG,?_,?_⟩
  · filter_upwards [hpNear,hSelected] with s hs hSel
    refine ⟨?_,fun q x => ?_⟩
    · have hh := hSel.self_of_nhds
      change phaseSixAuxiliary (A.a t) (p s + (0 : ℝ) • W,Z (p s + (0 : ℝ) • W)) =
        A.solve s (A.y s + (0 : ℝ) • w) at hh
      rw [zero_smul,add_zero,zero_smul,add_zero,hCentre] at hh
      calc
        nativeAuxiliaryIncrement (b s) = phaseSixAuxiliary (A.a t) (p s,Z (p s)) := by
          rw [← hU, phaseSixAuxiliary_eq_native]
        _ = A.a s := hh
    · let L : StrongAux →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ x).comp
        ((dirichletValue 4).comp (ContinuousLinearMap.proj q))
      have hSlot (V : StrongAux) : L V = auxiliarySlot (nativeAuxiliaryIncrement V) q x := by
        rw [nativeAuxiliaryIncrement_slot]
        rfl
      have hL : HasFDerivAt L L (U + Z (p s + (0 : ℝ) • W)) := L.hasFDerivAt
      have hd := hL.comp_hasDerivAt 0 (hRay (p s) W hs)
      change HasDerivAt (fun u => L (U + Z (p s + u • W))) (L (v s)) 0 at hd
      rw [hSlot] at hd
      apply hd.congr_of_eventuallyEq
      exact hSel.mono fun u hu => by
        change phaseSixAuxiliary (A.a t) (p s + u • W,Z (p s + u • W)) = _ at hu
        rw [← hU,phaseSixAuxiliary_eq_native] at hu
        change auxiliarySlot (A.solve s (A.y s + u • w)) q x = L (U + Z (p s + u • W))
        rw [hSlot,hu]
  · have hR : Continuous (fun z : ℝ × Space3 => K (z.2,coordinates m (A.y z.1))) :=
      hKc.continuous.comp (continuous_snd.prodMk
        ((radial_free_centre_coordinates_continuous A m).comp continuous_fst))
    have hNear : ∀ᶠ z : ℝ × Space3 in 𝓝 (t,0), K (z.2,coordinates m (A.y z.1)) ∈ ball 0 ε :=
      hR.continuousAt.eventually (hK₀.symm ▸ ball_mem_nhds 0 hε)
    rw [nhds_prod_eq] at hShift
    filter_upwards [hShift.curry, hNear, continuous_fst.continuousAt.eventually hpNear]
      with z hz hzK hzp
    let a := K (z.2,coordinates m (A.y z.1))
    let e := D z.2
    have heq : (fun u : ℝ => U + Z (a + u • e)) =ᶠ[𝓝 0]
        fun u => shiftL z.2 (U + Z (p z.1 + u • W)) := by
      filter_upwards [hz] with u hu
      have hY := (A.lift z.1).2.1
      have hf := x_smul u (hw 6)
      have he : coordinates 6 (A.y z.1 + u • w) - coordinates 6 (A.y t) = p z.1 + u • W := by
        rw [coordinates_add (hY 6) hf, coordinates_smul _ (hw 6)]
        dsimp only [p,W]
        abel
      have htr : coordinates 6 (DS.translate (-z.2) (A.y z.1 + u • w)) -
          coordinates 6 (A.y t) = a + u • e := by
        have ht : DS.translate (-z.2) (A.y z.1 + u • w) =
            DS.translate (-z.2) (A.y z.1) + DS.translate (-z.2) (u • w) := by
          funext k
          exact smul_add _ _ _
        rw [ht, translate_smul, coordinates_add (X_translate (hY 6) _)
          (x_smul u (X_translate (hw 6) _)), coordinates_smul _ (X_translate (hw 6) _)]
        dsimp only [a,e]
        rw [hpK,hD]
        abel
      dsimp only at hu
      rw [he,htr] at hu
      exact hu
    refine Prod.ext ?_ ?_
    · simpa only [G,a,shiftL_apply,b,zero_smul,add_zero] using heq.self_of_nhds.symm
    · have hd : HasFDerivAt (shiftL z.2) (shiftL z.2) (U + Z (p z.1 + (0 : ℝ) • W)) :=
        (shiftL z.2).hasFDerivAt
      have hRight := hd.comp_hasDerivAt 0 (hRay (p z.1) W hzp)
      exact (hRight.congr_of_eventuallyEq heq).unique (hRay a e hzK)

end QG.Scalar.Geometry.Dirichlet
