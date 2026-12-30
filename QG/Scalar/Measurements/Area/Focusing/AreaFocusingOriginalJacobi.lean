import QG.Scalar.Measurements.Area.Focusing.AreaFocusingTidalTrace
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngularGauss

/-! Jacobi evolution of the actual angular columns on the affine rays. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Laboratory

open private connectionAlong_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

private theorem angularVariation_line {F : Rays} {n v : Space3} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun z : Space3 × ℝ => F z.1 z.2) (n,t)) :
    fderiv ℝ (fun z : ℝ × ℝ => F (n + z.1 • v) z.2) (0,t) (1,0) =
      fderiv ℝ (fun m => F m t) n v := by
  let L (q : ℝ) := n + q • v
  have hL : HasDerivAt L v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add n)
  have hL0 : L 0 = n := by simp [L]
  let X (z : ℝ × ℝ) := F (L z.1) z.2
  have hFst : DifferentiableAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (0,t) := differentiableAt_fst
  have hLeft : DifferentiableAt ℝ (fun z : ℝ × ℝ => L z.1) (0,t) := by
    have hc := DifferentiableAt.comp (f := (Prod.fst : ℝ × ℝ → ℝ)) (g := L) (0,t)
      hL.differentiableAt hFst
    exact hc
  have hLine : DifferentiableAt ℝ (fun z : ℝ × ℝ => (L z.1,z.2)) (0,t) :=
    hLeft.prodMk differentiableAt_snd
  have hAt : DifferentiableAt ℝ (fun z : Space3 × ℝ => F z.1 z.2) (L 0,t) :=
    by rwa [hL0]
  have hX : DifferentiableAt ℝ X (0,t) :=
    DifferentiableAt.comp (g := fun z : Space3 × ℝ => F z.1 z.2) (0,t) hAt hLine
  have hTime : HasDerivAt (fun q : ℝ => (q,t)) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
  have hAng : DifferentiableAt ℝ (fun m => F m t) n :=
    DifferentiableAt.comp (g := fun z : Space3 × ℝ => F z.1 z.2)
      (f := fun m : Space3 => (m,t)) n hF (differentiableAt_id.prodMk (differentiableAt_const t))
  have hAtAng : HasFDerivAt (fun m => F m t) (fderiv ℝ (fun m => F m t) n) (L 0) :=
    hL0.symm ▸ hAng.hasFDerivAt
  exact (hX.hasFDerivAt.comp_hasDerivAt 0 hTime).unique (hAtAng.comp_hasDerivAt 0 hL)

set_option maxHeartbeats 650000 in
/-- The covariant derivative of the angular velocity variation equals the tidal map applied
to the original angular position variation. The derivative on the left follows the original
affine parameter. -/
theorem signedRay_angularJacobi {g : Metric4} {U W : Rays} {N : Set Space3}
    {l b : ℝ} (hN : IsOpen N)
    (hU : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => U p.1 p.2) (N ×ˢ Ioo l b))
    (hW : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => W p.1 p.2) (N ×ˢ Ioo l b))
    (hRay : ∀ n ∈ N, ∀ t ∈ Ioo l b, HasDerivAt (U n) (W n t) t ∧
      HasDerivAt (W n) (-connectionAlong g (U n t) (W n t) (W n t)) t)
    {n : Space3} (hn : n ∈ N) {t : ℝ} (ht : t ∈ Ioo l b)
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun x => connection g x a i j) (U n t))
    (v : Space3) (a : Index) :
    let j (r : ℝ) := fderiv ℝ (fun m => U m r) n v
    let k := W n
    let B (r : ℝ) := fderiv ℝ (fun m => W m r) n v + connectionAlong g (U n r) (j r) (k r)
    HasDerivAt j (fderiv ℝ (fun m => W m t) n v) t ∧
    HasDerivAt (fun r => at4 (B r) a)
      ((affineTidalMatrix g (U n t) (k t) *ᵥ at4 (j t)) a -
        at4 (connectionAlong g (U n t) (k t) (B t)) a) t := by
  intro j k B
  let L (s : ℝ) := n + s • v
  have hL : ContDiff ℝ 2 L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL0 : L 0 = n := by simp [L]
  let A := L ⁻¹' N
  have hA : IsOpen A := hN.preimage hL.continuous
  have hA0 : (0 : ℝ) ∈ A := by change L 0 ∈ N; rwa [hL0]
  let q (z : ℝ × ℝ) := (L z.1,z.2)
  have hq : ContDiff ℝ 2 q := (hL.comp contDiff_fst).prodMk contDiff_snd
  let X (z : ℝ × ℝ) := U (L z.1) z.2
  let V (z : ℝ × ℝ) := W (L z.1) z.2
  have hX : ContDiffOn ℝ 2 X (A ×ˢ Ioo l b) :=
    hU.comp hq.contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  have hV : ContDiffOn ℝ 2 V (A ×ˢ Ioo l b) :=
    hW.comp hq.contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  have hVel (s : ℝ) (hs : s ∈ A) (r : ℝ) (hr : r ∈ Ioo l b) :
    HasDerivAt (fun r => X (s,r)) (V (s,r)) r := (hRay (L s) hs r hr).1
  have hAcc (s : ℝ) (hs : s ∈ A) (r : ℝ) (hr : r ∈ Ioo l b) :
    HasDerivAt (fun r => V (s,r)) (-connectionAlong g (X (s,r)) (V (s,r)) (V (s,r))) r :=
    (hRay (L s) hs r hr).2
  have hΓ' : ∀ a i j, DifferentiableAt ℝ (fun x => connection g x a i j) (X (0,t)) := by
    simpa only [X,hL0] using hΓ
  have hJac := affineJacobi_variation hA isOpen_Ioo hX hV hVel hAcc hA0 ht hΓ' a
  have hJ (r : ℝ) (hr : r ∈ Ioo l b) : fderiv ℝ X (0,r) (1,0) = j r :=
    angularVariation_line ((hU.contDiffAt ((hN.prod isOpen_Ioo).mem_nhds ⟨hn,hr⟩)).differentiableAt (by decide))
  have hK (r : ℝ) (hr : r ∈ Ioo l b) : fderiv ℝ V (0,r) (1,0) = fderiv ℝ (fun m => W m r) n v :=
    angularVariation_line ((hW.contDiffAt ((hN.prod isOpen_Ioo).mem_nhds ⟨hn,hr⟩)).differentiableAt (by decide))
  have hJDer := QG.Scalar.Geometry.hasDerivAt_positionVariation hA isOpen_Ioo hX hVel hA0 ht
  rw [hK t ht] at hJDer
  refine ⟨hJDer.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (hJ r hr).symm
  dsimp only at hJac
  rw [hJ t ht,hK t ht] at hJac
  rw [affineTidalMatrix_mulVec]
  have hEq : (fun r => at4 (B r) a) =ᶠ[𝓝 t] fun r =>
      at4 (fderiv ℝ V (0,r) (1,0) + connectionAlong g (X (0,r)) (fderiv ℝ X (0,r) (1,0)) (V (0,r))) a := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    simp only [hJ r hr,hK r hr,B,k,X,V,hL0]
  simpa only [X,V,hL0,k,B] using hJac.congr_of_eventuallyEq hEq

end QG.Scalar.Laboratory
