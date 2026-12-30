import QG.Scalar.Fields.Peierls.WaitBoundarySlice
import QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

/-! Linearity of the full ADM boundary direction in the spacetime perturbation. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private boundaryMetricPlane_X boundaryMetricPlane_Y boundaryScalarPlane_X boundaryScalarPlane_Y
  from QG.Scalar.Fields.Peierls.WaitBoundaryCurrent
open private direction_ext from QG.Scalar.Fields.Peierls.WaitGaugeCanonicalDirection

set_option maxHeartbeats 1700000

private abbrev Plane := ℝ × ℝ
private abbrev Parameter := Plane × Four

private theorem deriv_diagonal {F : Plane → ℝ} (hF : DifferentiableAt ℝ F (0,0)) :
    deriv (fun s : ℝ => F (s,s)) 0 =
      deriv (fun s : ℝ => F (s,0)) 0 + deriv (fun s : ℝ => F (0,s)) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => (s,0)) ((1,0) : Plane) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)
  have h₂ : HasDerivAt (fun s : ℝ => (0,s)) ((0,1) : Plane) 0 :=
    (hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0)
  have h₃ : HasDerivAt (fun s : ℝ => (s,s)) ((1,1) : Plane) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_id' 0)
  have h₁' := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ rfl).deriv
  have h₂' := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ rfl).deriv
  have h₃' := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₃ rfl).deriv
  simp only [Function.comp_def] at h₁' h₂' h₃'
  rw [h₁',h₂',h₃',
    show ((1,1) : Plane) = (1,0) + (0,1) by norm_num, map_add]

/-- At positive ADM background data the full Legendre direction of a sum
is the sum in each of the four spatial canonical slots. -/
theorem boundaryLegendreDirection_add {c : Constants}
    {g : Metric4} {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun p => u.1 p i j) S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun p => v.1 p i j) S) (hχ : ContDiffOn ℝ ∞ v.2 S)
    (hSymm : ∀ p ∈ S, (g p).IsSymm ∧ (u.1 p).IsSymm ∧ (v.1 p).IsSymm)
    {p : Four} (hp : p ∈ S) (hH : (spatialBlock (g p)).PosDef) (hN : 0 < blockLapseSq (g p)) :
    let U := boundaryLegendreDirection c g φ u p
    let V := boundaryLegendreDirection c g φ v p
    boundaryLegendreDirection c g φ (u + v) p =
      ⟨U.metric + V.metric, U.momentum + V.momentum, U.phi + V.phi, U.pi + V.pi⟩ := by
  intro U V
  let G := boundaryMetricPlane g u.1 v.1
  let F := boundaryScalarPlane φ u.2 v.2
  let A : Set Parameter := Prod.snd ⁻¹' S
  have hA : IsOpen A := hS.preimage continuous_snd
  have hA₀ : ((0,0),p) ∈ A := hp
  have expand {f a b : Four → ℝ} (hf : ContDiffOn ℝ ∞ f S)
      (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) :
      ContDiffOn ℝ ∞ (fun z : Parameter => f z.2 + z.1.1 * a z.2 + z.1.2 * b z.2) A :=
    (((hf.comp contDiff_snd.contDiffOn (fun _ h => h)).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul (ha.comp contDiff_snd.contDiffOn (fun _ h => h)))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul (hb.comp contDiff_snd.contDiffOn (fun _ h => h))))
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z.1 z.2 i j) A := expand (hg i j) (hu i j) (hv i j)
  have hF : ContDiffOn ℝ ∞ (fun z => F z.1 z.2) A := expand hφ hψ hχ
  have hSg (z : Parameter) (hz : z ∈ A) : (G z.1 z.2).IsSymm := by
    obtain ⟨hg,hu,hv⟩ := hSymm z.2 hz
    change (g z.2 + z.1.1 • u.1 z.2 + z.1.2 • v.1 z.2)ᵀ = _
    simp only [Matrix.transpose_add, Matrix.transpose_smul, hg.eq, hu.eq, hv.eq]
    rfl
  have hG₀ : G (0,0) p = g p := by simp [G,boundaryMetricPlane,affineMetric]
  obtain ⟨O,hO,hpO,hOA,hAdm,hh,hn,hV⟩ :=
    exists_parameterADM_patch (z := ((0,0),p)) (G := fun z => G z.1 z.2) hA hA₀ hG hSg
      (hG₀.symm ▸ hH) (hG₀.symm ▸ hN)
  let m (z : Parameter) := spatialBlock (G z.1 z.2)
  let N (z : Parameter) := blockLapse (G z.1 z.2)
  let X (j : Axis) (z : Parameter) := shiftOf (G z.1 z.2) j
  have hM := boundaryJets_contDiffOn (h := fun a q => m (a,q)) (N := fun a q => N (a,q))
    (V := fun a j q => X j (a,q)) c hO hh hn hV
    (fun z hz => ⟨(hAdm z hz).1.det_pos,(hAdm z hz).2.1⟩)
  have hReg (z : Parameter) (hz : z ∈ O) :
      G z.1 z.2 = assemble (m z) (N z) (fun j => X j z) ∧ (m z).PosDef ∧ 0 < N z := by
    have H := hAdm z hz
    exact ⟨H.2.2.symm,H.1,H.2.1⟩
  have hP := boundaryScalarPi_contDiffOn (h := fun a q => m (a,q)) (N := fun a q => N (a,q))
    (V := fun a j q => X j (a,q)) (g := G) (φ := F) hO hReg hh hn hV (hF.mono hOA)
  have hdiag (s : ℝ) : G (s,s) = affineMetric g (u + v).1 s := by
    funext q
    change g q + s • u.1 q + s • v.1 q = g q + s • (u.1 q + v.1 q)
    rw [smul_add,add_assoc]
  have hdiagφ (s : ℝ) : F (s,s) = affineScalar φ (u + v).2 s := by
    funext q
    change φ q + s * u.2 q + s * v.2 q = φ q + s * (u.2 q + v.2 q)
    ring
  have hPlane : ContDiffAt ℝ ∞ (fun a : Plane => (a,p)) (0,0) := contDiffAt_id.prodMk contDiffAt_const
  have hGX (s : ℝ) : G (s,0) = affineMetric g u.1 s := boundaryMetricPlane_X g u.1 v.1 s
  have hGY (s : ℝ) : G (0,s) = affineMetric g v.1 s := boundaryMetricPlane_Y g u.1 v.1 s
  have hFX (s : ℝ) : F (s,0) = affineScalar φ u.2 s := boundaryScalarPlane_X φ u.2 v.2 s
  have hFY (s : ℝ) : F (0,s) = affineScalar φ v.2 s := boundaryScalarPlane_Y φ u.2 v.2 s
  apply direction_ext
  · rfl
  · apply Matrix.ext
    intro i j
    have hM' : ContDiffOn ℝ ∞ (fun z : Parameter => boundaryGeometricMomentum c (G z.1) z.2 i j) O :=
      hM.2.2 i j
    have h : ContDiffAt ℝ ∞ (fun a => boundaryGeometricMomentum c (G a) p i j) (0,0) := by
      simpa only [Function.comp_def] using (hM'.contDiffAt (hO.mem_nhds hpO)).comp (0,0) hPlane
    have H := deriv_diagonal (h.differentiableAt (by simp))
    simpa only [boundaryLegendreDirection,Matrix.of_apply,Matrix.add_apply,U,V,hdiag,hGX,hGY] using H
  · rfl
  · have h : ContDiffAt ℝ ∞ (fun a => scalarPi (G a,F a) p) (0,0) := by
      simpa only [Function.comp_def] using (hP.contDiffAt (hO.mem_nhds hpO)).comp (0,0) hPlane
    have H := deriv_diagonal (h.differentiableAt (by simp))
    simpa only [boundaryLegendreDirection,U,V,hdiag,hdiagφ,hGX,hGY,hFX,hFY] using H

end QG.Scalar.Fields
