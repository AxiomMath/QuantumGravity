import QG.Scalar.BlackHoles.Barriers.RadialWaves.InteriorWave
import QG.ScalarModel.BlackHoles.Retarded

/-! Transfer the smooth Volterra wave from outgoing-label coordinates
to the canonical incoming chart. -/

noncomputable section

open Set QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Barriers

/-- The interior mode in the incoming chart, using the outgoing
characteristic label (U). -/
def interiorWaveChart (a D : ℝ) (U V : Radial) (f j : ℝ → ℂ) : Plane → ℂ :=
  interiorWave a (fun s => U (s,D)) V f j ∘ fun p => (p.1,U p)

private theorem interiorWaveChart_cut_smooth {U : Radial} (hU : ContDiff ℝ ∞ U) (D : ℝ) :
    ContDiff ℝ ∞ (fun s => U (s,D)) :=
  hU.comp (contDiff_id.prodMk contDiff_const)

private theorem interiorWaveChart_transport {W : Plane → ℂ} {c U : Radial} {p : Plane}
    (hW : DifferentiableAt ℝ W (p.1,U p)) (hU : DifferentiableAt ℝ U p)
    (ht : dv U p + c p * dr U p = 0) :
    Xderiv c (W ∘ fun q => (q.1,U q)) p = fderiv ℝ W (p.1,U p) (1,0) := by
  have hγ := hasFDerivAt_fst.prodMk hU.hasFDerivAt
  have h := hW.hasFDerivAt.comp p hγ
  have hv : fderiv ℝ U p (1,c p) = 0 := by
    rw [show ((1,c p) : Plane) = (1,0) + c p • ((0,1) : Plane) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
    exact ht
  unfold Xderiv
  rw [h.fderiv]
  simp [hv]

/-- Supply the transformed coefficient (V) with
(partial_x U,V(s,U(s,x))=L(s,x)). The mixed derivative in
`Trial.waveEquation` then has the exact coefficient `L`. The
closed strip includes both its initial line and its moving cut. -/
theorem interiorWaveChart_solves {a b lo D : ℝ} {U c V L : Radial} {f j : ℝ → ℂ}
    (hlo : lo < D) (hU : ContDiff ℝ ∞ U) (hc : ContDiff ℝ ∞ c)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hj : ContDiff ℝ ∞ j)
    (htrans : ∀ p ∈ Icc a b ×ˢ Icc lo D, dv U p + c p * dr U p = 0)
    (hcoef : ∀ p ∈ Icc a b ×ˢ Icc lo D, dr U p * V (p.1,U p) = L p) :
    let ψ := interiorWaveChart a D U V f j
    ContDiff ℝ ∞ ψ ∧
      ∀ p ∈ Icc a b ×ˢ Icc lo D,
        fderiv ℝ (Xderiv c ψ) p (0,1) = L p • ψ p ∧
        (p.2 = D → Xderiv c ψ p = j p.1) ∧
        (p.1 = a → ψ p = f (U p)) := by
  let g := fun s => U (s,D)
  let W := interiorWave a g V f j
  let ψ := interiorWaveChart a D U V f j
  have hg : ContDiff ℝ ∞ g := interiorWaveChart_cut_smooth hU D
  have hW : ContDiff ℝ ∞ W := interiorWave_smooth hg hV hf hj
  have hψ : ContDiff ℝ ∞ ψ := hW.comp (contDiff_fst.prodMk hU)
  have hX (p : Plane) (hp : p ∈ Icc a b ×ˢ Icc lo D) :
      Xderiv c ψ p = fderiv ℝ W (p.1,U p) (1,0) :=
    interiorWaveChart_transport (hW.differentiable (by simp) _)
      (hU.differentiable (by simp) _) (htrans p hp)
  refine ⟨hψ, fun p hp => ⟨?_,?_,?_⟩⟩
  · have hv : HasDerivAt (fun r : ℝ => (p.1,r)) ((0,1) : Plane) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have hUs := (hU.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hv
    have hM := (interiorWave_mixed (a := a) hg hV hf hj p.1 (U p)).2
    have hMs := hM.scomp p.2 hUs
    have hdir : ContDiff ℝ 1 (fun q => ((1,c q) : Plane)) :=
      contDiff_const.prodMk (hc.of_le (by simp))
    have hfd := hψ.fderiv_right (m := 1) (by simp)
    have hXd : DifferentiableAt ℝ (Xderiv c ψ) p :=
      (hfd.clm_apply hdir).differentiable (by simp) p
    have hXs := hXd.hasFDerivAt.comp_hasDerivAt p.2 hv
    have he : EqOn (fun r => Xderiv c ψ (p.1,r))
        (fun r => fderiv ℝ W (p.1,U (p.1,r)) (1,0)) (Icc lo D) := by
      intro r hr
      exact hX (p.1,r) ⟨hp.1,hr⟩
    have hEq := hMs.hasDerivWithinAt.congr he (he hp.2)
    have huniq := uniqueDiffOn_Icc hlo p.2 hp.2
    have hder := (hXs.hasDerivWithinAt.derivWithin huniq).symm.trans (hEq.derivWithin huniq)
    change fderiv ℝ (Xderiv c ψ) p (0,1) =
      dr U p • (V (p.1,U p) • W (p.1,U p)) at hder
    rw [smul_smul, hcoef p hp] at hder
    exact hder
  · intro hD
    have he : U p = g p.1 := by dsimp [g]; rw [← hD]
    rw [hX p hp, he]
    exact (interiorWave_mixed (a := a) hg hV hf hj p.1 (U p)).1
  · intro ha
    change W (p.1,U p) = _
    rw [ha]
    exact interiorWave_initial hg.continuous hV.continuous hf.continuous hj.continuous (U p)

end QG.Scalar.Barriers
