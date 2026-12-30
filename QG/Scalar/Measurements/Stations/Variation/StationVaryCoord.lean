import QG.Scalar.Measurements.Stations.Cells.StationCellConformal
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Uniform variation of the conformal coordinate and its affine derivative. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationCellCore.Analytic.conformal_vary {C : StationCellCore} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : ℝ × ℝ} {I : Band} (h : C.Analytic U)
    (hT : MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I) (hG : 0 < G) (hr : r < u.1) :
    ∃ L ≥ (1:ℝ), ∀ θ ∈ Metric.closedBall u r, ∀ φ ∈ Metric.closedBall u r,
      let X := C.conformal G b θ
      let Y := C.conformal G b φ
      (Icc I.A I.B).Nonempty ∧ StrictMonoOn X (Icc I.A I.B) ∧
      X '' Ioo I.A I.B = Ioo (X I.A) (X I.B) ∧
      ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s ∧ L⁻¹ ≤ deriv X s ∧
        |X s - Y s| ≤ L * ‖θ-φ‖ ∧ |deriv X s - deriv Y s| ≤ L * ‖θ-φ‖ := by
  let K := Metric.closedBall u r
  let S := Icc I.A I.B
  let site (q : (ℝ × ℝ) × ℝ) : StationCellAxis :=
    ((q.1.2,b,Real.sqrt (q.1.1/(Real.pi*G))),q.2/b)
  let D (q : (ℝ × ℝ) × ℝ) := C.jacobian (site q) / b
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_Icc
  have hRegular (q : (ℝ × ℝ) × ℝ) (hq : q ∈ K ×ˢ S) : C.Regular (site q) :=
    h.conformal_regular hT hI hq.1 q.2 hq.2
  have hSite (q : (ℝ × ℝ) × ℝ) (hq : q ∈ K ×ˢ S) : ContDiffAt ℝ 1 site q := by
    have hDist : ‖q.1-u‖ ≤ r := by
      simpa only [K, Metric.mem_closedBall, dist_eq_norm] using hq.1
    have hFirst : |q.1.1-u.1| ≤ r :=
      (show ‖(q.1-u).1‖ ≤ ‖q.1-u‖ from norm_fst_le _).trans hDist
    have hStrength : 0 < q.1.1 := by linarith only [neg_le_abs (q.1.1-u.1),hFirst,hr]
    have hRoot : ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × ℝ => Real.sqrt (p.1.1/(Real.pi*G))) q :=
      (contDiffAt_fst.fst.div_const _).sqrt (div_pos hStrength (mul_pos Real.pi_pos hG)).ne'
    exact (contDiffAt_fst.snd.prodMk (contDiffAt_const.prodMk hRoot)).prodMk
      (contDiffAt_snd.div_const _)
  have hSmooth (q : (ℝ × ℝ) × ℝ) (hq : q ∈ K ×ˢ S) :
      ContDiffAt ℝ 1 (fun t => (C.X (site t),D t)) q :=
    ((hRegular q hq).radius.contDiffAt.comp q (hSite q hq)).prodMk
      (((hRegular q hq).jacobian.contDiffAt.comp q (hSite q hq)).div_const b)
  have hDPos (q : (ℝ × ℝ) × ℝ) (hq : q ∈ K ×ˢ S) : 0 < D q :=
    div_pos (hRegular q hq).positive hI.positive
  have hDContinuous : ContinuousOn D (K ×ˢ S) :=
    fun q hq => (hSmooth q hq).continuousAt.snd.continuousWithinAt
  obtain ⟨d,hd,hLower⟩ := (hK.prod hS).exists_forall_le' hDContinuous hDPos
  obtain ⟨M,_,hLip⟩ := stationVary_lipschitz hK (convex_closedBall u r) hS hSmooth
  have hDerivative (q : (ℝ × ℝ) × ℝ) (hq : q ∈ K ×ˢ S) :
      HasDerivAt (C.conformal G b q.1) (D q) q.2 := by
    have hLine : DifferentiableAt ℝ (fun t : ℝ => C.X ((site q).1,t)) (site q).2 :=
      ((hRegular q hq).radius.fun_comp (f := fun t : ℝ => ((site q).1,t))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hInput : HasDerivAt (fun s : ℝ => s/b) (1/b) q.2 := by
      simpa using (hasDerivAt_id' q.2).div_const b
    change HasDerivAt (fun s : ℝ => C.X ((site q).1,s/b))
      (deriv (fun t : ℝ => C.X ((site q).1,t)) (site q).2 / b) q.2
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
      hLine.hasDerivAt.comp q.2 hInput
  have hBand : I.A ≤ I.B := by
    change I.center - I.width ≤ I.center + I.width
    linarith only [I.inside.1]
  let L := max 1 (max M d⁻¹)
  have hL : 1 ≤ L := le_max_left _ _
  have hLM : M ≤ L := (le_max_left M d⁻¹).trans (le_max_right _ _)
  have hInv : L⁻¹ ≤ d := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (zero_lt_one.trans_le hL) (inv_pos.mpr hd)).mpr
        ((le_max_right M d⁻¹).trans (le_max_right 1 (max M d⁻¹)))
  refine ⟨L,hL,?_⟩
  intro θ hθ φ hφ X Y
  have hContX : ContinuousOn X S :=
    fun s hs => (hDerivative (θ,s) ⟨hθ,hs⟩).continuousAt.continuousWithinAt
  have hMono : StrictMonoOn X S := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hContX
    intro s hs
    have hs' := interior_subset hs
    rw [(hDerivative (θ,s) ⟨hθ,hs'⟩).deriv]
    exact hDPos (θ,s) ⟨hθ,hs'⟩
  refine ⟨nonempty_Icc.mpr hBand, hMono, hContX.image_Ioo_of_strictMonoOn hBand hMono, ?_⟩
  intro s hs
  have hDX := hDerivative (θ,s) ⟨hθ,hs⟩
  have hDY := hDerivative (φ,s) ⟨hφ,hs⟩
  have hDif : max |X s - Y s| |D (θ,s) - D (φ,s)| ≤ M * ‖θ-φ‖ := by
    change max |C.X (site (θ,s)) - C.X (site (φ,s))| |D (θ,s) - D (φ,s)| ≤ M * ‖θ-φ‖
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using hLip θ hθ φ hφ s hs
  have hBound := hDif.trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
  refine ⟨hDX.differentiableAt, ?_, (le_max_left _ _).trans hBound, ?_⟩
  · rw [hDX.deriv]
    exact hInv.trans (hLower (θ,s) ⟨hθ,hs⟩)
  · rw [hDX.deriv,hDY.deriv]
    exact (le_max_right _ _).trans hBound

end QG.Scalar.Measurements.Stations
