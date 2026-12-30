import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! The equatorial conformal scale and its parameter variation. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private singletonPsi from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

def stationChangeScale {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (z : Label) (r : ℝ) : ℝ := singletonPsi e z (0,r)^2

theorem StationOpticalPair.changeScale {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param} {O : Set Param}
    {F : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}
    (A : StationOpticalPair B d ε cap O F) :
    let K := fun θ => stationChangeScale e (B.z θ)
    ∃ L > (0:ℝ), (∀ θ ∈ closedBall p B.r, ∀ r ∈ Icc 0 b,
      ContDiffAt ℝ 1 (K θ) r ∧ 0 < K θ r ∧ |K θ r| ≤ L ∧ |deriv (K θ) r| ≤ L) ∧
      ∀ θ ∈ closedBall p B.r, ∀ φ ∈ closedBall p B.r, ∀ r ∈ Icc 0 b,
        |(K θ r)⁻¹ - (K φ r)⁻¹| ≤ L * ‖θ-φ‖ ∧
        b * |deriv (K θ) r / (K θ r)^2 - deriv (K φ) r / (K φ r)^2| ≤ L * ‖θ-φ‖ ∧
        |K θ r - K φ r| ≤ L * ‖θ-φ‖ ∧
        |deriv (K θ) r - deriv (K φ) r| ≤ L * ‖θ-φ‖ := by
  intro K
  let U := (O ∩ B.V) ×ˢ stationOpticalInterval ε
  let S := closedBall p B.r ×ˢ Icc (0 : ℝ) b
  let g (y : Param × ℝ) := K y.1 y.2
  have hb : 0 < b := B.spans.1
  have hε : 0 < ε := A.patch.width
  have hWide : b < ε := by linarith only [hb, A.lengths.1, A.lengths.2]
  have hZero : (0 : ℝ) ∈ stationOpticalInterval ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hOpen : IsOpen U := (A.patch.opened.inter B.opened).prod isOpen_Ioo
  have hSub : S ⊆ U := fun y hy =>
    ⟨⟨A.covers hy.1, B.covers hy.1⟩, ⟨(neg_lt_zero.mpr hε).trans_le hy.2.1, hy.2.2.trans_lt hWide⟩⟩
  have hEquator (y : Param × ℝ) (hy : y ∈ U) :
      F (y.1,(0,y.2)) = (0,y.2) ∧ 0 < singletonPsi e (B.z y.1) (0,y.2) := by
    have hSlice := A.patch.slice y.1 hy.1.1
    rw [← B.label y.1 hy.1.2] at hSlice
    obtain ⟨T⟩ := hSlice
    have he := T.equator y.2 hy.2
    have hp := (T.pos _ (T.image (0,y.2) ⟨hZero,hy.2⟩)).1
    exact ⟨he, he ▸ hp⟩
  let J (y : Param × ℝ) : Param × QuotientPoint := (y.1,(0,y.2))
  have hMaps : MapsTo J U (O ×ˢ stationOpticalSquare ε) :=
    fun _ hy => ⟨hy.1.1, hZero, hy.2⟩
  have hJ : ContDiffOn ℝ ∞ J U := contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd)
  have hSmooth : ContDiffOn ℝ ∞ g U := by
    refine ((A.patch.conformal.comp hJ hMaps).pow 2).congr ?_
    intro y hy
    change singletonPsi e (B.z y.1) (0,y.2)^2 = singletonPsi e _ (F (y.1,(0,y.2)))^2
    rw [B.label y.1 hy.1.2, (hEquator y hy).1]
  have hAt (y : Param × ℝ) (hy : y ∈ S) : ContDiffAt ℝ ∞ g y :=
    hSmooth.contDiffAt (hOpen.mem_nhds (hSub hy))
  have hPos (y : Param × ℝ) (hy : y ∈ S) : 0 < g y :=
    pow_pos (hEquator y (hSub hy)).2 2
  let g' (y : Param × ℝ) := fderiv ℝ g y (0,1)
  have hDeriv (θ : Param) (hθ : θ ∈ closedBall p B.r) (r : ℝ) (hr : r ∈ Icc 0 b) :
      deriv (K θ) r = g' (θ,r) := by
    have hLine : HasDerivAt (fun t : ℝ => (θ,t)) (0,1) r :=
      (hasDerivAt_const r θ).prodMk (hasDerivAt_id r)
    exact ((((hAt (θ,r) ⟨hθ,hr⟩).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt r
      hLine).deriv
  let P (y : Param × ℝ) := (g y, g' y)
  let Y (y : Param × ℝ) := ((g y)⁻¹, b * (g' y / (g y)^2))
  have hJet (y : Param × ℝ) (hy : y ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ g) y :=
    (hAt y hy).fderiv_right (by simp)
  have hP (y : Param × ℝ) (hy : y ∈ S) : ContDiffAt ℝ 1 P y :=
    ((hAt y hy).of_le (by simp)).prodMk ((hJet y hy).clm_apply contDiffAt_const)
  have hY (y : Param × ℝ) (hy : y ∈ S) : ContDiffAt ℝ 1 Y y := by
    have hg : ContDiffAt ℝ 1 g y := (hAt y hy).of_le (by simp)
    have hd : ContDiffAt ℝ 1 g' y := (hJet y hy).clm_apply contDiffAt_const
    have hn := (hPos y hy).ne'
    exact (hg.inv hn).prodMk
      (contDiffAt_const.mul (hd.div (hg.pow 2) (pow_ne_zero _ hn)))
  have hCompact := isCompact_closedBall p B.r
  have hContinuous : ContinuousOn P S :=
    fun y hy => (hP y hy).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hCompact.prod isCompact_Icc).exists_bound_of_continuousOn hContinuous
  obtain ⟨M,hM,hMP⟩ := stationVary_lipschitz hCompact (convex_closedBall p B.r) isCompact_Icc hP
  obtain ⟨N,hN,hNY⟩ := stationVary_lipschitz hCompact (convex_closedBall p B.r) isCompact_Icc hY
  let L := max C (max M N)
  have hML : M ≤ L := (le_max_left M N).trans (le_max_right C _)
  have hNL : N ≤ L := (le_max_right M N).trans (le_max_right C _)
  refine ⟨L, hM.trans_le hML, ?_, ?_⟩
  · intro θ hθ r hr
    have hDiff : ContDiffAt ℝ 1 (K θ) r :=
      ((hAt (θ,r) ⟨hθ,hr⟩).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp r
        (contDiffAt_const.prodMk contDiffAt_id)
    have hBound : max |K θ r| |deriv (K θ) r| ≤ C := by
      simpa only [P, g, hDeriv θ hθ r hr, Prod.norm_def, Real.norm_eq_abs] using
        hC (θ,r) ⟨hθ,hr⟩
    have hBoundL := hBound.trans (le_max_left C (max M N))
    exact ⟨hDiff, hPos (θ,r) ⟨hθ,hr⟩, (le_max_left _ _).trans hBoundL,
      (le_max_right _ _).trans hBoundL⟩
  · intro θ hθ φ hφ r hr
    have hDirect : max |K θ r - K φ r| |deriv (K θ) r - deriv (K φ) r| ≤ L * ‖θ-φ‖ := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hML (norm_nonneg _))
      simpa only [P, g, hDeriv θ hθ r hr, hDeriv φ hφ r hr,
        Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using hMP θ hθ φ hφ r hr
    have hInverse : max |(K θ r)⁻¹ - (K φ r)⁻¹|
        (b * |deriv (K θ) r / (K θ r)^2 - deriv (K φ) r / (K φ r)^2|) ≤ L * ‖θ-φ‖ := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hNL (norm_nonneg _))
      simpa only [Y, g, hDeriv θ hθ r hr, hDeriv φ hφ r hr,
        Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
        ← mul_sub, abs_mul, abs_of_nonneg hb.le] using hNY θ hθ φ hφ r hr
    exact ⟨(le_max_left _ _).trans hInverse, (le_max_right _ _).trans hInverse,
      (le_max_left _ _).trans hDirect, (le_max_right _ _).trans hDirect⟩


end QG.Scalar.Measurements.Stations
