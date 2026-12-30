import QG.Scalar.Measurements.Stations.Optics.SpeedDeficit
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! Separation on the true affine inverse, uniformly on the whole
installed layer and on the closed ball of parameters. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Canonical.Stations
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C d : ℝ} {center θ : Param}
  {H : Harmonics} {z : Label} {T : IncomingTube}

private theorem gap_on_graph (E : SeedDiamondRawInputs e z τ b)
    (hG : T.Follows θ E) (hWide : 2*b < T.ε) (h0 : T.R ((θ,b),0) = b)
    (hSpeed : ∀ t ∈ Icc 0 (2*b), ∀ r ∈ Icc 0 b, incomingSpeed e z (t,r) ≤ 1 - d)
    {t : ℝ} (ht : t ∈ Ioo (b/12) (2*b)) (hs : 0 < T.σ ((θ,b),t)) :
    d*t ≤ T.R ((θ,b),t) + t - b := by
  let R := fun u => T.R ((θ,b),u)
  have hb := E.radius_pos
  have ht₀ : 0 < t := (by positivity : 0 < b/12).trans ht.1
  have hSub : Icc 0 t ⊆ Ioo (-T.ε) T.ε := by
    intro u hu
    constructor <;> linarith [ht.2,hu.1,hu.2]
  have hD (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt R (-(incomingSpeed e z (u,R u))) u := (hG u (hSub hu)).2.2
  have hc : ContinuousOn R (Icc 0 t) :=
    fun u hu => (hD u hu).continuousAt.continuousWithinAt
  have hanti : AntitoneOn R (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..) hc
      (fun u hu => (hD u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    obtain ⟨hσ,hq,_⟩ := hG u (hSub (interior_subset hu))
    have hv := (E.ray (0,T.σ ((θ,b),u)) ⟨E.zero_u,hσ⟩).1
    rw [hq] at hv
    rw [(hD u (interior_subset hu)).deriv]
    exact neg_nonpos.mpr hv.le
  have ht' : t ∈ Icc 0 t := ⟨ht₀.le,le_rfl⟩
  have hR : 0 < R t := by
    obtain ⟨hσ,hq,_⟩ := hG t (hSub ht')
    have hp := (E.fields.orientation (0,T.σ ((θ,b),t)) ⟨E.zero_u,hσ⟩ hs).1
    rw [hq] at hp
    exact hp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope R
    (fun u => -(incomingSpeed e z (u,R u))) ht₀ hc (fun u hu => hD _ (Ioo_subset_Icc_self hu))
  have hu' := Ioo_subset_Icc_self hu
  have hRu : R u ∈ Icc 0 b :=
    ⟨hR.le.trans (hanti hu' ht' hu.2.le),
      (hanti ⟨le_rfl,ht₀.le⟩ hu' hu.1.le).trans_eq h0⟩
  have hv := hSpeed u ⟨hu.1.le,hu.2.le.trans ht.2.le⟩ _ hRu
  rw [sub_zero,show R 0 = b from h0] at he
  have hline := (eq_div_iff ht₀.ne').mp he
  change d*t ≤ R t + t - b
  linarith [mul_le_mul_of_nonneg_right hv ht₀.le]

/-- More than the installed band is separated. The affine bound ensures
that the inverse date is later than b/12, including at the top of the band. -/
theorem SeedBox.gap_at (B : SeedBox e hχ b τ center) (hθ : θ ∈ B.V)
    (hSpeed : ∀ t ∈ Icc 0 (2*b), ∀ r ∈ Icc 0 b,
      incomingSpeed e (B.z θ) (t,r) ≤ 1 - d) (hd : 0 < d)
    {u : ℝ} (hu : u ∈ Ioc 0 (7*b/8)) :
    let D := B.D θ
    let r := Function.invFunOn D.affine (Icc 0 D.rim) u
    let a := D.q (0,r)
    d*(b/12) ≤ |a.2 + a.1 - b| := by
  have hi : u ∈ Ioo 0 (B.D θ).B := ⟨hu.1,hu.2.trans_lt (B.rim_lower hθ)⟩
  obtain ⟨r,hr,rfl⟩ := (faceAffine_image (B.D θ)).symm ▸ Ioo_subset_Icc_self hi
  dsimp only
  rw [(B.D θ).affineClock.2.1.injOn.leftInvOn_invFunOn hr]
  have hrp : 0 < r := by
    refine hr.1.lt_of_ne ?_
    intro h
    exact hu.1.ne ((B.D θ).ends.1.symm.trans (congrArg _ h))
  obtain ⟨hb,hWide,m,hm,hSpans⟩ := B.spans
  have hT := B.tracks θ hθ
  obtain ⟨E,hs,hE,hG⟩ := hT.chart
  have hR : r ≤ (B.D θ).affine r := by
    rw [← hE] at hr ⊢
    exact (radial_clock_lower E hχ hs _ hr).2
  let s := fun t => B.tube.σ ((θ,b),t)
  have hCont : ContinuousOn s (Icc (b/12) (2*b)) := by
    intro t ht
    have ht' : t ∈ Ioo (-B.tube.ε) B.tube.ε := by constructor <;> linarith [ht.1,ht.2]
    exact ((hT.continuous _ ht').comp (f := fun u => ((θ,b),u))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hmem : r ∈ Ioo (s (2*b)) (s (b/12)) :=
    ⟨(hSpans θ hθ).1.trans ((neg_lt_zero.mpr hm).trans hrp),
      (hR.trans hu.2).trans_lt (hSpans θ hθ).2.2.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (by linarith : b/12 ≤ 2*b) hCont hmem
  have ht' : t ∈ Ioo (-B.tube.ε) B.tube.ε := by constructor <;> linarith [ht.1,ht.2]
  have hq : (B.D θ).q (0,r) = (t,B.tube.R ((θ,b),t)) := by
    rw [← hE,← he]
    exact (hG t ht').2.1
  rw [hq]
  exact ((mul_le_mul_of_nonneg_left ht.1.le hd.le).trans
    (gap_on_graph E hG hWide hT.initial hSpeed ht (hrp.trans_eq he.symm))).trans (le_abs_self _)

/-- Literal separation clause of BothFaces for the chosen prior. -/
theorem SeedBox.prior_gap (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ ε > (0 : ℝ), ∀ u ∈ P.layer.range, ∀ β : P.box,
      let D := P.D β.val
      let r := Function.invFunOn D.affine (Icc 0 D.rim) u
      let a := D.q (0,r)
      ε ≤ |a.2 + a.1 - b| := by
  obtain ⟨d,hd,hSpeed⟩ := B.deficit
  have hk := mul_pos hd (sub_pos.mpr B.positive.2.1)
  refine ⟨d*(center.1-B.r)*(b/12),mul_pos hk (div_pos B.spans.1 (by norm_num)),?_⟩
  intro u hu β
  have hβ : β.val ∈ closedBall center B.r := β.property
  have hl : center.1 - B.r ≤ β.val.1 := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at hβ
    linarith only [hβ.1.1]
  have hi : u ∈ Ioc 0 (7*b/8) :=
    ⟨(sub_pos.mpr I.inside.2).trans hu.1,hu.2.le.trans hI⟩
  refine B.gap_at (B.covers hβ) ?_ hk hi
  intro t ht r hr
  exact (hSpeed _ hβ t ht r hr).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hl hd.le) _)

end QG.Scalar.Measurements.Stations
