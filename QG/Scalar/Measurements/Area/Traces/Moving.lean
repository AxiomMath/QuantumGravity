import QG.Scalar.Measurements.Area.Traces.Linear
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedFields
import QG.Scalar.Measurements.Area.Modular.AreaFlux

/-! At the vacuum the spatial contribution of a moving evaluation point
vanishes. The actual scalar signal is the free marked trace. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory
open private area_scalarPath_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor

theorem moving_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → X → Y} {p : ℝ → X} {v : X} {d w : Y}
    (h : DifferentiableAt ℝ (Function.uncurry f) (0,p 0))
    (h0 : ∀ q, f 0 q = w) (hd : HasDerivAt (fun a => f a (p 0)) d 0)
    (hp : HasDerivAt p v 0) :
    HasDerivAt (fun a => f a (p a)) d 0 := by
  let L := fderiv ℝ (Function.uncurry f) (0,p 0)
  have hL : HasFDerivAt (Function.uncurry f) L (0,p 0) := h.hasFDerivAt
  have h1 : L (1,0) = d := by
    have he := hL.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (p 0)))
    exact he.unique hd
  have h2 : L (0,v) = 0 := by
    have z : HasDerivAt (fun a => f 0 (p a)) 0 0 := by
      simp_rw [h0]
      exact hasDerivAt_const _ _
    have he := hL.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0 : ℝ)).prodMk hp)
    exact he.unique z
  have h3 := hL.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk hp)
  rw [show ((1 : ℝ),v) = ((1,0) : ℝ × X) + (0,v) by simp,map_add,h1,h2,add_zero] at h3
  exact h3

variable {c : Constants} {x : Realized c} (e : Canonical.Background x) {y f : Amp}

theorem scalar_smooth (hy : SmoothEnergy y) (q : Four) :
    ContDiffAt ℝ 3 (Function.uncurry (scalar e y)) (0,q) := by
  let M := |q.1| + 1
  obtain ⟨A,hA,h0,hPhase,_⟩ := canonical_ray_fields_contDiffOn e hy
    (show 0 < M by unfold M; positivity)
  have hC := focusing_signedPosition_contDiffOn
    (Z := fun p : ℝ × ℝ => e.flow (p.1 • y) p.2) (V := A ×ˢ Ioo (-M) M)
    (fun p hp => hPhase.1 p hp 7) ((hPhase.2 7).of_le (by simp)) sc
  let φ (p : ℝ × Four) := ((p.1,p.2.1),p.2.2)
  have hφ : ContDiff ℝ 3 φ := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hp : φ (0,q) ∈ (A ×ˢ Ioo (-M) M) ×ˢ (univ : Set Space3) :=
    ⟨⟨h0,abs_lt.mp (lt_add_of_pos_right _ zero_lt_one)⟩,mem_univ _⟩
  exact (hC.contDiffAt (((hA.prod isOpen_Ioo).prod isOpen_univ).mem_nhds hp)).comp _
    hφ.contDiffAt

theorem matched_ray_smooth {g : ℝ → Metric4} {tip : Four} {U : ℝ → Rays}
    (hu : Canonical.AreaSource.MatchedSky g tip U) (n : Angle) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ContDiffAt ℝ m (fun a => U a n.val t) 0 := by
  obtain ⟨_,_,_,hs⟩ := hu
  obtain ⟨ε,hε,hC,_⟩ := hs t ht
  have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; exact zero_lt_one
  have h : ContDiffOn ℝ m (fun a => U a n.val t) (Ioo (-ε) ε) :=
    (hC m).2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (f := fun a => (a,n.val,t)) (fun _ ha => ⟨ha,hn,right_mem_Icc.mpr ht.le⟩)
  exact h.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)

theorem scalar_trace {I : Band} {U : ℝ → Rays} (hf : SmoothEnergy (toEnergy c f))
    (hu : Geometric e (toEnergy c f) (2*I.center,0) U)
    (H : Harmonics) {j : ModeIndex} (hj : j.type = .scalar) {t : ℝ} (ht : 0 < t) :
    variationTrace c H (metric e (toEnergy c f)) (scalar e (toEnergy c f)) U t j =
      flatScalarModeTrace c H I f j t := by
  simp only [variationTrace,hj,ite_true,flatScalarModeTrace]
  congr 1
  unfold readScalar
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  let p (a : ℝ) := U a n.val t
  have hv : ∀ q, scalar e (toEnergy c f) 0 q = 0 := by
    simp only [scalar,zero_smul,area_scalarPath_zero,Pi.zero_apply,implies_true]
  have hp : DifferentiableAt ℝ p 0 :=
    (matched_ray_smooth hu.2.1 n ht 1).differentiableAt (by simp)
  have hd := moving_deriv ((scalar_smooth e hf (p 0)).differentiableAt (by decide)) hv
    (scalar_deriv e hf (p 0)) hp.hasDerivAt
  have he : p 0 = (2*I.center-t,t • n.val) := by
    unfold p
    rw [hu.1]
    change (2*I.center+t*(-1),0+t • n.val) = _
    simp [sub_eq_add_neg]
  rw [he] at hd
  exact congrArg (· * H.atMode j n.val) hd.deriv

end QG.Scalar.Measurements.Area.Sky
