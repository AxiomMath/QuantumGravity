import QG.Canonical.BlackHoles.Incoming
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! The exact free exterior mode from its value on the moving cut. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Incoming (Trace cut exterior markInterval speed)
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- Affine primitive of the incoming current at nonzero frequency. -/
def incomingPrimitive (k v : ℝ) : ℂ :=
  ((Real.sqrt (k/(4*Real.pi)) : ℂ) / (Complex.I * (-k : ℝ))) * cis (-k*v)

private theorem incomingCis_smooth (k : ℝ) : ContDiff ℝ ∞ (fun v : ℝ => cis (-k*v)) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id))).cexp

private theorem incomingPrimitive_smooth (k : ℝ) : ContDiff ℝ ∞ (incomingPrimitive k) :=
  contDiff_const.mul (incomingCis_smooth k)

private theorem incomingPrimitive_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (incomingPrimitive k) (jin k v) v := by
  refine ((hasDerivAt_cis (-k) v).const_mul _).congr_deriv ?_
  have hk' : (↑(-k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hk.ne')
  have h : Complex.I * (↑(-k) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hk'
  simp only [jin]
  field_simp

theorem incomingPrimitive_integral {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    IntervalIntegrable (jin k) volume a b ∧
      (∫ v in a..b, jin k v) = incomingPrimitive k b - incomingPrimitive k a := by
  have h : Continuous (jin k) := by
    have hc : Continuous (fun _ : ℝ => ((Real.sqrt (k/(4*Real.pi)) : ℝ) : ℂ)) := continuous_const
    unfold jin
    exact hc.mul (incomingCis_smooth k).continuous
  exact ⟨h.intervalIntegrable a b, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => incomingPrimitive_deriv hk v) (h.intervalIntegrable a b)⟩

variable {d : Taper} {S : Static d} {l : Tag} {m η t mark : ℝ → ℝ} {start : ℝ}
    (T : Trace S l m η t mark start)

/-- For each mode, supply the cut value as a smooth function of canonical
time. The cut in physical coordinates specifies the lower endpoint of the
primitive and extends its definition through the boundary. -/
def exteriorWave (C : Multiplet → ℝ → ℝ → ℂ) : BH.Modes :=
  fun i k p => C i k (η p.1) + (incomingPrimitive k (T.V p) -
    incomingPrimitive k (T.V (cut d m p.1)))

@[simp] theorem exteriorWave_cut (C : Multiplet → ℝ → ℝ → ℂ)
    (i : Multiplet) (k z : ℝ) :
    exteriorWave T C i k (cut d m z) = C i k (η z) := by
  simp [exteriorWave, cut]

theorem exteriorWave_continuation {u : Plane → Plane} (C : Multiplet → ℝ → ℝ → ℂ)
    (hinv : ∀ z, t (η z) = z)
    (hcut : ∀ z, η z ∈ markInterval l η start → u (η z,d.D) = cut d m z) :
    QG.Canonical.Incoming.Continuation T u (exteriorWave T C) := by
  constructor
  intro p hp hstart i _ k hk
  have hs : η p.1 ∈ markInterval l η start := ⟨hstart,hp.1⟩
  have hmark := T.markValue (η p.1) hs
  rw [hinv] at hmark
  obtain ⟨hint, he⟩ := incomingPrimitive_integral hk (mark (η p.1)) (T.V p)
  refine ⟨hint, ?_⟩
  rw [hcut p.1 hs, exteriorWave_cut, he, hmark]
  rfl

/-- The canonical trial's radial identity and inverse clock identify
its cut with the moving cut in physical coordinates. -/
theorem exteriorWave_trial_continuation (h : Trial S l)
    (U : Trace S l h.m h.η h.t h.mark h.start) (C : Multiplet → ℝ → ℝ → ℂ) :
    QG.Canonical.Incoming.Continuation U h.u (exteriorWave U C) := by
  obtain ⟨_,_,_,_,hclock⟩ := h.pre
  have hinv (z : ℝ) : h.t (h.η z) = z := (hclock z).2.2.2.1
  apply exteriorWave_continuation U C hinv
  intro z hz
  have hr : d.D ∈ Ioc d.collar d.D := ⟨by linarith only [d.limits.2.2,d.limits.1], le_rfl⟩
  have hray := h.ray (h.η z,d.D) hr hz
  have ht : (h.u (h.η z,d.D)).1 = z := (hray.2.1 rfl).trans (hinv z)
  have hp := hray.1
  change (h.u (h.η z,d.D)).2 / h.m (h.u (h.η z,d.D)).1 = d.D at hp
  rw [ht, div_eq_iff (hclock z).1.ne'] at hp
  exact Prod.ext ht hp

private theorem trace_contDiffAt {p : Plane} (hp : p ∈ exterior d l m η) :
    ContDiffAt ℝ ∞ T.V p := by
  obtain ⟨O,hO,hpO,hV⟩ := T.smooth p hp
  exact hV.contDiffAt (hO.mem_nhds hpO)

private theorem cut_mem_exterior {p : Plane} (hp : p ∈ exterior d l m η) :
    cut d m p.1 ∈ exterior d l m η := ⟨hp.1, le_rfl⟩

private theorem exteriorWave_cutTerm_smooth {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) :
    ContDiffAt ℝ ∞ (fun z => C i k (η z) - incomingPrimitive k (T.V (cut d m z))) p.1 := by
  have hcut : ContDiffAt ℝ ∞ (cut d m) p.1 :=
    contDiffAt_id.prodMk (contDiffAt_const.mul hm)
  exact (hC.comp p.1 hη).sub ((incomingPrimitive_smooth k).contDiffAt.comp p.1
    ((trace_contDiffAt T (cut_mem_exterior hp)).comp p.1 hcut))

/-- The pointwise smoothness of a mode includes points of the moving cut
and the last canonical time. -/
theorem exteriorWave_smoothAt {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) :
    ContDiffAt ℝ ∞ (exteriorWave T C i k) p := by
  have htime := (exteriorWave_cutTerm_smooth T hp hm hη hC).comp p
    contDiff_fst.contDiffAt
  have hrad := (incomingPrimitive_smooth k).contDiffAt.comp p (trace_contDiffAt T hp)
  convert htime.add hrad using 1
  ext q
  simp only [exteriorWave, Function.comp_apply]
  ring

/-- Smooth cut data give an ambient smooth neighborhood at every point
of the closed exterior, including the moving cut. -/
theorem exteriorWave_smooth_near {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiff ℝ ∞ m) (hη : ContDiff ℝ ∞ η) (hC : ContDiff ℝ ∞ (C i k)) :
    ∃ O : Set Plane, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ (exteriorWave T C i k) O := by
  obtain ⟨U,hU,hpU,hVU⟩ := T.smooth p hp
  obtain ⟨W,hW,hpW,hVW⟩ := T.smooth (cut d m p.1) (cut_mem_exterior hp)
  let γ : Plane → Plane := cut d m ∘ Prod.fst
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_id.prodMk (contDiff_const.mul hm)).comp contDiff_fst
  refine ⟨U ∩ γ ⁻¹' W, hU.inter (hW.preimage hγ.continuous), ⟨hpU,hpW⟩, ?_⟩
  have hu := (incomingPrimitive_smooth k).comp_contDiffOn
    (hVU.mono (show U ∩ γ ⁻¹' W ⊆ U from inter_subset_left))
  have hw := (incomingPrimitive_smooth k).comp_contDiffOn
    (hVW.comp hγ.contDiffOn (show MapsTo γ (U ∩ γ ⁻¹' W) W from fun _ hq => hq.2))
  exact ((hC.comp (hη.comp contDiff_fst)).contDiffOn.add (hu.sub hw) :
    ContDiffOn ℝ ∞ (exteriorWave T C i k) (U ∩ γ ⁻¹' W))

/-- The additive time term in the exterior mode after subtracting the incoming primitive. -/
def exteriorCutTerm (C : Multiplet → ℝ → ℝ → ℂ) (i : Multiplet) (k z : ℝ) : ℂ :=
  C i k (η z) - incomingPrimitive k (T.V (cut d m z))

private theorem exteriorWave_hasFDerivAt {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} (hk : 0 < k) {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) :
    HasFDerivAt (exteriorWave T C i k)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (exteriorCutTerm T C i k) p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (jin k (T.V p))).comp (fderiv ℝ T.V p)) p := by
  have hA : DifferentiableAt ℝ (exteriorCutTerm T C i k) p.1 :=
    (exteriorWave_cutTerm_smooth T hp hm hη hC).differentiableAt (by simp)
  have hV := (trace_contDiffAt T hp).differentiableAt (by simp)
  have h1 := hA.hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 := (incomingPrimitive_deriv hk (T.V p)).hasFDerivAt.comp p hV.hasFDerivAt
  have he : exteriorWave T C i k =
      (exteriorCutTerm T C i k ∘ Prod.fst) + (incomingPrimitive k ∘ T.V) := by
    ext q
    simp only [exteriorWave, exteriorCutTerm, Pi.add_apply, Function.comp_apply]
    ring
  rw [he]
  exact h1.add h2

/-- The physical radial derivative is the incoming phase times the
radial derivative of the affine label. Multiplying it by minus the
physical speed gives the current at fixed time. -/
theorem exteriorWave_radial {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} (hk : 0 < k) {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) :
    fderiv ℝ (exteriorWave T C i k) p (0,1) = dr T.V p • jin k (T.V p) ∧
    (-speed S m p) • fderiv ℝ (exteriorWave T C i k) p (0,1) =
      (-speed S m p * dr T.V p) • jin k (T.V p) := by
  have hr : fderiv ℝ (exteriorWave T C i k) p (0,1) = dr T.V p • jin k (T.V p) := by
    rw [(exteriorWave_hasFDerivAt T hk hp hm hη hC).fderiv]
    simp [dr]
  exact ⟨hr, by rw [hr, smul_smul]⟩

/-- Differentiation along the incoming characteristic leaves only the
time-dependent integration constant. -/
theorem exteriorWave_incoming {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} (hk : 0 < k) {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) :
    Xderiv (fun q => -speed S m q) (exteriorWave T C i k) p =
      deriv (exteriorCutTerm T C i k) p.1 := by
  have hV : fderiv ℝ T.V p (1,-speed S m p) = 0 := by
    rw [show ((1,-speed S m p) : Plane) = (1,0) - speed S m p • ((0,1) : Plane) by
      ext <;> simp, map_sub, map_smul, smul_eq_mul]
    exact T.transport p hp
  unfold Xderiv
  rw [(exteriorWave_hasFDerivAt T hk hp hm hη hC).fderiv]
  simp [hV]

/-- The physical free wave equation holds also at the moving cut. Its
radial derivative is identified using the exterior one-sided interval. -/
theorem exteriorWave_freeEquation {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} (hk : 0 < k) {p : Plane} (hp : p ∈ exterior d l m η)
    (hm : ContDiffAt ℝ ∞ m p.1) (hη : ContDiffAt ℝ ∞ η p.1)
    (hC : ContDiffAt ℝ ∞ (C i k) (η p.1)) (hspeed : DifferentiableAt ℝ (speed S m) p) :
    fderiv ℝ (Xderiv (fun q => -speed S m q) (exteriorWave T C i k)) p (0,1) = 0 := by
  let X := Xderiv (fun q => -speed S m q) (exteriorWave T C i k)
  have hdir : DifferentiableAt ℝ (fun q => ((1,-speed S m q) : Plane)) p :=
    (differentiableAt_const (1:ℝ)).prodMk hspeed.neg
  have hF := (exteriorWave_smoothAt T hp hm hη hC).fderiv_right (m := 1) (by simp)
  have hX : DifferentiableAt ℝ X p := (hF.differentiableAt (by simp)).clm_apply hdir
  have hvert : HasDerivAt (fun r : ℝ => (p.1,r)) ((0,1) : Plane) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hslice := hX.hasFDerivAt.comp_hasDerivAt p.2 hvert
  have hconst : EqOn (fun r => X (p.1,r))
      (fun _ => deriv (exteriorCutTerm T C i k) p.1) (Ici p.2) := by
    intro r hr
    have hq : (p.1,r) ∈ exterior d l m η := ⟨hp.1,hp.2.trans hr⟩
    exact exteriorWave_incoming T hk hq hm hη hC
  have hd := (hasDerivAt_const p.2 (deriv (exteriorCutTerm T C i k) p.1)).hasDerivWithinAt
    |>.congr hconst (hconst self_mem_Ici)
  exact (hslice.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Ici _))

/-- Equality on an overlap follows from equality on the cut and
agreement of the radial derivative throughout each connecting segment. -/
theorem exteriorWave_eq_of_radial_matching {C : Multiplet → ℝ → ℝ → ℂ}
    {i : Multiplet} {k : ℝ} (hk : 0 < k) {Y : Plane → ℂ} {z r : ℝ}
    (hcut : Y (cut d m z) = C i k (η z))
    (hV : ∀ s ∈ uIcc (d.D*m z) r, DifferentiableAt ℝ (fun u => T.V (z,u)) s)
    (hY : ∀ s ∈ uIcc (d.D*m z) r, HasDerivAt (fun u => Y (z,u))
      (deriv (fun u => T.V (z,u)) s • jin k (T.V (z,s))) s) :
    Y (z,r) = exteriorWave T C i k (z,r) := by
  let f := fun s => Y (z,s) - incomingPrimitive k (T.V (z,s))
  have hd (s : ℝ) (hs : s ∈ uIcc (d.D*m z) r) : HasDerivAt f 0 s := by
    have h := (incomingPrimitive_deriv hk (T.V (z,s))).scomp s (hV s hs).hasDerivAt
    simpa only [f, Function.comp_apply, sub_self] using (hY s hs).fun_sub h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (c := (0:ℂ)))
  rw [intervalIntegral.integral_zero] at he
  have hf := sub_eq_zero.mp he.symm
  change Y (z,r) - incomingPrimitive k (T.V (z,r)) =
    Y (cut d m z) - incomingPrimitive k (T.V (cut d m z)) at hf
  rw [hcut] at hf
  simp only [exteriorWave]
  linear_combination hf

end QG.Scalar.Barriers
