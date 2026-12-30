import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingRay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact variation of the scalar incoming ray flow. -/

noncomputable section

open Set MeasureTheory Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.TrialFamily
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

def raySecantPoint (u v : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, v p.1 + p.2*(u p.1-v p.1))

def raySecantIntegrand (f : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f (raySecantPoint u v p) (0,1)

def raySecant (f : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, raySecantIntegrand f u v (x,t)

private theorem raySecantIntegrand_continuous
    {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {c D : ℝ}
    (hu : ContinuousOn u (Icc c D)) (hv : ContinuousOn v (Icc c D))
    (hf : ∀ p ∈ Icc c D ×ˢ Icc 0 1,
      ContDiffAt ℝ 1 f (raySecantPoint u v p)) :
    ContinuousOn (raySecantIntegrand f u v) (Icc c D ×ˢ Icc 0 1) := by
  let X := Icc c D ×ˢ Icc (0:ℝ) 1
  have huc : ContinuousOn (fun p : ℝ × ℝ => u p.1) X :=
    hu.comp continuousOn_fst (fun p hp => hp.1)
  have hvc : ContinuousOn (fun p : ℝ × ℝ => v p.1) X :=
    hv.comp continuousOn_fst (fun p hp => hp.1)
  have hp : ContinuousOn (raySecantPoint u v) X :=
    continuousOn_fst.prodMk (hvc.add (continuousOn_snd.mul (huc.sub hvc)))
  intro p hP
  have hc : ContinuousAt (fderiv ℝ f) (raySecantPoint u v p) :=
    ((hf p hP).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((hc.comp_continuousWithinAt (hp p hP)).clm_apply continuousWithinAt_const)

private theorem raySecant_continuous
    {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {c D : ℝ} (hD : c ≤ D)
    (hu : ContinuousOn u (Icc c D)) (hv : ContinuousOn v (Icc c D))
    (hf : ∀ p ∈ Icc c D ×ˢ Icc 0 1,
      ContDiffAt ℝ 1 f (raySecantPoint u v p)) :
    ContinuousOn (raySecant f u v) (Icc c D) := by
  let F (x t : ℝ) := raySecantIntegrand f u v (projIcc c D hD x, projIcc 0 1 zero_le_one t)
  have hp : Continuous (fun p : ℝ × ℝ =>
      ((projIcc c D hD p.1 : ℝ), (projIcc (0:ℝ) 1 zero_le_one p.2 : ℝ))) :=
    (((LipschitzWith.projIcc hD).continuous.subtype_val).comp continuous_fst).prodMk
      (((LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).continuous.subtype_val).comp
        continuous_snd)
  have hFc : Continuous (Function.uncurry F) :=
    (raySecantIntegrand_continuous hu hv hf).comp_continuous hp
      (fun p => ⟨(projIcc c D hD p.1).2, (projIcc 0 1 zero_le_one p.2).2⟩)
  have hparam := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hFc 0 1
  refine hparam.continuousOn.congr (fun x hx => ?_)
  apply intervalIntegral.integral_congr
  intro t ht
  change raySecantIntegrand f u v (x,t) = _
  rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at ht
  simp [F, projIcc_of_mem, hx, ht]

private theorem raySecant_factor
    {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (raySecantPoint u v (x,t))) :
    f (x,u x) - f (x,v x) = raySecant f u v x * (u x-v x) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun t => f (raySecantPoint u v (x,t)))
        (raySecantIntegrand f u v (x,t)*(u x-v x)) t := by
    have hline : HasDerivAt (fun t => raySecantPoint u v (x,t)) (0,u x-v x) t := by
      change HasDerivAt (fun t => (x,v x+t*(u x-v x))) (0,u x-v x) t
      simpa only [one_mul] using (hasDerivAt_const t x).prodMk
        (((hasDerivAt_id' t).mul_const (u x-v x)).const_add (v x))
    have hfd := ((hf t ht).differentiableAt (by norm_num)).hasFDerivAt
    have hscale : ((0,u x-v x) : ℝ × ℝ) = (u x-v x) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    apply (hfd.comp_hasDerivAt t hline).congr_deriv
    rw [hscale, map_smul]
    exact mul_comm _ _
  have hc : ContinuousOn (fun t => raySecantIntegrand f u v (x,t)) (Icc (0:ℝ) 1) := by
    intro t ht
    have hp : ContinuousAt (fun t => raySecantPoint u v (x,t)) t := by
      change ContinuousAt (fun t : ℝ => (x,v x+t*(u x-v x))) t
      fun_prop
    have hcf := ((hf t ht).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((hcf.comp_of_eq hp rfl).clm_apply continuousAt_const).continuousWithinAt
  rw [raySecant, ← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using ht))
    ((hc.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  simp [raySecantPoint]

/-- Two solutions have strictly ordered values at any common radius
when their outer proper-time values are strictly ordered. The exact
factor is the exponential integral of the secant of the ray field. -/
theorem ray_difference
    {f : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {c D x₀ : ℝ} (hD : c < D) (h₀ : x₀ ∈ Icc c D)
    (hu : ContinuousOn u (Icc c D)) (hv : ContinuousOn v (Icc c D))
    (hdu : ∀ x ∈ Ioo c D, HasDerivAt u (f (x,u x)) x)
    (hdv : ∀ x ∈ Ioo c D, HasDerivAt v (f (x,v x)) x)
    (hf : ∀ p ∈ Icc c D ×ˢ Icc 0 1,
      ContDiffAt ℝ 1 f (raySecantPoint u v p)) :
    ∀ x ∈ Icc c D, u x-v x = (u x₀-v x₀)*Real.exp (∫ y in x₀..x, raySecant f u v y) := by
  let A := raySecant f u v
  let P (x : ℝ) := ∫ y in x₀..x, A y
  let g (x : ℝ) := (u x-v x) * Real.exp (-P x)
  have hA := raySecant_continuous hD.le hu hv hf
  let A' (x : ℝ) := A (projIcc c D hD.le x)
  have hA' : Continuous A' :=
    hA.comp_continuous ((LipschitzWith.projIcc hD.le).continuous.subtype_val)
      (fun x => (projIcc c D hD.le x).2)
  have he (x : ℝ) (hx : x ∈ Icc c D) : P x = ∫ y in x₀..x, A' y := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Icc c D := uIcc_subset_Icc h₀ hx hy
    simp only [A', projIcc_of_mem _ hy']
  have hparam : Continuous (fun x : ℝ => ∫ y in x₀..x, A' y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) => A') (hA'.comp continuous_snd) continuous_id
  have hPc : ContinuousOn P (Icc c D) :=
    hparam.continuousOn.congr (fun x hx => he x hx)
  have hg : ContinuousOn g (Icc c D) := (hu.sub hv).mul hPc.neg.rexp
  have hgd (x : ℝ) (hx : x ∈ Ioo c D) : HasDerivAt g 0 x := by
    have hP := intervalIntegral.integral_hasDerivAt_right (hA'.intervalIntegrable x₀ x)
      hA'.stronglyMeasurable.stronglyMeasurableAtFilter hA'.continuousAt
    have hP' : HasDerivAt P (A x) x := by
      have heA : A' x = A x := by simp only [A', projIcc_of_mem _ ⟨hx.1.le,hx.2.le⟩]
      rw [heA] at hP
      refine hP.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact he y ⟨hy.1.le, hy.2.le⟩
    have hd := (hdu x hx).sub (hdv x hx)
    rw [raySecant_factor (fun t ht => hf (x,t) ⟨⟨hx.1.le,hx.2.le⟩,ht⟩)] at hd
    exact (hd.mul hP'.neg.exp).congr_deriv (by dsimp only [A, Pi.sub_apply]; ring)
  have hg₁ : MonotoneOn g (Icc c D) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hg
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x hx).hasDerivWithinAt
    · exact fun _ _ => le_rfl
  have hg₂ : AntitoneOn g (Icc c D) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hg
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x hx).hasDerivWithinAt
    · exact fun _ _ => le_rfl
  intro x hx
  have hxD : g x = g x₀ := by
    rcases le_total x x₀ with hle | hle
    · exact le_antisymm (hg₁ hx h₀ hle) (hg₂ hx h₀ hle)
    · exact le_antisymm (hg₂ h₀ hx hle) (hg₁ h₀ hx hle)
  have hD₀ : g x₀ = u x₀-v x₀ := by simp [g,P]
  rw [hD₀] at hxD
  change (u x-v x)*Real.exp (-(P x)) = u x₀-v x₀ at hxD
  apply (eq_div_iff (Real.exp_ne_zero (-(P x)))).2 at hxD
  rwa [div_eq_mul_inv, ← Real.exp_neg, neg_neg] at hxD

/-- The large-mass incoming rays have strict label order at every radius
in the strip. The exponential secant formula applies to the same rays
constructed by `incomingRay_exists`. -/
theorem incomingRay_strictMono {d : Taper} (S : Static d)
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {B : ℕ → ℝ} (hB : 0 ≤ B 0) :
    ∃ M₀ > (0:ℝ), ∀ {l : Tag} {W : RateWindow} (h : History l B W) (a : ℝ),
      a ≤ h.finish → 16*Real.exp 1*(d.D-d.collar) ≤ W.travel →
      (∀ z, M₀ ≤ h.m z) →
      ∀ u : Plane → ℝ, ContinuousOn u (Icc a h.finish ×ˢ Icc d.collar d.D) →
        (∀ s ∈ Icc a h.finish, u (s,d.D) = s ∧
          (∀ x ∈ Icc d.collar d.D,
            u (s,x) ∈ Icc s (s+16*Real.exp 1*(d.D-x))) ∧
          ∀ x ∈ Ioc d.collar d.D,
            HasDerivAt (fun y => u (s,y))
              (incomingRayField S h.m h.t (x,u (s,x))) x) →
        ∀ x ∈ Icc d.collar d.D, StrictMonoOn (fun s => u (s,x)) (Icc a h.finish) := by
  obtain ⟨M₀, hM₀, hden⟩ := incoming_denominator_floor S hdiag hB
  refine ⟨M₀, hM₀, fun {l W} h a _ hW hm u huc hue x hx s hs r hr hsr => ?_⟩
  let f := incomingRayField S h.m h.t
  have hmass (z : ℝ) : 0 < h.m z := (h.clock.2 z).1
  have hcut : d.collar < d.D := d.limits.2.2.trans (by linarith only [d.limits.1])
  have hsub (q : ℝ) (hq : q ∈ Icc a h.finish) (y : ℝ) (hy : y ∈ Icc d.collar d.D) :
      u (q,y) ∈ Icc a (h.finish+W.travel) := by
    have hh := (hue q hq).2.1 y hy
    have htrav := mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 d.D)
      (by positivity : 0 ≤ 16*Real.exp 1)
    exact ⟨hq.1.trans hh.1, hh.2.trans (add_le_add hq.2 (htrav.trans hW))⟩
  have hf (q : Plane) (hq : q ∈ Icc d.collar d.D ×ˢ Icc a (h.finish+W.travel)) :
      ContDiffAt ℝ 1 f q := by
    refine (incomingRayField_smooth S hdiag hmass h.smooth.1 h.smooth.2.2 ?_).of_le (by simp)
    intro hx
    have hpos : pos h.m (incomingRayPoint h.m h.t q) ∈ Icc 3 (d.D+1) := by
      rw [incomingRayPoint_pos hmass]
      exact ⟨hx, hq.1.2.trans (by linarith)⟩
    have hc := hden h.m (incomingRayPoint h.m h.t q) (hm _) hpos
      (trialHistory_rate_before h hB hq.2.2)
    exact (by norm_num : (0:ℝ) < 1/8).trans_le hc.2.1
  have hC (q : ℝ) (hq : q ∈ Icc a h.finish) :
      ContinuousOn (fun y => u (q,y)) (Icc d.collar d.D) :=
    huc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hq,hy⟩)
  have he := ray_difference (f := f) hcut ⟨hcut.le,le_rfl⟩ (hC r hr) (hC s hs)
    (fun y hy => (hue r hr).2.2 y ⟨hy.1, hy.2.le⟩)
    (fun y hy => (hue s hs).2.2 y ⟨hy.1, hy.2.le⟩) (fun p hp => ?_) x hx
  · rw [(hue r hr).1, (hue s hs).1] at he
    apply sub_pos.mp
    rw [he]
    exact mul_pos (sub_pos.mpr hsr) (Real.exp_pos _)
  · apply hf
    refine ⟨hp.1, ?_⟩
    have h₁ := hsub s hs p.1 hp.1
    have h₂ := hsub r hr p.1 hp.1
    have h₃ := (convex_Icc a (h.finish+W.travel)) h₁ h₂ (sub_nonneg.mpr hp.2.2)
      hp.2.1 (sub_add_cancel (1:ℝ) p.2)
    convert h₃ using 1
    simp only [raySecantPoint, smul_eq_mul]
    ring

end QG.Scalar.Barriers
