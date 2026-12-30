import QG.Scalar.BlackHoles.Barriers.RadialWaves.IncomingBounds
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialHistoryContinuation
import Mathlib.Analysis.ODE.ExistUnique

/-! Incoming rays in normalized radius, with proper time as the evolving
coordinate. The ray ODE need only see the prescribed travel reserve. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.BH QG.Canonical.TrialFamily
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

def incomingRayPoint (m t : ℝ → ℝ) (q : Plane) : Plane :=
  (t q.2, q.1*m (t q.2))

theorem incomingRayPoint_pos {m t : ℝ → ℝ} (hm : ∀ z, 0 < m z) (q : Plane) :
    pos m (incomingRayPoint m t q) = q.1 :=
  mul_div_cancel_right₀ _ (hm _).ne'

def incomingRayField (m t : ℝ → ℝ) (q : Plane) : ℝ :=
  incomingSlope S m (incomingRayPoint m t q)

private theorem rayField_eq {m t : ℝ → ℝ} (q : Plane) :
    incomingRayField S m t q =
      -incomingWeight S m (incomingRayPoint m t q) /
        incomingDenominator S m (incomingRayPoint m t q) := by
  unfold incomingRayField incomingSlope
  dsimp only
  split
  · rename_i hx
    rw [incomingWeight, static_shift_left S hx, sub_self, mul_zero, neg_zero, zero_div]
  · rfl

theorem incomingRayField_smooth
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {m t : ℝ → ℝ}
    (hm : ∀ z, 0 < m z) (hms : ContDiff ℝ ∞ m) (hts : ContDiff ℝ ∞ t)
    {q : Plane}
    (hden : 3 ≤ q.1 → 0 < incomingDenominator S m (incomingRayPoint m t q)) :
    ContDiffAt ℝ ∞ (incomingRayField S m t) q := by
  rcases lt_or_ge q.1 3 with hx | hx
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually_lt_const hx] with y hy
    unfold incomingRayField incomingSlope
    rw [incomingRayPoint_pos hm]
    exact ite_eq_left hy.le
  · have hcol : d.collar < q.1 := (d.limits.2.2.trans (by norm_num)).trans_le hx
    have ht : ContDiffAt ℝ ∞ (fun p : Plane => t p.2) q :=
      hts.contDiffAt.comp q contDiff_snd.contDiffAt
    have hmass : ContDiffAt ℝ ∞ (fun p : Plane => m (t p.2)) q :=
      hms.contDiffAt.comp q ht
    have hrate : ContDiffAt ℝ ∞ (fun p : Plane => deriv m (t p.2)) q :=
      (hms.deriv' (n := ∞)).contDiffAt.comp q ht
    have hshift : ContDiffAt ℝ ∞ (fun p : Plane => S.b p.1) q :=
      (static_shift_smooth S).contDiffAt.comp q contDiff_fst.contDiffAt
    have hIs : ContDiffAt ℝ ∞ (fun p : Plane => Iprofile S p.1) q :=
      ((static_Iprofile_regular S).1.contDiffAt (Ioi_mem_nhds hcol)).comp q
        contDiff_fst.contDiffAt
    have hJs : ContDiffAt ℝ ∞ (fun p : Plane => Jprofile S p.1) q :=
      ((static_Jprofile_regular S hdiag).contDiffAt (Ioi_mem_nhds hcol)).comp q
        contDiff_fst.contDiffAt
    have hN : ContDiffAt ℝ ∞ (fun p => fieldN S m (incomingRayPoint m t p)) q := by
      simp only [fieldN, incomingRayPoint_pos hm]
      exact (hJs.div (hmass.pow 2) (pow_ne_zero _ (hm _).ne')).exp
    have hx₀ : 0 < q.1 := (by norm_num : (0:ℝ) < 3).trans_le hx
    have hF : ContDiffAt ℝ ∞ (fun p => fieldF S m (incomingRayPoint m t p)) q := by
      simp only [fieldF, incomingRayPoint_pos hm]
      exact (contDiffAt_const.sub (contDiffAt_const.div contDiff_fst.contDiffAt hx₀.ne')).add
        ((contDiffAt_const.mul hIs).div ((hmass.pow 2).mul contDiff_fst.contDiffAt)
          (mul_ne_zero (pow_ne_zero _ (hm _).ne') hx₀.ne'))
    have hW : ContDiffAt ℝ ∞ (fun p => incomingWeight S m (incomingRayPoint m t p)) q := by
      simp only [incomingWeight, incomingRayPoint_pos hm]
      exact (hN.inv (Real.exp_ne_zero _)).mul (contDiffAt_const.sub hshift)
    have hD : ContDiffAt ℝ ∞ (fun p => incomingDenominator S m (incomingRayPoint m t p)) q := by
      simp only [incomingDenominator, incomingRayPoint_pos hm]
      exact hF.add ((hrate.mul contDiff_fst.contDiffAt).mul hW)
    rw [show incomingRayField S m t = _ from funext (rayField_eq S)]
    exact hW.neg.div hD (hden hx).ne'

theorem trialHistory_rate_before {l : Tag} {B : ℕ → ℝ} {W : RateWindow}
    (h : History l B W) (hB : 0 ≤ B 0) {s : ℝ} (hs : s ≤ h.finish+W.travel) :
    |deriv h.m (h.t s)| ≤ B 0/(h.m (h.t s))^2 := by
  rcases le_or_gt (-1:ℝ) s with h₀ | h₀
  · have hr := h.rate s ⟨h₀, hs⟩
    rw [← abs_neg, abs_of_nonneg hr.1, div_eq_mul_inv, ← inv_pow]
    exact hr.2.1
  · have heq : h.m =ᶠ[𝓝 (h.t s)] fun _ => M l := by
      have ht := (h.smooth.2.1.continuous.continuousAt (x := h.t s))
      have hη : h.η (h.t s) < -1 := ((h.clock.2 s).2.2.2.2).symm ▸ h₀
      filter_upwards [ht.eventually_lt_const hη] with y hy
      exact (h.clock.2 y).2.1 hy.le
    rw [heq.deriv_eq, deriv_const', abs_zero]
    exact div_nonneg hB (sq_nonneg _)

private theorem bounded_ray_flow {f : Plane → ℝ} {c D a b C : ℝ}
    (hD₁ : c < D) (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ q ∈ Icc c (D+1) ×ˢ Icc a b, ContDiffAt ℝ ∞ f q)
    (hb : ∀ q ∈ Icc c (D+1) ×ˢ Icc a b, f q ∈ Icc (-C) 0) :
    ∃ u : Plane → ℝ, ContinuousOn u (Icc a b ×ˢ Icc c (D+1)) ∧
      InjOn (fun p : Plane => (u p,p.2)) (Icc a b ×ˢ Ioo c (D+1)) ∧
      ∀ s ∈ Icc a b, u (s,D) = s ∧
        (∀ x ∈ Icc c D, u (s,x) ∈ Icc s (s+C*(D-x))) ∧
        (∀ x ∈ Icc c (D+1), |u (s,x)-s| ≤ C*|x-D|) ∧
        ∀ x ∈ Ioo c (D+1), u (s,x) ∈ Icc a b →
          HasDerivAt (fun y => u (s,y)) (f (x,u (s,x))) x := by
  let J := Icc c (D+1)
  let P := J ×ˢ Icc a b
  let clamp (s : ℝ) : ℝ := projIcc a b hab s
  have hCl : LipschitzWith 1 clamp := fun x y => LipschitzWith.projIcc hab x y
  have hmem (x : ℝ) : clamp x ∈ Icc a b := (projIcc a b hab x).2
  let g (x s : ℝ) := f (x,clamp s)
  have hdf : ContinuousOn (fun p => ‖fderiv ℝ f p‖) P :=
    fun p hp => ((hf p hp).fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact P).bddAbove_image hdf
  let k : ℝ≥0 := ⟨max 0 K, le_max_left _ _⟩
  have hLip : LipschitzOnWith k f P :=
    ((convex_Icc c (D+1)).prod (convex_Icc a b)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun q hq => (hf q hq).differentiableAt (by simp))
      (fun q hq => (hK ⟨q, hq, rfl⟩).trans (le_max_right _ _))
  have hGl (x : ℝ) (hx : x ∈ J) : LipschitzWith k (g x) := by
    have hp : LipschitzWith 1 (fun s => (x, clamp s)) := by
      simpa using (LipschitzWith.const x).prodMk hCl
    apply lipschitzOnWith_univ.mp
    have hm : MapsTo (fun s => (x,clamp s)) univ P := fun s _ => ⟨hx,hmem s⟩
    have hh := hLip.comp hp.lipschitzOnWith hm
    rw [mul_one] at hh
    exact hh
  have hGb (x : ℝ) (hx : x ∈ J) (s : ℝ) : g x s ∈ Icc (-C) 0 := hb _ ⟨hx,hmem s⟩
  let R : ℝ≥0 := ⟨|a|+|b|+1, by positivity⟩
  let L : ℝ≥0 := ⟨C, hC⟩
  let A := R + L * ⟨max 1 (D-c), zero_le_one.trans (le_max_left _ _)⟩
  have hP : IsPicardLindelof g (⟨D, ⟨hD₁.le, by linarith⟩⟩ : J) 0 A R L k := by
    refine ⟨fun x hx => (hGl x hx).lipschitzOnWith, ?_, ?_, ?_⟩
    · intro s _ x hx
      have hl : ContinuousAt (fun y : ℝ => (y,clamp s)) x :=
        continuousAt_id.prodMk continuousAt_const
      exact ((hf (x,clamp s) ⟨hx,hmem s⟩).continuousAt.comp_of_eq hl rfl).continuousWithinAt
    · intro x hx s _
      rw [Real.norm_eq_abs, abs_of_nonpos (hGb x hx s).2]
      change -g x s ≤ C
      linarith only [(hGb x hx s).1]
    · change (L:ℝ) * max (D+1-D) (D-c) ≤ (A:ℝ)-(R:ℝ)
      rw [show (D+1-D) = 1 by ring]
      simp only [A, NNReal.coe_add, add_sub_cancel_left]
      exact le_rfl
  obtain ⟨u, hu, huc⟩ := hP.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hball (s : ℝ) (hs : s ∈ Icc a b) : s ∈ Metric.closedBall (0:ℝ) R := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -(|a|+|b|+1) ≤ s ∧ s ≤ |a|+|b|+1
    exact ⟨by linarith only [hs.1, neg_abs_le a, abs_nonneg b],
      by linarith only [hs.2, le_abs_self b, abs_nonneg a]⟩
  have hD : D ∈ J := ⟨hD₁.le, by linarith⟩
  have hclamp_eq {s : ℝ} (hs : s ∈ Icc a b) : clamp s = s := by
    simp [clamp, projIcc_of_mem, hs]
  have huC : ContinuousOn u (Icc a b ×ˢ J) :=
    huc.mono (fun p hp => ⟨hball _ hp.1, hp.2⟩)
  have huS (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (fun x => u (s,x)) J :=
    huC.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hs,hx⟩)
  have huD (s : ℝ) (hs : s ∈ Icc a b) : u (s,D) = s := (hu s (hball s hs)).1
  have hcurveAt (s : ℝ) (hs : s ∈ Icc a b) (x : ℝ) (hx : x ∈ Ioo c (D+1)) :
      HasDerivAt (fun z => u (s,z)) (g x (u (s,x))) x :=
    ((hu s (hball s hs)).2 x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hinj : InjOn (fun p : Plane => (u p,p.2)) (Icc a b ×ˢ Ioo c (D+1)) := by
    rintro ⟨s,x⟩ hs ⟨r,y⟩ hr he
    have hxy : x = y := congrArg Prod.snd he
    subst y
    have hrs := ODE_solution_unique_of_mem_Icc
      (v := g) (s := fun _ => univ)
      (fun t ht => (hGl t ⟨ht.1.le,ht.2.le⟩).lipschitzOnWith) hs.2 (huS s hs.1)
      (hcurveAt s hs.1) (fun _ _ => mem_univ _) (huS r hr.1)
      (hcurveAt r hr.1) (fun _ _ => mem_univ _) (congrArg Prod.fst he)
    exact Prod.ext ((huD s hs.1).symm.trans ((hrs hD).trans (huD r hr.1))) rfl
  refine ⟨u, huC, hinj, fun s hs => ?_⟩
  have hinit := huD s hs
  have hcurve := (hu s (hball s hs)).2
  have ha : AntitoneOn (fun x => u (s,x)) J :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hcurve x hx).continuousWithinAt)
      (fun x hx => (hcurve x (interior_subset hx)).mono interior_subset)
      (fun x hx => (hGb x (interior_subset hx) (u (s,x))).2)
  have hm : MonotoneOn (fun x => u (s,x)+C*x) J :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hcurve x hx).continuousWithinAt.add
        (continuous_const.mul continuous_id).continuousWithinAt)
      (fun x hx => ((hcurve x (interior_subset hx)).mono interior_subset).add
        ((hasDerivAt_id' x).const_mul C).hasDerivWithinAt)
      (fun x hx => by linarith only [(hGb x (interior_subset hx) (u (s,x))).1])
  have hstrip (x : ℝ) (hx : x ∈ Icc c D) : u (s,x) ∈ Icc s (s+C*(D-x)) := by
    have hx' : x ∈ J := ⟨hx.1, hx.2.trans hD.2⟩
    have hlow := ha hx' hD hx.2
    have hhigh := hm hx' hD hx.2
    change u (s,D) ≤ u (s,x) at hlow
    change u (s,x)+C*x ≤ u (s,D)+C*D at hhigh
    rw [hinit] at hlow hhigh
    exact ⟨hlow, by linarith only [hhigh]⟩
  refine ⟨hinit, hstrip, ?_, fun x hx hx' => ?_⟩
  · intro x hx
    rcases le_total x D with hxd | hdx
    · have hsx := hstrip x ⟨hx.1,hxd⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hsx.1), abs_of_nonpos (sub_nonpos.mpr hxd), neg_sub]
      linarith only [hsx.2]
    · have hanti := ha hD hx hdx
      have hmono := hm hD hx hdx
      change u (s,x) ≤ u (s,D) at hanti
      change u (s,D)+C*D ≤ u (s,x)+C*x at hmono
      rw [hinit] at hanti hmono
      rw [abs_of_nonpos (sub_nonpos.mpr hanti), abs_of_nonneg (sub_nonneg.mpr hdx)]
      linarith only [hmono]
  · have hh := hcurveAt s hs x hx
    rwa [show g x (u (s,x)) = _ from congrArg (fun y => f (x,y)) (hclamp_eq hx')] at hh

/-- The bounded ray flow on a larger rectangle. The same injective
flow solves the original equation whenever its value stays inside the
history's prescribed interval. -/
theorem incomingRay_buffer_of_floor
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {B : ℕ → ℝ} (hB : 0 ≤ B 0)
    {H : ℝ} (hf : IncomingFloor S (B 0) H) :
    ∀ {l : Tag} {W : RateWindow} (h : History l B W) (a : ℝ),
      a ≤ h.finish → (∀ z, H ≤ h.m z) →
      let b := h.finish+W.travel
      ∃ u : Plane → ℝ, ContinuousOn u (Icc a b ×ˢ Icc d.collar (d.D+1)) ∧
        InjOn (fun p : Plane => (u p,p.2)) (Icc a b ×ˢ Ioo d.collar (d.D+1)) ∧
        ∀ s ∈ Icc a b, u (s,d.D) = s ∧
          (∀ x ∈ Icc d.collar d.D,
            u (s,x) ∈ Icc s (s+16*Real.exp 1*(d.D-x))) ∧
          (∀ x ∈ Icc d.collar (d.D+1), |u (s,x)-s| ≤ 16*Real.exp 1*|x-d.D|) ∧
          ∀ x ∈ Ioo d.collar (d.D+1), u (s,x) ∈ Icc a b →
            HasDerivAt (fun y => u (s,y))
              (incomingRayField S h.m h.t (x,u (s,x))) x := by
  intro l W h a ha hm
  have hmass (z : ℝ) : 0 < h.m z := (h.clock.2 z).1
  let b := h.finish+W.travel
  have hab : a ≤ b := ha.trans (le_add_of_nonneg_right W.positive.1.le)
  have hD : d.collar < d.D := d.limits.2.2.trans (by linarith only [d.limits.1])
  have hp (q : Plane) (hq : q ∈ Icc d.collar (d.D+1) ×ˢ Icc a b) (hx : 3 ≤ q.1) :
      1/4 ≤ fieldF S h.m (incomingRayPoint h.m h.t q) ∧
        1/8 ≤ incomingDenominator S h.m (incomingRayPoint h.m h.t q) ∧
        incomingRayField S h.m h.t q ∈ Icc (-16*Real.exp 1) 0 := by
    refine hf h.m (incomingRayPoint h.m h.t q) (hm _) ?_
      (trialHistory_rate_before h hB hq.2.2)
    simpa only [incomingRayPoint_pos hmass] using (show q.1 ∈ Icc 3 (d.D+1) from ⟨hx,hq.1.2⟩)
  have hs (q : Plane) (hq : q ∈ Icc d.collar (d.D+1) ×ˢ Icc a b) :
      ContDiffAt ℝ ∞ (incomingRayField S h.m h.t) q :=
    incomingRayField_smooth S hdiag hmass h.smooth.1 h.smooth.2.2
      (fun hx => (by norm_num : (0:ℝ) < 1/8).trans_le (hp q hq hx).2.1)
  have hb (q : Plane) (hq : q ∈ Icc d.collar (d.D+1) ×ˢ Icc a b) :
      incomingRayField S h.m h.t q ∈ Icc (-(16*Real.exp 1)) 0 := by
    rcases le_or_gt 3 q.1 with hx | hx
    · simpa only [neg_mul] using (hp q hq hx).2.2
    · unfold incomingRayField incomingSlope
      rw [incomingRayPoint_pos hmass, ite_eq_left hx.le]
      exact ⟨neg_nonpos.mpr (by positivity), le_rfl⟩
  exact bounded_ray_flow hD hab (by positivity : 0 ≤ 16*Real.exp 1) hs hb

/-- The buffered ray flow at the stationary design’s mass floor. -/
theorem incomingRay_buffer_exists
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {B : ℕ → ℝ} (hB : 0 ≤ B 0) :
    ∃ M₀ > (0:ℝ), ∀ {l : Tag} {W : RateWindow} (h : History l B W) (a : ℝ),
      a ≤ h.finish → (∀ z, M₀ ≤ h.m z) →
      let b := h.finish+W.travel
      ∃ u : Plane → ℝ, ContinuousOn u (Icc a b ×ˢ Icc d.collar (d.D+1)) ∧
        InjOn (fun p : Plane => (u p,p.2)) (Icc a b ×ˢ Ioo d.collar (d.D+1)) ∧
        ∀ s ∈ Icc a b, u (s,d.D) = s ∧
          (∀ x ∈ Icc d.collar d.D,
            u (s,x) ∈ Icc s (s+16*Real.exp 1*(d.D-x))) ∧
          (∀ x ∈ Icc d.collar (d.D+1), |u (s,x)-s| ≤ 16*Real.exp 1*|x-d.D|) ∧
          ∀ x ∈ Ioo d.collar (d.D+1), u (s,x) ∈ Icc a b →
            HasDerivAt (fun y => u (s,y))
              (incomingRayField S h.m h.t (x,u (s,x))) x := by
  obtain ⟨H, hH, hf⟩ := incoming_denominator_floor S hdiag hB
  exact ⟨H, hH, incomingRay_buffer_of_floor S hdiag hB hf⟩

/-- On any admissible history with enough travel reserve and large mass,
the normalized incoming rays have a joint continuous realization and
solve the exact radial ODE. Their proper-time delay is bounded uniformly. -/
theorem incomingRay_exists
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) {B : ℕ → ℝ} (hB : 0 ≤ B 0) :
    ∃ M₀ > (0:ℝ), ∀ {l : Tag} {W : RateWindow} (h : History l B W) (a : ℝ),
      a ≤ h.finish → 16*Real.exp 1*(d.D-d.collar) ≤ W.travel →
      (∀ z, M₀ ≤ h.m z) →
      ∃ u : Plane → ℝ, ContinuousOn u (Icc a h.finish ×ˢ Icc d.collar d.D) ∧
        ∀ s ∈ Icc a h.finish, u (s,d.D) = s ∧
          (∀ x ∈ Icc d.collar d.D,
            u (s,x) ∈ Icc s (s+16*Real.exp 1*(d.D-x))) ∧
          ∀ x ∈ Ioc d.collar d.D,
            HasDerivAt (fun y => u (s,y))
              (incomingRayField S h.m h.t (x,u (s,x))) x := by
  obtain ⟨M₀, hM₀, hbuffer⟩ := incomingRay_buffer_exists S hdiag hB
  refine ⟨M₀, hM₀, fun {l W} h a ha hW hm => ?_⟩
  obtain ⟨u, hu, _, he⟩ := hbuffer h a ha hm
  refine ⟨u, hu.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans
    (le_add_of_nonneg_right W.positive.1.le)⟩, ⟨hp.2.1, hp.2.2.trans (by linarith)⟩⟩),
    fun s hs => ?_⟩
  obtain ⟨huD, hstay, _, hcurve⟩ := he s ⟨hs.1, hs.2.trans
    (le_add_of_nonneg_right W.positive.1.le)⟩
  refine ⟨huD, hstay, fun x hx => hcurve x ⟨hx.1,hx.2.trans_lt (by linarith)⟩
    ⟨hs.1.trans (hstay x ⟨hx.1.le,hx.2⟩).1, ?_⟩⟩
  have htravel := mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1.le d.D)
    (by positivity : 0 ≤ 16*Real.exp 1)
  exact (hstay x ⟨hx.1.le,hx.2⟩).2.trans
    (add_le_add hs.2 (htravel.trans hW))

end QG.Scalar.Barriers
