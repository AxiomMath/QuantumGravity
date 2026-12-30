import QG.Scalar.Geometry.Flow.KernelCalculus
import QG.Scalar.Geometry.Flow.JointSlope
import QG.Scalar.Geometry.Flow.TangentDifference

/-! Base variations of the tangent propagator on a signed slab. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T s t r : ℝ}

/-- Differentiating a base trajectory inserts the variation of its
linearized velocity between two homogeneous propagations. -/
theorem kernel_base_derivative (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    {x : ℝ → Amp} {w : Amp} {b₀ : ℝ → Amp}
    (hr : 0 < r) (hT : 4 * T < F.time / δ) (hs : |s| < T) (ht : |t| < T)
    (hx : ∀ h ∈ Ioo (-r) r, SmoothEnergy (x h) ∧ xNorm 6 (x h) ≤ δ ∧
      ∀ u, |u| ≤ T → xNorm 6 (F.flow (x h) u) ≤ δ)
    (hw : SmoothEnergy w)
    (cy : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (x p.1) p.2))
      (Ioo (-r) r ×ˢ Ioo (-T) T))
    (h₀ : ∀ u ∈ Ioo (-T) T, SmoothEnergy (b₀ u) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (vectorField (F.gradient.linearization (F.flow (x h) u)
        (F.tangent (F.flow (x 0) s) w (u - s))))) (coordinates m (b₀ u)) 0)
    (m : ℕ) :
    HasDerivAt (fun h => coordinates m (F.tangent (F.flow (x h) s) w (t - s)))
      (∫ u in s..t, coordinates m (F.tangent (F.flow (x 0) u) (b₀ u) (t - u))) 0 := by
  let I := Ioo (-r) r
  let J := Ioo (-T) T
  let y (p : ℝ × ℝ) := F.flow (x p.1) p.2
  let v (u : ℝ) := F.tangent (y (0,s)) w (u - s)
  let f (h u : ℝ) := vectorField (F.gradient.linearization (y (h,u)) (v u))
  let g (p : ℝ × ℝ) := f p.1 p.2 - f 0 p.2
  have hzero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hr, hr⟩
  have hlim : T < F.time / δ := by linarith [abs_nonneg s]
  have hsub : uIcc s t ⊆ J := ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht)
  have hy (p : ℝ × ℝ) (hp : p ∈ I ×ˢ J) : inBall F.gradient.radius (y p) ∧ SmoothEnergy (y p) := by
    obtain ⟨hb, hS, _⟩ := (W.interval hδ (hx _ hp.1).1 (hx _ hp.1).2.1).solved.2 p.2
      (abs_le.mp ((abs_lt.mpr hp.2).trans hlim).le)
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hS⟩
  have hv (u : ℝ) (hu : u ∈ J) : SmoothEnergy (v u) :=
    W.kernel_smooth hδ (hx _ hzero).1 (hx _ hzero).2.1 hT (hx _ hzero).2.2 hs.le (abs_lt.mpr hu).le hw
  have cv (j : ℕ) : ContinuousOn (coordinates j ∘ v) J := fun u hu =>
    (W.kernel_target_derivative hδ (hx _ hzero).1 (hx _ hzero).2.1 hT (hx _ hzero).2.2
      hs.le (abs_lt.mpr hu).le hw j).continuousAt.continuousWithinAt
  obtain ⟨b, hb, cb, hsec⟩ := F.gradient.joint_velocity_slope hr hy hv cy cv
  let L := Icc (-(r / 2)) (r / 2)
  let shift (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + s)
  have hL : L ⊆ I := fun _ hh => abs_lt.mp ((abs_le.mpr hh).trans_lt (half_lt_self hr))
  have hu (u : ℝ) (hu : u ∈ uIcc 0 (t - s)) : u + s ∈ uIcc s t := by
    have he : (t - s) + s = t := sub_add_cancel t s
    have hmin : min s t = min 0 (t - s) + s := by
      rw [← min_add_add_right, zero_add, he]
    have hmax : max s t = max 0 (t - s) + s := by
      rw [← max_add_add_right, zero_add, he]
    rw [uIcc, mem_Icc, hmin, hmax]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmaps : MapsTo shift (L ×ˢ uIcc 0 (t - s)) (I ×ˢ J) :=
    fun p hp => ⟨hL hp.1, hsub (hu _ hp.2)⟩
  have cshift : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hfactor (h : ℝ) (hh : h ∈ L) (u : ℝ) (hu' : u ∈ uIcc 0 (t-s)) :
      g (shift (h,u)) = h • b (shift (h,u)) := by
    by_cases hn : h = 0
    · subst h
      simp only [shift, g, sub_self, zero_smul]
    change f h (u+s) - f 0 (u+s) = h • b (h,u+s)
    rw [(hsec _ (hsub (hu _ hu'))).2 _ (hL hh) hn, variationQuotient,
      smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hi := W.integral_derivative (y := y ∘ shift) (b := b ∘ shift) (g := g ∘ shift)
    hδ (half_pos hr) (sub_date_lt hT hs.le ht.le)
    (fun p hp => ⟨(hy _ (hmaps hp)).2, hb _ (hmaps hp),
      (hx _ (hL hp.1)).2.2 _ (abs_lt.mpr (hmaps hp).2).le⟩)
    (fun j => (cy j).continuousOn.comp cshift.continuousOn hmaps)
    (fun j => (cb j).comp cshift.continuousOn hmaps) hfactor m
  have translate (a : ℝ → Amp) (h : ℝ) :
      (∫ u in (0 : ℝ)..t-s, coordinates m (F.tangent (y (h,u+s)) (a (u+s)) (t-s-u))) =
      ∫ u in s..t, coordinates m (F.tangent (y (h,u)) (a u) (t-u)) := by
    simp_rw [show ∀ u : ℝ, t - s - u = t - (u+s) by intro u; ring]
    simpa only [zero_add, sub_add_cancel] using intervalIntegral.integral_comp_add_right
      (a := 0) (b := t-s) (fun u => coordinates m (F.tangent (y (h,u)) (a u) (t-u))) s
  have hi' : HasDerivAt (fun h => ∫ u in s..t, coordinates m (F.tangent (y (h,u)) (g (h,u)) (t-u)))
      (∫ u in s..t, coordinates m (F.tangent (y (0,u)) (b (0,u)) (t-u))) 0 := by
    simp only [Function.comp_apply, shift] at hi
    rw [translate (fun u => b (0,u)) 0] at hi
    exact hi.congr_of_eventuallyEq (Eventually.of_forall fun h => (translate (fun u => g (h,u)) h).symm)
  have hbEq (u : ℝ) (hu : u ∈ J) : b (0,u) =ᵐ[volume] b₀ u := by
    apply SmallBranch.ae_eq_of_coordinates_eq (hb (0,u) ⟨hzero, hu⟩ 2) ((h₀ u hu).1 2)
    exact ((hsec u hu).1 2).unique ((h₀ u hu).2 2)
  have hI :
      (∫ u in s..t, coordinates m (F.tangent (y (0,u)) (b (0,u)) (t-u))) =
      ∫ u in s..t, coordinates m (F.tangent (y (0,u)) (b₀ u) (t-u)) := by
    apply intervalIntegral.integral_congr
    intro u hu'
    have hj := hsub hu'
    have ha := abs_lt.mpr hj
    have H := W.at_date hδ (hx _ hzero).1 (hx _ hzero).2.1 hT (hx _ hzero).2.2 ha.le
    have hd := (sub_date_lt hT ha.le ht.le).le
    have hb' := hb (0,u) ⟨hzero,hj⟩
    have h₀' := (h₀ u hj).1
    exact SmallBranch.coordinates_congr ((H.equation _ hb' _ hd).1 m)
      ((H.equation _ h₀' _ hd).1 m) (H.input_congr hd hb' h₀' (hbEq u hj))
  rw [hI] at hi'
  apply (hi'.const_add (coordinates m (v t))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
  exact W.kernel_comparison hδ (hx _ hh).1 (hx _ hh).2.1 hT (hx _ hh).2.2 hs ht
    (hx _ hzero).1 (hx _ hzero).2.1 (hx _ hzero).2.2 hw m

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
