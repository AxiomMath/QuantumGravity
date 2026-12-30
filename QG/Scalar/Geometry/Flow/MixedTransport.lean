import QG.Scalar.Geometry.Flow.TangentComparison
import QG.Scalar.Geometry.Flow.TangentDifference

/-! The derivative of the tangent with respect to its base, as a signed
integral of the derivative of the linearized velocity. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T r t : ℝ}

/-- A continuously filled divided difference of the linearized velocity
gives the variation with respect to the base in every strong coordinate. -/
theorem TangentWindow.differentiate (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    {x : ℝ → Amp} {w : Amp} {b : ℝ × ℝ → Amp} (hr : 0 < r) (hT : 4 * T < F.time / δ)
    (hx : ∀ h ∈ Ioo (-r) r, SmoothEnergy (x h) ∧ xNorm 6 (x h) ≤ δ ∧
      ∀ s, |s| ≤ T → xNorm 6 (F.flow (x h) s) ≤ δ) (hw : SmoothEnergy w)
    (cy : ∀ m, ContinuousOn (fun p : ℝ × ℝ => coordinates m (F.flow (x p.1) p.2))
      (Ioo (-r) r ×ˢ Ioo (-T) T))
    (hb : ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-T) T, SmoothEnergy (b p))
    (cb : ∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-r) r ×ˢ Ioo (-T) T))
    (he : ∀ s ∈ Ioo (-T) T, let v := F.tangent (x 0) w s
      let f := fun h => vectorField (F.gradient.linearization (F.flow (x h) s) v)
      ∀ h ∈ Ioo (-r) r, h ≠ 0 → b (h,s) = variationQuotient h (f h) (f 0))
    (ht : |t| < T) :
    ∃ u, SmoothEnergy u ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.tangent (x h) w t)) (coordinates m u) 0 ∧
      coordinates m u =
        ∫ s in (0:ℝ)..t, coordinates m (F.tangent (F.flow (x 0) s) (b (0,s)) (t-s)) := by
  let y (p : ℝ × ℝ) := F.flow (x p.1) p.2
  let v := F.tangent (x 0) w
  let f (h s : ℝ) := vectorField (F.gradient.linearization (y (h,s)) (v s))
  let g (p : ℝ × ℝ) := f p.1 p.2 - f 0 p.2
  let L (m : ℕ) := ∫ s in (0:ℝ)..t, coordinates m (F.tangent (y (0,s)) (b (0,s)) (t-s))
  have h0 : 0 ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hr' := half_pos hr
  have htime : T < F.time / δ := by linarith [abs_nonneg t]
  have hsub : Icc (-(r / 2)) (r / 2) ⊆ Ioo (-r) r :=
    fun _ hh => abs_lt.mp ((abs_le.mpr hh).trans_lt (half_lt_self hr))
  have hs : uIcc 0 t ⊆ Ioo (-T) T := ordConnected_Ioo.uIcc_subset
    (abs_lt.mp (abs_zero.le.trans_lt ((abs_nonneg t).trans_lt ht))) (abs_lt.mp ht)
  have hrect := Set.prod_mono hsub hs
  have hy (p : ℝ × ℝ) (hp : p ∈ Icc (-(r / 2)) (r / 2) ×ˢ uIcc 0 t) :
      SmoothEnergy (y p) ∧ SmoothEnergy (b p) ∧ xNorm 6 (y p) ≤ δ := by
    obtain ⟨ha, hsize, hg⟩ := hx p.1 (hsub hp.1)
    have hp₂ : |p.2| < T := abs_lt.mpr (hs hp.2)
    exact ⟨((W.interval hδ ha hsize).solved.2 p.2 (abs_le.mp (hp₂.trans htime).le)).2.1,
      hb p (hrect hp), hg _ hp₂.le⟩
  have hg (h : ℝ) (hh : h ∈ Icc (-(r / 2)) (r / 2)) (s : ℝ) (hs' : s ∈ uIcc 0 t) :
      g (h,s) = h • b (h,s) := by
    by_cases hn : h = 0
    · subst h
      simp only [g, sub_self, zero_smul]
    rw [he s (hs hs') h (hsub hh) hn, variationQuotient, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hd (m : ℕ) : HasDerivAt (fun h => coordinates m (F.tangent (x h) w t)) (L m) 0 := by
    have hi := W.integral_derivative (g := g) (y := y) hδ hr' (ht.trans htime)
      hy (fun j => (cy j).mono hrect) (fun j => (cb j).mono hrect) hg m
    apply (hi.const_add (coordinates m (v t))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h0] with h hh
    exact W.comparison hδ (hx _ hh).1 (hx _ hh).2.1 hT (hx _ hh).2.2 ht
      (hx _ h0).1 (hx _ h0).2.1 hw m
  have hsmooth : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (F.tangent (x h) w t) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with h hh
    exact ((W.interval hδ (hx h hh).1 (hx h hh).2.1).equation w hw t (ht.trans htime).le).1
  obtain ⟨u, hu, heq⟩ := smooth_derivative hsmooth hd
  exact ⟨u, hu, fun m => ⟨by rw [heq m]; exact hd m, heq m⟩⟩

end QG.Scalar.Geometry.EinsteinFlow
