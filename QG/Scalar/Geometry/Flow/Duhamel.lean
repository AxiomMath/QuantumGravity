import QG.Scalar.Geometry.Flow.TangentKernel
import QG.Scalar.Geometry.Flow.PropagatedSlope

/-! Variation of constants in the full weighted scale. Transporting to a
fixed target date cancels the homogeneous velocity at the source date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2600000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T t : ℝ} {x : Amp} {v b : ℝ → Amp}

private theorem short_wait {s : ℝ} (hT : 4 * T < F.time / δ)
    (ht : |t| ≤ T) (hs : |s| ≤ T) : |t - s| < F.time / δ := by
  apply (abs_sub _ _).trans_lt
  linarith [abs_nonneg t]

/-- The derivative with respect to the departure date consists only of
the external forcing propagated from that date. -/
theorem departure_derivative (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ) (ht : |t| < T)
    (hv : ∀ s, |s| < T → SmoothEnergy (v s))
    (hd : ∀ s, |s| < T → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow x s) (v s))) +
        coordinates m (b s)) s)
    {s : ℝ} (hs : |s| < T) (hB : SmoothEnergy (b s)) (m : ℕ) :
    HasDerivAt (fun u => coordinates m (F.tangent (F.flow x u) (v u) (t - u)))
      (coordinates m (F.tangent (F.flow x s) (b s) (t - s))) s := by
  let r := (T - |s|) / 2
  let J := Icc (-r) r
  let a (h : ℝ) := v (s + h)
  let z (h : ℝ) := F.flow x (s + h)
  let u := F.tangent (F.flow x s) (v s)
  let τ (h : ℝ) := t - (s + h)
  let f (h : ℝ) := F.tangent (z h) (a h) (τ h)
  have hr : 0 < r := half_pos (sub_pos.mpr hs)
  have hsh (h : ℝ) (hh : h ∈ J) : |s + h| < T := by
    apply (abs_add_le _ _).trans_lt
    have hhr : |h| ≤ (T - |s|) / 2 := abs_le.mpr hh
    linarith
  have hw (h : ℝ) (hh : h ∈ J) : |h| ≤ F.time / δ := by
    have hhr : |h| ≤ (T - |s|) / 2 := abs_le.mpr hh
    linarith [abs_nonneg s]
  have hZ (h : ℝ) (hh : h ∈ J) : s + h ∈ Icc (-(F.time / δ)) (F.time / δ) :=
    abs_le.mp ((hsh h hh).le.trans (by linarith [abs_nonneg s]))
  have H := W.at_date hδ hx hb hT hg hs.le
  have hU := H.equation (v s) (hv s hs)
  have hzero : |(0 : ℝ)| ≤ F.time / δ := abs_zero.le.trans (div_pos F.sizes.2.1 hδ.1).le
  have hi : u 0 =ᵐ[volume] v s := H.initial _ (hv s hs)
  have hbase := W.interval hδ hx hb
  have hshift (j : ℕ) : HasDerivAt (fun h => coordinates j (a h))
      (coordinates j (vectorField (F.gradient.linearization (F.flow x s) (v s))) +
        coordinates j (b s)) 0 := by
    have hline := (hasDerivAt_id' (0 : ℝ)).const_add s
    simpa only [Function.comp_def, one_smul] using
      (hd s hs j).scomp_of_eq (0 : ℝ) hline (add_zero s).symm
  have hlin : F.gradient.linearization (F.flow (F.flow x s) 0) (u 0) =
      F.gradient.linearization (F.flow x s) (v s) := by
    have e₁ := SmallBranch.coordinates_congr (H.solved.2 0 (abs_le.mp hzero)).1.1
      (hbase.solved.2 s (abs_le.mp (hs.le.trans (by linarith [abs_nonneg s])))).1.1 H.solved.1
    have e₂ := SmallBranch.coordinates_congr ((hU 0 hzero).1 2) (hv s hs 2) hi
    unfold PhaseGradient.linearization
    rw [e₁, e₂]
  have hdiff (j : ℕ) : HasDerivAt (fun h => coordinates j (a h) - coordinates j (u h))
      (coordinates j (b s)) 0 := by
    have he := (hU 0 hzero).2 j
    change HasDerivAt (coordinates j ∘ u)
      (coordinates j (vectorField (F.gradient.linearization (F.flow (F.flow x s) 0) (u 0)))) 0 at he
    rw [hlin] at he
    have h := (hshift j).sub he
    rw [add_sub_cancel_left] at h
    exact h
  have hd₀ : HasDerivAt (coordinates m ∘ f)
      (coordinates m (F.tangent (z 0) (b s) (τ 0))) 0 := by
    refine W.propagated_slope (x := z) (a := a) (b := u) (t := τ) hδ hr ?_ ?_ ?_ ?_
      hB hdiff ?_ ?_ m
    · intro h hh
      exact ⟨(hbase.solved.2 _ (hZ h hh)).2.1, hv _ (hsh h hh), (hU _ (hw h hh)).1,
        hg _ (hsh h hh).le, short_wait hT ht.le (hsh h hh).le⟩
    · intro j h hh
      exact ((solves_coordinates_hasDerivAt hbase.solved j _ (hZ h hh)).continuousAt.comp
        (continuousAt_const.add continuousAt_id)).continuousWithinAt
    · unfold τ
      fun_prop
    · intro j h hh
      exact (((hd _ (hsh h hh) j).continuousAt.comp (continuousAt_const.add continuousAt_id)).sub
        ((hU h (hw h hh)).2 j).continuousAt).continuousWithinAt
    · simpa only [a, add_zero] using hi.symm
    · intro h hh
      refine ⟨EventuallyEq.rfl, ?_⟩
      simpa only [f, z, a, τ, u, add_zero, add_sub_cancel_left] using
        W.triangle hδ hx hb hT hg hs.le (hsh h hh).le ht.le (hv s hs)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd₀ ⊢
  simpa only [Function.comp_apply, f, z, a, τ, zero_add, add_zero] using hd₀

/-- Duhamel's formula at every order, with the same physical amplitude
integrand for positive and negative terminal times. -/
theorem duhamel (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ) (hT : 4*T < F.time / δ)
    (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ) (ht : |t| < T)
    (hv : ∀ s, |s| < T → SmoothEnergy (v s)) (hB : ∀ s, |s| < T → SmoothEnergy (b s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-T) T))
    (hd : ∀ s, |s| < T → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow x s) (v s))) +
        coordinates m (b s)) s) (m : ℕ) :
    coordinates m (v t) = coordinates m (F.tangent x (v 0) t) +
      ∫ s in (0:ℝ)..t, coordinates m (F.tangent (F.flow x s) (b s) (t-s)) := by
  have h0 := (abs_nonneg t).trans_lt ht
  have hz : |(0 : ℝ)| < T := abs_zero.le.trans_lt h0
  have hsub : uIcc 0 t ⊆ Ioo (-T) T := ordConnected_Ioo.uIcc_subset (abs_lt.mp hz) (abs_lt.mp ht)
  have hbase := W.interval hδ hx hb
  have htime : T ≤ F.time / δ := by linarith
  have hsol (s : ℝ) (hs : s ∈ uIcc 0 t) : s ∈ Icc (-(F.time / δ)) (F.time / δ) :=
    abs_le.mp ((abs_lt.mpr (hsub hs)).le.trans htime)
  have hi : ContinuousOn (fun s => coordinates m (F.tangent (F.flow x s) (b s) (t-s))) (uIcc 0 t) := by
    refine W.continuous (x := F.flow x) (v := b) (t := fun s => t - s) hδ isCompact_uIcc
      ?_ ?_ (fun j => (hc j).mono hsub) (continuous_const.sub continuous_id).continuousOn m
    · intro s hs
      have hs' := abs_lt.mpr (hsub hs)
      exact ⟨(hbase.solved.2 s (hsol s hs)).2.1, hB s hs', hg _ hs'.le,
        (short_wait hT ht.le hs'.le).le⟩
    · exact fun j s hs => (solves_coordinates_hasDerivAt hbase.solved j s
        (hsol s hs)).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => W.departure_derivative hδ hx hb hT hg ht hv hd (abs_lt.mpr (hsub hs))
      (hB s (abs_lt.mpr (hsub hs))) m) hi.intervalIntegrable
  have H := W.at_date hδ hx hb hT hg ht.le
  have H₀ := W.at_date hδ hx hb hT hg hz.le
  have hz' := hz.le.trans htime
  have ht' := ht.le.trans htime
  have hv0 := hv 0 hz
  have eT := SmallBranch.coordinates_congr ((H.equation _ (hv t ht) 0 hz').1 m)
    (hv t ht m) (H.initial _ (hv t ht))
  have e₀ := hbase.compose H₀ (a := 0) (b := t) (by simpa only [abs_zero, zero_add] using ht')
    ht' EventuallyEq.rfl hv0 (hbase.initial _ hv0) hv0
  rw [zero_add] at e₀
  have e₁ := SmallBranch.coordinates_congr ((hbase.equation _ hv0 _ ht').1 m)
    ((H₀.equation _ hv0 _ ht').1 m) e₀
  rw [sub_self, sub_zero, eT, ← e₁] at he
  rw [he, add_sub_cancel]

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
