import QG.Scalar.Fields.Slices.SlicePhaseIntegral

/-! The primitive of the backwards-transported forcing solves the
inhomogeneous reduced Hamiltonian equation after forward propagation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet QG.Scalar.Fields

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2600000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T : ℝ}

/-- Construction in every energy order from the same signed primitive.
The reference slice may be any date in the common tangent window. -/
theorem forced_tangent_of_primitive (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    {x : Amp} (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ)
    (hT : 4 * T < F.time / δ) (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ)
    {s₀ : ℝ} (hs₀ : |s₀| < T) {b : ℝ → Amp}
    (hB : ∀ s, |s| < T → SmoothEnergy (b s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-T) T)) :
    ∃ w : ℝ → Amp, (∀ s, |s| < T → SmoothEnergy (w s)) ∧
      (∀ s, |s| < T → ∀ m, coordinates m (w s) =
        ∫ u in s₀..s, coordinates m (F.tangent (F.flow x u) (b u) (-u))) ∧
      let v := fun s => F.tangent x (w s) s
      (∀ s, |s| < T → SmoothEnergy (v s)) ∧
      v s₀ =ᵐ[volume] 0 ∧
      ∀ s, |s| < T → ∀ m, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow x s) (v s))) +
          coordinates m (b s)) s := by
  let J := Ioo (-T) T
  let H := W.interval hδ hx hb
  let k (s : ℝ) := F.tangent (F.flow x s) (b s) (-s)
  have htime : T < F.time / δ := by linarith [abs_nonneg s₀]
  have hzero : |(0 : ℝ)| ≤ T := by simpa only [abs_zero] using ((abs_nonneg s₀).trans hs₀.le)
  have hy (s : ℝ) (hs : |s| ≤ T) : SmoothEnergy (F.flow x s) :=
    (H.solved.2 s (abs_le.mp (hs.trans htime.le))).2.1
  have hk (s : ℝ) (hs : |s| < T) : SmoothEnergy (k s) :=
    ((W.at_date hδ hx hb hT hg hs.le).equation (b s) (hB s hs) (-s)
      (by rw [abs_neg]; exact hs.le.trans htime.le)).1
  have hCont (m : ℕ) : ContinuousOn (coordinates m ∘ k) J := by
    intro s hs
    have hs' : |s| < T := abs_lt.mpr hs
    let r := (T - |s|) / 2
    let L := Icc (s-r) (s+r)
    have hr : 0 < r := half_pos (sub_pos.mpr hs')
    have hL : L ⊆ J := by
      intro u hu
      have hdiff : |u - s| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      apply abs_lt.mp
      calc
        |u| = |(u-s) + s| := by rw [sub_add_cancel]
        _ ≤ |u-s| + |s| := abs_add_le _ _
        _ < T := by dsimp only [r] at hdiff; linarith
    have hK : ContinuousOn (coordinates m ∘ k) L := by
      refine W.continuous (x := F.flow x) (v := b) (t := fun u => -u) hδ isCompact_Icc
        ?_ ?_ (fun j => (hc j).mono hL) continuous_neg.continuousOn m
      · intro u hu
        have hu' := abs_lt.mpr (hL hu)
        exact ⟨hy u hu'.le, hB u hu', hg u hu'.le, by rw [abs_neg]; exact hu'.le.trans htime.le⟩
      · intro j u hu
        exact (solves_coordinates_hasDerivAt H.solved j u
          (abs_le.mp ((abs_lt.mpr (hL hu)).le.trans htime.le))).continuousAt.continuousWithinAt
    have hN : L ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    exact ((hK s (mem_of_mem_nhds hN)).continuousAt hN).continuousWithinAt
  have hseg (s : ℝ) (hs : |s| < T) : uIcc s₀ s ⊆ J :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp hs₀) (abs_lt.mp hs)
  have hExists (s : ℝ) : ∃ w : Amp, |s| < T → SmoothEnergy w ∧
      ∀ m, coordinates m w = ∫ u in s₀..s, coordinates m (k u) := by
    by_cases hs : |s| < T
    · obtain ⟨w,hw,hi⟩ := smooth_phase_integral (f := k)
        (fun u hu => hk u (abs_lt.mpr (hseg s hs hu))) (fun m => (hCont m).mono (hseg s hs))
      exact ⟨w, fun _ => ⟨hw,hi⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose w hw using hExists
  have hwD (s : ℝ) (hs : |s| < T) (m : ℕ) :
      HasDerivAt (coordinates m ∘ w) (coordinates m (k s)) s := by
    have hN : J ∈ 𝓝 s := isOpen_Ioo.mem_nhds (abs_lt.mp hs)
    have hF := intervalIntegral.integral_hasDerivAt_right
      ((hCont m).mono (hseg s hs)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hCont m) s (abs_lt.mp hs))
      ((hCont m s (abs_lt.mp hs)).continuousAt hN)
    apply hF.congr_of_eventuallyEq
    filter_upwards [hN] with u hu
    exact (hw u (abs_lt.mpr hu)).2 m
  let v (s : ℝ) := F.tangent x (w s) s
  have hv (s : ℝ) (hs : |s| < T) : SmoothEnergy (v s) :=
    (H.equation (w s) (hw s hs).1 s (hs.le.trans htime.le)).1
  have hw₀ : w s₀ =ᵐ[volume] 0 := by
    apply SmallBranch.ae_eq_of_coordinates_eq ((hw s₀ hs₀).1 0) (x_zero 0)
    rw [(hw s₀ hs₀).2 0, intervalIntegral.integral_same, coordinates_zero]
  have tangent_zero (s : ℝ) (hs : |s| ≤ T) : F.tangent x 0 s =ᵐ[volume] 0 := by
    have hz := H.apply_smul (hs.trans htime.le) hx 0
    simpa only [zero_smul] using hz
  have hv₀ : v s₀ =ᵐ[volume] 0 :=
    (H.input_congr (hs₀.le.trans htime.le) (hw s₀ hs₀).1 x_zero hw₀).trans
      (tangent_zero _ hs₀.le)
  refine ⟨w, fun s hs => (hw s hs).1, fun s hs => (hw s hs).2, hv, hv₀, ?_⟩
  intro s hs m
  let a (h : ℝ) := w (s + h) - w s
  let f (h : ℝ) := v (s + h) - F.tangent x (w s) (s + h)
  let r := (T - |s|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hs)
  have hJ₀ : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hnear (h : ℝ) (hh : h ∈ Icc (-r) r) : |s + h| < T := by
    apply (abs_add_le _ _).trans_lt
    have hh' : |h| ≤ r := abs_le.mpr hh
    dsimp only [r] at hh'
    linarith
  have ha (h : ℝ) (hh : h ∈ Icc (-r) r) : SmoothEnergy (a h) :=
    fun j => x_sub ((hw _ (hnear h hh)).1 j) ((hw s hs).1 j)
  have haD (j : ℕ) : HasDerivAt (fun h => coordinates j (a h) - coordinates j 0)
      (coordinates j (k s)) 0 := by
    have hline := (hasDerivAt_id' (0 : ℝ)).const_add s
    have hD := ((hwD s hs j).scomp_of_eq (0 : ℝ) hline (add_zero s).symm).sub_const
      (coordinates j (w s))
    simp only [Function.comp_apply, one_smul] at hD
    apply hD.congr_of_eventuallyEq
    filter_upwards [hJ₀] with h hh
    dsimp only [a, Function.comp_apply]
    rw [coordinates_sub ((hw _ (hnear h hh)).1 j) ((hw s hs).1 j), coordinates_zero, sub_zero]
  have hprop (j : ℕ) : HasDerivAt (coordinates j ∘ f)
      (coordinates j (F.tangent x (k s) (s + 0))) 0 := by
    refine W.propagated_slope (x := fun _ => x) (a := a) (b := fun _ => 0) (t := fun h => s+h)
      (f := f) hδ hr (fun h hh => ⟨hx, ha h hh, x_zero, hb, (hnear h hh).trans htime⟩)
      (fun _ => continuousOn_const) (continuous_const.add continuous_id).continuousOn
      ?_ (hk s hs) haD ?_ ?_ j
    · intro j h hh
      have hq : ContinuousAt (fun u : ℝ => coordinates j (w (s + u)) - coordinates j (w s)) h :=
        ((hwD _ (hnear h hh) j).continuousAt.comp
          (continuousAt_const.add continuousAt_id)).sub continuousAt_const
      apply hq.continuousWithinAt.congr
      · intro u hu
        dsimp only [a, Function.comp_apply]
        rw [coordinates_sub ((hw _ (hnear u hu)).1 j) ((hw s hs).1 j), coordinates_zero, sub_zero]
      · dsimp only [a, Function.comp_apply]
        rw [coordinates_sub ((hw _ (hnear h hh)).1 j) ((hw s hs).1 j), coordinates_zero, sub_zero]
    · simp [a]
    · intro h hh
      exact ⟨(H.apply_sub ((hnear h hh).trans htime) ((hw _ (hnear h hh)).1) ((hw s hs).1)).symm,
        by simpa only [f, v, add_zero, sub_self] using (tangent_zero _ (hnear h hh).le).symm⟩
  have hreturns : F.tangent x (k s) s =ᵐ[volume] b s := by
    have hs' := hs.le.trans htime.le
    have hsI := W.at_date hδ hx hb hT hg hs.le
    have h0I := W.at_date hδ hx hb hT hg hzero
    have ha := W.triangle hδ hx hb hT hg hs.le hzero hs.le (hB s hs)
    have hi := hsI.initial (b s) (hB s hs)
    have hcongr := H.compose h0I (a := 0) (b := s)
      (by simpa only [abs_zero, zero_add] using hs') hs' EventuallyEq.rfl (hk s hs)
      (H.initial _ (hk s hs)) (hk s hs)
    rw [zero_add] at hcongr
    rw [sub_self, zero_sub, sub_zero] at ha
    exact (hcongr.trans ha.symm).trans hi
  have hretCoord : coordinates m (F.tangent x (k s) s) = coordinates m (b s) :=
    SmallBranch.coordinates_congr ((H.equation _ (hk s hs) _ (hs.le.trans htime.le)).1 m)
      (hB s hs m) hreturns
  have hfD := hprop m
  rw [add_zero, hretCoord] at hfD
  have hl := (hasDerivAt_id' s).sub_const s
  have he : HasDerivAt ((coordinates m ∘ f) ∘ fun u : ℝ => u - s) (coordinates m (b s)) s := by
    simpa only [one_smul] using hfD.scomp_of_eq s hl (sub_self s).symm
  have hvD := (H.equation (w s) (hw s hs).1 s (hs.le.trans htime.le)).2 m
  apply (hvD.add he).congr_of_eventuallyEq
  have hN : J ∈ 𝓝 s := isOpen_Ioo.mem_nhds (abs_lt.mp hs)
  filter_upwards [hN] with u hu
  have hu' := abs_lt.mpr hu
  have ht := hu'.le.trans htime.le
  symm
  change coordinates m (F.tangent x (w s) u) + coordinates m
    (v (s + (u-s)) - F.tangent x (w s) (s+(u-s))) = coordinates m (v u)
  rw [show s+(u-s) = u by ring, coordinates_sub (hv u hu' m) ((H.equation _ (hw s hs).1 _ ht).1 m)]
  abel

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
