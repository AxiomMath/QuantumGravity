import QG.Scalar.Geometry.Flow.ScaleSlope
import QG.Scalar.Geometry.Flow.StrongVariation
import QG.Scalar.Geometry.Flow.ParameterIntegral

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

private theorem joint_first_slope {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {r T : ℝ} {A : ℝ × ℝ → V} (hr : 0 < r)
    (hA : ContDiffOn ℝ 1 A (Ioo (-r) r ×ˢ Ioo (-T) T)) :
    ∃ Q : ℝ × ℝ → V, ContinuousOn Q (Ioo (-r) r ×ˢ Ioo (-T) T) ∧
      (∀ s ∈ Ioo (-T) T, HasDerivAt (fun h => A (h, s)) (Q (0, s)) 0) ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-T) T, p.1 ≠ 0 →
        Q p = p.1⁻¹ • (A p - A (0, p.2)) := by
  let O := Ioo (-r) r ×ˢ Ioo (-T) T
  let e : ℝ × ℝ := (1, 0)
  let D (p : ℝ × ℝ) : V := fderiv ℝ A p e
  let g (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (z.2 * z.1.1, z.1.2)
  let Q (p : ℝ × ℝ) : V := ∫ t in (0 : ℝ)..1, D (g (p, t))
  have hopen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hg : ContDiff ℝ 1 g := by
    have hs : ContDiff ℝ 1 (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) := contDiff_snd
    have hp : ContDiff ℝ 1 (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := contDiff_fst
    exact (hs.mul hp.fst).prodMk hp.snd
  have hmaps : O ×ˢ Icc (0 : ℝ) 1 ⊆ g ⁻¹' O := by
    rintro ⟨⟨h, s⟩, t⟩ ⟨⟨hh, hs⟩, ht⟩
    have hn : |t * h| < r := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg h) ht.2).trans_lt (abs_lt.mpr hh)
    exact ⟨abs_lt.mp hn, hs⟩
  have hD : ContDiffOn ℝ 0 D O := by
    exact (hA.fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const
  have hQ : ContinuousOn Q O := by
    have hc : ContDiffOn ℝ 0 (D ∘ g) (g ⁻¹' O) :=
      hD.comp (hg.of_le (by simp)).contDiffOn (fun _ hz => hz)
    exact (contDiffOn_unitIntegral (n := 0) (f := D ∘ g)
      hopen (hopen.preimage hg.continuous) hmaps hc).continuousOn
  have hderiv (p : ℝ × ℝ) (hp : p ∈ O) :
      HasFDerivAt A (fderiv ℝ A p) p :=
    ((hA.differentiableOn (by simp) p hp).differentiableAt (hopen.mem_nhds hp)).hasFDerivAt
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro s hs
    have hline : HasDerivAt (fun h : ℝ => (h, s)) e 0 := by
      exact (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 s)
    have hq : Q (0, s) = D (0, s) := by
      simp [Q, g, intervalIntegral.integral_const]
    rw [hq]
    exact (hderiv (0, s) ⟨hzero, hs⟩).comp_hasDerivAt 0 hline
  · intro p hp hn
    let g' (t : ℝ) := g (p, t)
    have hg' : ContinuousOn g' (Icc 0 1) :=
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hm' : MapsTo g' (Icc 0 1) O := fun _ ht => hmaps ⟨hp, ht⟩
    have hgD : ContinuousOn (D ∘ g') (Icc 0 1) := hD.continuousOn.comp hg' hm'
    have hEq : ∫ t in (0 : ℝ)..1, p.1 • D (g (p, t)) = A p - A (0, p.2) := by
      have hf (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
          HasDerivAt (fun u : ℝ => A (g (p, u))) (p.1 • D (g (p, t))) t := by
        rw [uIcc_of_le zero_le_one] at ht
        have hline : HasDerivAt (fun u : ℝ => g (p, u)) (p.1 • e) t := by
          simpa [g, e] using
            (((hasDerivAt_id' t).mul_const p.1).prodMk (hasDerivAt_const t p.2))
        simpa only [map_smul, D, Function.comp_def] using (hderiv _ (hmaps ⟨hp, ht⟩)).comp_hasDerivAt t hline
      have hi : IntervalIntegrable (fun t : ℝ => p.1 • D (g (p, t))) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.smul hgD
      simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi
    rw [intervalIntegral.integral_smul] at hEq
    change (∫ t in (0 : ℝ)..1, D (g (p, t))) = _
    rw [← hEq, smul_smul, inv_mul_cancel₀ hn, one_smul]

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- On an open rectangle the change of the linearized velocity admits
one continuously filled secant for all weighted coordinates. -/
theorem joint_velocity_slope {r T : ℝ} {y : ℝ × ℝ → Amp} {v : ℝ → Amp}
    (hr : 0 < r)
    (hy : ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-T) T, inBall G.radius (y p) ∧ SmoothEnergy (y p))
    (hv : ∀ s ∈ Ioo (-T) T, SmoothEnergy (v s))
    (cy : ∀ m, ContDiffOn ℝ 1 (coordinates m ∘ y) (Ioo (-r) r ×ˢ Ioo (-T) T))
    (cv : ∀ m, ContinuousOn (coordinates m ∘ v) (Ioo (-T) T)) :
    ∃ b : ℝ × ℝ → Amp, (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-T) T, SmoothEnergy (b p)) ∧
      (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-r) r ×ˢ Ioo (-T) T)) ∧
      ∀ s ∈ Ioo (-T) T, let f := fun h => vectorField (G.linearization (y (h,s)) (v s));
        (∀ m, HasDerivAt (coordinates m ∘ f) (coordinates m (b (0,s))) 0) ∧
          ∀ h ∈ Ioo (-r) r, h ≠ 0 → b (h,s) = variationQuotient h (f h) (f 0) := by
  let O := Ioo (-r) r ×ˢ Ioo (-T) T
  let f (h s : ℝ) : Amp := vectorField (G.linearization (y (h, s)) (v s))
  let k (m : ℕ) := 2 + (m + 1)
  let L : Phase →L[ℝ] Phase := scaleHamiltonian ∘L scaleBase ∘L scaleBase
  let A (m : ℕ) (p : ℝ × ℝ) : Phase →L[ℝ] Phase :=
    fderiv ℝ (G.gradScale (m + 1)) (coordinates (k m) (y p))
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hfS (p : ℝ × ℝ) (hp : p ∈ O) : SmoothEnergy (f p.1 p.2) := by
    have hg := G.linearization_smoothEnergy (hy p hp).1 (hy p hp).2 (hv p.2 hp.2)
    exact fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hg (m + 1))).1)).1
  have hcoord (m : ℕ) (p : ℝ × ℝ) (hp : p ∈ O) :
      coordinates m (f p.1 p.2) = L (A m p (coordinates (k m) (v p.2))) := by
    have hg := G.linearization_smoothEnergy (hy p hp).1 (hy p hp).2 (hv p.2 hp.2)
    simp only [f, L, ContinuousLinearMap.comp_apply, A]
    rw [coordinates_vectorField (hg (m + 1)),
      ← G.linearization_coordinates_succ (m + 1) (hy p hp).1 (hy p hp).2 (hv p.2 hp.2)]
    congr 1
    simp only [Nat.add_comm 2 (m + 1)]
    rw [← coordinates_lower (hg (m + 1 + 2)), ← coordinates_lower (hg (m + 1 + 1))]
  have hA (m : ℕ) : ContDiffOn ℝ 1 (A m) O := by
    let U : Set Phase := scaleDrop (m + 1) ⁻¹' Metric.ball 0 G.radius
    have ha : AnalyticOnNhd ℝ (fderiv ℝ (G.gradScale (m + 1))) U :=
      fun z hz => (G.gradScale_analyticAt (m + 1) hz).fderiv
    let Y : ℝ × ℝ → Phase := coordinates (k m) ∘ y
    let D : Phase → Phase →L[ℝ] Phase := fderiv ℝ (G.gradScale (m + 1))
    have hd : ContDiffOn ℝ 1 D U := ha.contDiffOn_of_completeSpace
    have hY : ContDiffOn ℝ 1 Y O := cy (k m)
    have hmaps : MapsTo Y O U := by
      intro p hp
      have hy2 : scaleDrop (m + 1) (Y p) = coordinates 2 (y p) :=
        scaleDrop_coordinates (m + 1) (hy p hp).2
      have hball : scaleDrop (m + 1) (Y p) ∈ Metric.ball (0 : Phase) G.radius := by
        rw [hy2]
        exact G.coordinates_mem (hy p hp).1
      exact hball
    change ContDiffOn ℝ 1 (D ∘ Y) O
    exact hd.comp hY hmaps
  choose Q hQ hDQ hsec using fun m => joint_first_slope hr (hA m)
  let C (m : ℕ) (p : ℝ × ℝ) := L (Q m p (coordinates (k m) (v p.2)))
  have hC (m : ℕ) : ContinuousOn (C m) O := by
    have hmaps : MapsTo (Prod.snd : ℝ × ℝ → ℝ) O (Ioo (-T) T) := fun _ hp => hp.2
    have hV : ContinuousOn (fun p : ℝ × ℝ => coordinates (k m) (v p.2)) O :=
      (cv (k m)).comp continuous_snd.continuousOn hmaps
    exact L.continuous.comp_continuousOn ((hQ m).clm_apply hV)
  have hd (s : ℝ) (hs : s ∈ Ioo (-T) T) (m : ℕ) :
      HasDerivAt (fun h => coordinates m (f h s)) (C m (0, s)) 0 := by
    let M : (Phase →L[ℝ] Phase) →L[ℝ] Phase :=
      L ∘L ContinuousLinearMap.apply ℝ Phase (coordinates (k m) (v s))
    refine (M.hasFDerivAt.comp_hasDerivAt 0 (hDQ m s hs)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
    exact hcoord m (h, s) ⟨hh, hs⟩
  have hreal (s : ℝ) (hs : s ∈ Ioo (-T) T) :
      ∃ w : Amp, SmoothEnergy w ∧ ∀ m, coordinates m w = C m (0, s) := by
    apply smooth_derivative _ (hd s hs)
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
    exact hfS (h, s) ⟨hh, hs⟩
  classical
  let w (s : ℝ) := if hs : s ∈ Ioo (-T) T then (hreal s hs).choose else 0
  have hw (s : ℝ) (hs : s ∈ Ioo (-T) T) :
      SmoothEnergy (w s) ∧ ∀ m, coordinates m (w s) = C m (0, s) := by
    simpa only [w, dite_eq_left hs] using (hreal s hs).choose_spec
  let b (p : ℝ × ℝ) := filledSlope (fun h => f h p.2) (w p.2) p.1
  have hb (p : ℝ × ℝ) (hp : p ∈ O) : SmoothEnergy (b p) := by
    by_cases hn : p.1 = 0
    · simpa only [b, filledSlope, ite_eq_left hn] using (hw p.2 hp.2).1
    · intro m
      simpa only [b, filledSlope, ite_eq_right hn] using
        variationQuotient_X p.1 (hfS p hp m) (hfS (0, p.2) ⟨hzero, hp.2⟩ m)
  have hbc (m : ℕ) (p : ℝ × ℝ) (hp : p ∈ O) : coordinates m (b p) = C m p := by
    rcases p with ⟨h, s⟩
    by_cases hn : h = 0
    · subst h
      simpa only [b, filledSlope, ite_eq_left rfl] using (hw s hp.2).2 m
    · have hs₀ : (0, s) ∈ O := ⟨hzero, hp.2⟩
      simp only [b, filledSlope, ite_eq_right hn, variationQuotient]
      rw [coordinates_smul _ (x_sub (hfS (h, s) hp m) (hfS (0, s) hs₀ m)),
        coordinates_sub (hfS (h, s) hp m) (hfS (0, s) hs₀ m)]
      rw [show C m (h, s) = L (Q m (h, s) (coordinates (k m) (v s))) from rfl,
        hsec m (h, s) hp hn, hcoord m (h, s) hp, hcoord m (0, s) hs₀]
      simp only [smul_apply, sub_apply, map_smul, map_sub]
  refine ⟨b, hb, fun m => (hC m).congr (hbc m), ?_⟩
  intro s hs
  refine ⟨fun m => ?_, fun h _ hn => ?_⟩
  · rw [hbc m (0, s) ⟨hzero, hs⟩]
    exact hd s hs m
  · simp only [b, f, filledSlope, ite_eq_right hn]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
