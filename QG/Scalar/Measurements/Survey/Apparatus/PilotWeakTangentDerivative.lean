import QG.Scalar.Measurements.Survey.Apparatus.PilotSingletonTangent
import QG.Scalar.Fields.Operators.InfraredGenerator
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Differentiate a fixed smooth test against the actual flight of arbitrary
physical amplitudes by applying the Hamiltonian generator to the test. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet DifferenceProof
  QG.Canonical.BH.RegularFlow
open private initial_amplitude from QG.Scalar.Geometry.Flow.EinsteinTransport
open private ampCore_dense_sequence from QG.Scalar.Geometry.Flow.CoreTangent
open private boundedReal_dist from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem physicalVelocity_continuousOn {c : Constants} {J : Set ℝ} {g : ℝ → Amp}
    (hg : ∀ t ∈ J, X 2 (g t))
    (hc : ContinuousOn (fun t => coordinates 2 (g t)) J) :
    ContinuousOn (fun t => ampLp (toAmp c (vectorField (g t)))) J := by
  let V (t : ℝ) := toAmp c (vectorField (g t))
  let G (t : ℝ) := QG.Scalar.Fields.infraredGenerator c (coordinates 2 (g t))
  let B := Real.sqrt (Fintype.card Component)
  have hA (t : ℝ) (ht : t ∈ J) := (QG.Scalar.Fields.infraredGenerator_apply (c := c) (hg t ht)).1
  have hG (t : ℝ) (ht : t ∈ J) : coordinates 0 (V t) = G t :=
    (QG.Scalar.Fields.infraredGenerator_apply (c := c) (hg t ht)).2
  have hC : ContinuousOn G J :=
    (QG.Scalar.Fields.infraredGenerator c).continuous.comp_continuousOn hc
  have hDist (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) :
      dist (ampLp (V s)) (ampLp (V t)) ≤ B * dist (G s) (G t) := by
    have hx (u : ℝ) (hu : u ∈ J) : X 0 (V u) := by
      have he : xWeight 0 (V u) = V u := by
        funext k
        simp [xWeight, weightedAmp]
      change Amplitude (xWeight 0 (V u))
      rw [he]
      exact hA u hu
    have hsX := hx s hs
    have htX := hx t ht
    rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (hA s hs) (hA t ht),
      ampLp_norm (amplitude_sub (hA s hs) (hA t ht)),
      ← xNorm_zero_eq_normAmp, ← hG s hs, ← hG t ht, ← coordinates_sub hsX htX]
    exact xNorm_le_coordinates (x_sub hsX htX)
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hgLim := tendsto_iff_dist_tendsto_zero.mp (hC t ht).tendsto
  have hh : Tendsto (fun s => B * dist (G s) (G t)) (𝓝[J] t) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul hgLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin (s := J) (a := t)] with s hs
  exact hDist s t hs ht

private theorem pairIm_dist_le {q : RealFrameAmbient} {a b : RealFrameAmbient} :
    dist (⟪q, a⟫_ℂ).im (⟪q, b⟫_ℂ).im ≤ ‖q‖ * dist a b := by
  rw [Real.dist_eq, ← Complex.sub_im, ← inner_sub_right, dist_eq_norm]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

/-- A smooth test has a continuous weak derivative against a strong
amplitude flight even when the flight input lies outside the smooth core.
Both the test velocity and the propagated input use the same Einstein flow. -/
theorem matchedEinstein_test_derivative {c : Constants} {F : EinsteinFlow c}
    {K T l r B : ℝ} {x q : Amp} (I : F.TangentInterval K x T)
    (hl : -T ≤ l) (hr : r ≤ T) (hq : AmpCore c q)
    (R : ℝ → Tangent) (hB : 1 ≤ B)
    (bounded : ∀ t ∈ Icc l r, ∀ a, Amplitude a → normAmp ((R t).direct a) ≤ B * normAmp a)
    (matched : ∀ t ∈ Icc l r, ∀ v, AmpCore c v →
      (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent x v t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc l r))
    {a : Amp} (ha : Amplitude a) :
    let Q := fun t => toAmp c (vectorField (F.gradient.linearization (F.flow x t) q))
    let v := fun t => (R t).direct a
    ContDiffOn ℝ 1 (fun t => (pairAmp (toAmp c q) (v t)).im) (Ioo l r) ∧
      ∀ t ∈ Ioo l r, HasDerivAt (fun s => (pairAmp (toAmp c q) (v s)).im)
        (-(pairAmp (Q t) (v t)).im) t := by
  dsimp only
  let J := Icc l r
  let U := Ioo l r
  let p (t : ℝ) := F.gradient.linearization (F.flow x t) q
  let Q (t : ℝ) := ampLp (toAmp c (vectorField (p t)))
  have hJ : J ⊆ Icc (-T) T := Icc_subset_Icc hl hr
  have hy (t : ℝ) (ht : t ∈ J) :
      inBall F.gradient.radius (F.flow x t) ∧ SmoothEnergy (F.flow x t) := by
    obtain ⟨h, hs, _⟩ := I.solved.2 t (hJ ht)
    exact ⟨⟨h.1, h.2.trans_le F.subset⟩, hs⟩
  have hp (t : ℝ) (ht : t ∈ J) : X 2 (p t) :=
    F.gradient.linearization_smoothEnergy (hy t ht).1 (hy t ht).2 hq.1 2
  have hQ (t : ℝ) (ht : t ∈ J) : Amplitude (toAmp c (vectorField (p t))) :=
    amplitude_velocity c (hp t ht)
  have hyC (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ F.flow x) J :=
    contDiffOn_zero.mpr fun t ht =>
      (solves_coordinates_hasDerivAt I.solved m t (hJ ht)).continuousAt.continuousWithinAt
  have hQC : ContinuousOn Q J :=
    physicalVelocity_continuousOn hp
      (F.gradient.contDiffOn_linearization hy (fun _ _ => hq.1) hyC
        (fun _ => contDiffOn_const) 2).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hQC.norm
  let M₀ := max 0 M
  have hM₀ (t : ℝ) (ht : t ∈ J) : ‖Q t‖ ≤ M₀ :=
    (hM ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  obtain ⟨w, hw, hLim⟩ := ampCore_dense_sequence (c := c) ha
  have hConv : Tendsto (fun n => ampLp (toAmp c (w n))) atTop (𝓝 (ampLp a)) :=
    (ampLp_tendsto (fun n => (hw n).2) ha).mpr hLim.2.2
  let V (a : Amp) (t : ℝ) := ampLp ((R t).direct a)
  have hDist (n : ℕ) (t : ℝ) (ht : t ∈ J) :
      dist (V (toAmp c (w n)) t) (V a t) ≤ B * dist (ampLp (toAmp c (w n))) (ampLp a) :=
    boundedReal_dist (R t).continuous.1 (bounded t ht) (hw n).2 ha
  let u (a : Amp) (t : ℝ) := (⟪ampLp (toAmp c q), V a t⟫_ℂ).im
  let d (a : Amp) (t : ℝ) := -(⟪Q t, V a t⟫_ℂ).im
  have hCore (n : ℕ) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (u (toAmp c (w n))) (d (toAmp c (w n)) t) t := by
    let v := F.tangent x (w n)
    let g := F.gradient.linearization (F.flow x t) (v t)
    have htJ := Ioo_subset_Icc_self ht
    have htT : t ∈ Ioo (-T) T := ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩
    have htA := (abs_lt.mpr htT).le
    have hEq := I.equation (w n) (hw n).1
    obtain ⟨hv, _, hd⟩ := F.gradient.tangent_amplitude F.subset I.solved hEq
      (initial_amplitude I (hw n))
    have hvG : Amplitude (toAmp c (vectorField g)) :=
      amplitude_velocity c (F.gradient.linearization_X (F.flow x t) (v t))
    have hs := F.gradient.symmetric (hy t htJ).1 (hq.1 2) ((hEq t htA).1 2)
    have hDeriv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.inner ℂ (hasDerivAt_const t (ampLp (toAmp c q))) (hd t htT))
    rw [Complex.imCLM_apply, inner_zero_left, add_zero, ampLp_inner hq.2 hvG,
      toAmp_pair_vectorField_im, ← hs, ← toAmp_vectorField_pair_im,
      ← ampLp_inner (hQ t htJ) (hv t htA)] at hDeriv
    have hEff : V (toAmp c (w n)) t = ampLp (toAmp c (v t)) :=
      ampLp_congr (mapValid (R t).continuous.1 (hw n).2) (hv t htA) (matched t htJ _ (hw n))
    change HasDerivAt _ (-(⟪Q t, V (toAmp c (w n)) t⟫_ℂ).im) t
    rw [hEff]
    refine hDeriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hsJ := Ioo_subset_Icc_self hs
    have he := ampLp_congr (mapValid (R s).continuous.1 (hw n).2)
      (hv s (abs_le.mpr (hJ hsJ))) (matched s hsJ _ (hw n))
    change (⟪ampLp (toAmp c q), ampLp ((R s).direct (toAmp c (w n)))⟫_ℂ).im =
      (⟪ampLp (toAmp c q), ampLp (toAmp c (v s))⟫_ℂ).im
    rw [he]
  have hDConv : TendstoUniformlyOn (fun n => d (toAmp c (w n))) (d a) atTop U := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hProd : 0 < (M₀ + 1) * B := mul_pos (by dsimp [M₀]; positivity) (zero_lt_one.trans_le hB)
    filter_upwards [Metric.tendsto_nhds.mp hConv (ε / ((M₀ + 1) * B)) (div_pos hε hProd)] with n hn t ht
    have htJ := Ioo_subset_Icc_self ht
    calc
      _ = dist (⟪Q t, V (toAmp c (w n)) t⟫_ℂ).im (⟪Q t, V a t⟫_ℂ).im := by
        simp only [d, dist_neg_neg, dist_comm]
      _ ≤ ‖Q t‖ * dist (V (toAmp c (w n)) t) (V a t) := pairIm_dist_le
      _ ≤ (M₀ + 1) * (B * dist (ampLp (toAmp c (w n))) (ampLp a)) :=
        mul_le_mul ((hM₀ t htJ).trans (le_add_of_nonneg_right zero_le_one))
          (hDist n t htJ) dist_nonneg (le_of_lt (by dsimp [M₀]; positivity))
      _ = ((M₀ + 1) * B) * dist (ampLp (toAmp c (w n))) (ampLp a) := by ring
      _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ hProd).mp hn
  have hUConv (t : ℝ) (ht : t ∈ U) : Tendsto (fun n => u (toAmp c (w n)) t) atTop (𝓝 (u a t)) := by
    have hd : Tendsto (fun n => dist (V (toAmp c (w n)) t) (V a t)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (.of_forall fun _ => dist_nonneg)
        (.of_forall fun n => hDist n t (Ioo_subset_Icc_self ht))
      simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul (tendsto_iff_dist_tendsto_zero.mp hConv)
    exact Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_const_nhds.inner (𝕜 := ℂ) (tendsto_iff_dist_tendsto_zero.mpr hd))
  have hDer (t : ℝ) (ht : t ∈ U) : HasDerivAt (u a) (d a t) t :=
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hDConv (.of_forall hCore) hUConv ht
  have hDCont : ContinuousOn (d a) U :=
    (Complex.continuous_im.comp_continuousOn
      (hQC.inner (strong a ha))).neg.mono Ioo_subset_Icc_self
  have hC : ContDiffOn ℝ 1 (u a) U := by
    have hUnique : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn
    rw [contDiffOn_one_iff_derivWithin hUnique]
    exact ⟨fun t ht => (hDer t ht).differentiableAt.differentiableWithinAt,
      hDCont.congr fun t ht => (hDer t ht).hasDerivWithinAt.derivWithin (hUnique t ht)⟩
  have hUeq (t : ℝ) (ht : t ∈ U) :
      u a t = (pairAmp (toAmp c q) ((R t).direct a)).im := by
    change (⟪ampLp (toAmp c q), ampLp ((R t).direct a)⟫_ℂ).im = _
    rw [ampLp_inner hq.2 (mapValid (R t).continuous.1 ha)]
  refine ⟨hC.congr fun t ht => (hUeq t ht).symm, fun t ht => ?_⟩
  have hd := hDer t ht
  change HasDerivAt (u a) (-(⟪ampLp (toAmp c (vectorField (p t))),
    ampLp ((R t).direct a)⟫_ℂ).im) t at hd
  rw [ampLp_inner (hQ t (Ioo_subset_Icc_self ht)) (mapValid (R t).continuous.1 ha)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (hUeq s hs).symm

end QG.Scalar.Laboratory.NativePilotAdmission
