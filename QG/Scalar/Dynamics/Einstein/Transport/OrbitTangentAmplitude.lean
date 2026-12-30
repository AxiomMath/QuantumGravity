import QG.Scalar.Geometry.Flow.TangentAmplitude

/-! Joint continuity of the physical amplitude along a family with common initial data. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private toAmp_sub_eq vectorField_sub_eq amplitude_continuousOn
  from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

/-- The physical amplitudes vary jointly continuously on a compact parameter
set and a common closed time slab when the coordinate ODE has a jointly
continuous order-two gradient and the initial data agree almost everywhere. -/
theorem orbit_tangent_amplitude {P : Type*} [PseudoMetricSpace P] (c : Constants)
    {S : Set P} (hS : IsCompact S) {T : ℝ} (hT : 0 ≤ T)
    {v : Amp} {f g : P → ℝ → Amp}
    (h0 : ∀ p ∈ S, f p 0 =ᵐ[volume] v)
    (hf : ∀ p ∈ S, ∀ t ∈ Icc (-T) T, X 0 (f p t) ∧ Amplitude (toAmp c (f p t)))
    (hg : ∀ p ∈ S, ∀ t ∈ Icc (-T) T, X 2 (g p t))
    (hd : ∀ p ∈ S, ∀ t ∈ Icc (-T) T, HasDerivAt (coordinates 0 ∘ f p)
      (coordinates 0 (vectorField (g p t))) t)
    (hc : ContinuousOn (fun z : P × ℝ => coordinates 2 (g z.1 z.2)) (S ×ˢ Icc (-T) T)) :
    ContinuousOn (fun z : P × ℝ => ampLp (toAmp c (f z.1 z.2))) (S ×ˢ Icc (-T) T) := by
  let C := Real.sqrt (Fintype.card Component)
  let K := C * ((Real.sqrt c.hbar)⁻¹ * C) * T
  have hK : 0 ≤ K := by dsimp [K, C]; positivity
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hUniform := Metric.uniformContinuousOn_iff.mp
    ((hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hc)
  apply Metric.continuousOn_iff.mpr
  rintro ⟨q, t⟩ hqt ε hε
  let η := (ε / 2) / (K + 1)
  have hK1 : 0 < K + 1 := by positivity
  have hη : 0 < η := div_pos (half_pos hε) hK1
  obtain ⟨δ, hδ, hclose⟩ := hUniform η hη
  have hq : q ∈ S := hqt.1
  have ht : t ∈ Icc (-T) T := hqt.2
  have htimeGradient : ContinuousOn (coordinates 2 ∘ g q) (Icc (-T) T) :=
    hc.comp' (f := fun u : ℝ => (q, u)) (Continuous.prodMk_right q).continuousOn
      (fun _ hs => ⟨hq, hs⟩)
  have htime := (amplitude_continuousOn c
    (fun s hs => (hf q hq s hs).1) (hg q hq) (hd q hq) htimeGradient
    (hf q hq 0 hzero).2).2
  obtain ⟨ρ, hρ, htimeClose⟩ := Metric.continuousOn_iff.mp htime t ht (ε / 2) (half_pos hε)
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  rintro ⟨p, s⟩ hps hdist
  have hp : p ∈ S := hps.1
  have hs : s ∈ Icc (-T) T := hps.2
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hpq : dist p q < δ := hdist.1.trans_le (min_le_left _ _)
  have hst : dist s t < ρ := hdist.2.trans_le (min_le_right _ _)
  let w (u : ℝ) := f p u - f q u
  let b (u : ℝ) := g p u - g q u
  have hb (u : ℝ) (hu : u ∈ Icc (-T) T) : X 2 (b u) ∧ xNorm 2 (b u) ≤ C * η := by
    have hX := x_sub (hg p hp u hu) (hg q hq u hu)
    have hcoords := hclose (p, u) ⟨hp, hu⟩ (q, u) ⟨hq, hu⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hpq)
    refine ⟨hX, (xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))⟩
    rw [coordinates_sub (hg p hp u hu) (hg q hq u hu)]
    simpa only [dist_eq_norm] using hcoords.le
  have hw (u : ℝ) (hu : u ∈ Icc (-T) T) :
      HasDerivWithinAt (coordinates 0 ∘ w) (coordinates 0 (vectorField (b u))) (Icc (-T) T) u := by
    have hdiff := (hd p hp u hu).sub (hd q hq u hu)
    rw [← coordinates_sub (vectorField_X0 (hg p hp u hu)) (vectorField_X0 (hg q hq u hu)),
      ← vectorField_sub_eq] at hdiff
    refine hdiff.hasDerivWithinAt.congr_of_mem (fun r hr => ?_) hu
    exact coordinates_sub (hf p hp r hr).1 (hf q hq r hr).1
  obtain ⟨hStepValid, hStep⟩ := amplitude_of_velocity_bound_within c
    (f := w) (g := b) (fun u hu => x_sub (hf p hp u hu).1 (hf q hq u hu).1) hb hw s 0 hs hzero
  have hStepEq : toAmp c (w s - w 0) =ᵐ[volume] toAmp c (w s) := by
    filter_upwards [(h0 p hp).trans (h0 q hq).symm] with k hk
    simp only [toAmp, weightedAmp, w, Pi.sub_apply, hk, sub_self, sub_zero]
  have hpValid := (hf p hp s hs).2
  have hqValid := (hf q hq s hs).2
  have hwValid : Amplitude (toAmp c (w s)) := by
    dsimp only [w]
    rw [toAmp_sub_eq]
    exact amplitude_sub hpValid hqValid
  rw [sub_zero, ← ampLp_norm hStepValid, ampLp_congr hStepValid hwValid hStepEq] at hStep
  dsimp only [w] at hStep
  rw [toAmp_sub_eq, ampLp_sub hpValid hqValid, ← dist_eq_norm] at hStep
  have hparameter : dist (ampLp (toAmp c (f p s))) (ampLp (toAmp c (f q s))) < ε / 2 := by
    calc
      _ ≤ C * ((Real.sqrt c.hbar)⁻¹ * (C * η)) * |s| := hStep
      _ ≤ C * ((Real.sqrt c.hbar)⁻¹ * (C * η)) * T :=
        mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by dsimp [C]; positivity)
      _ = K * η := by dsimp only [K]; ring
      _ < (K + 1) * η := mul_lt_mul_of_pos_right (lt_add_one K) hη
      _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ hK1.ne'
  exact (dist_triangle _ (ampLp (toAmp c (f q s))) _).trans_lt
    ((add_lt_add hparameter (htimeClose s hs hst)).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Einstein
