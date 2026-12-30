import QG.Scalar.Geometry.Flow.AmplitudeDerivative
import QG.Scalar.Geometry.Flow.TangentEquation

/-! The linearized Hamiltonian equation in physical amplitude coordinates. -/

noncomputable section
open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

private theorem toAmp_sub_eq (c : Constants) (u v : Amp) :
    toAmp c (u - v) = toAmp c u - toAmp c v := by
  funext k
  exact smul_sub _ _ _

private theorem toAmp_smul_eq (c : Constants) (a : ℝ) (u : Amp) :
    toAmp c (a • u) = a • toAmp c u := by
  funext k
  change ((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) • (a • u k) = a • (((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) • u k)
  exact smul_comm _ _ (u k)

private theorem vectorField_sub_eq (u v : Amp) :
    vectorField (u - v) = vectorField u - vectorField v := by
  funext k i
  simp only [vectorField, Pi.sub_apply, mul_sub]

private theorem ampLp_real_smul (a : ℝ) {u : Amp} (hu : Amplitude u) :
    ampLp (a • u) = a • ampLp u := by
  have he : a • u = (a : ℂ) • u := by
    funext k i
    simp [Complex.real_smul]
  rw [he, ampLp_smul _ hu]
  rfl

private theorem amplitude_hasDerivAt (c : Constants) {a b t : ℝ} {v g : ℝ → Amp}
    (ht : t ∈ Ioo a b)
    (hv : ∀ s ∈ Icc a b, X 0 (v s))
    (hg : ∀ s ∈ Icc a b, X 2 (g s))
    (hd : ∀ s ∈ Icc a b, HasDerivAt (coordinates 0 ∘ v)
      (coordinates 0 (vectorField (g s))) s)
    (hc : ContinuousOn (coordinates 2 ∘ g) (Icc a b))
    (ha : ∀ s ∈ Icc a b, Amplitude (toAmp c (v s))) :
    HasDerivAt (fun s => ampLp (toAmp c (v s)))
      (ampLp (toAmp c (vectorField (g t)))) t := by
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  let u := vectorField (g t)
  have hu : X 0 u := vectorField_X0 (hg t ht')
  have huA : Amplitude (toAmp c u) := amplitude_velocity c (hg t ht')
  let C := Real.sqrt (Fintype.card Component)
  let K := C * ((Real.sqrt c.hbar)⁻¹ * C)
  have hK : 0 ≤ K := by dsimp [K, C]; positivity
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hslab : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b ∧
      ‖coordinates 2 (g s) - coordinates 2 (g t)‖ < η := by
    have hclose := (hc.continuousAt hslab).eventually_mem (Metric.ball_mem_nhds _ hη)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, hclose] with s hs hd
    exact ⟨hs, by simpa only [Function.comp_apply, Metric.mem_ball, dist_eq_norm] using hd⟩
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let l := t - δ / 2
  let r := t + δ / 2
  have hlr (s : ℝ) (hs : s ∈ Icc l r) : s ∈ Ioo a b ∧
      ‖coordinates 2 (g s) - coordinates 2 (g t)‖ < η := hlocal s (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    change t - δ / 2 ≤ s ∧ s ≤ t + δ / 2 at hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hlt : l < t := by dsimp [l]; linarith
  have htr : t < r := by dsimp [r]; linarith
  let w (s : ℝ) := v s - (s - t) • u
  have hinc := amplitude_of_velocity_bound c (a := l) (b := r) (f := w)
    (g := fun s => g s - g t) (M := C * η)
    (fun s hs => x_sub (hv s (Ioo_subset_Icc_self (hlr s hs).1)) (x_smul (s - t) hu)) ?_ ?_
  · filter_upwards [Icc_mem_nhds hlt htr] with s hs
    have hs' := Ioo_subset_Icc_self (hlr s hs).1
    obtain ⟨hA, hB⟩ := hinc s t hs ⟨hlt.le, htr.le⟩
    have hstep : toAmp c (w s - w t) =
        toAmp c (v s - v t) - (s - t) • toAmp c u := by
      have he : w s - w t = (v s - v t) - (s - t) • u := by
        simp only [w, sub_self, zero_smul, sub_zero]
        abel
      rw [he, toAmp_sub_eq, toAmp_smul_eq]
    have huScale : Amplitude ((s - t) • toAmp c u) := by
      change Amplitude (((s - t : ℝ) : ℂ) • toAmp c u)
      exact amplitude_smul _ huA
    have hsub : Amplitude (toAmp c (v s - v t)) := by
      rw [toAmp_sub_eq]
      exact amplitude_sub (ha s hs') (ha t ht')
    rw [← ampLp_norm hA, hstep, ampLp_sub hsub huScale, ampLp_real_smul _ huA,
      toAmp_sub_eq, ampLp_sub (ha s hs') (ha t ht')] at hB
    rw [Real.norm_eq_abs]
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc
      C * ((Real.sqrt c.hbar)⁻¹ * (C * η)) = K * η := by dsimp only [K]; ring
      _ ≤ (K + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  · intro s hs
    have hs' := hlr s hs
    have hX := x_sub (hg s (Ioo_subset_Icc_self hs'.1)) (hg t ht')
    refine ⟨hX, (xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    rw [coordinates_sub (hg s (Ioo_subset_Icc_self hs'.1)) (hg t ht')]
    exact hs'.2.le
  · intro s hs
    have hu' (z : ℝ) : HasDerivAt (fun q : ℝ => (q - t) • coordinates 0 u) (coordinates 0 u) z := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id z).sub_const t).smul_const (coordinates 0 u)
    have hs' := Ioo_subset_Icc_self (hlr s hs).1
    have he := (hd s hs').sub (hu' s)
    rw [← coordinates_sub (vectorField_X0 (hg s hs')) hu, ← vectorField_sub_eq] at he
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (hlr s hs).1.1 (hlr s hs).1.2] with q hq
    change coordinates 0 (v q - (q - t) • u) = coordinates 0 (v q) - (q - t) • coordinates 0 u
    rw [coordinates_sub (hv q hq) (x_smul (q - t) hu), coordinates_smul _ hu]

private theorem amplitude_continuousOn (c : Constants) {T : ℝ} {v g : ℝ → Amp}
    (hv : ∀ s ∈ Icc (-T) T, X 0 (v s))
    (hg : ∀ s ∈ Icc (-T) T, X 2 (g s))
    (hd : ∀ s ∈ Icc (-T) T, HasDerivAt (coordinates 0 ∘ v)
      (coordinates 0 (vectorField (g s))) s)
    (hc : ContinuousOn (coordinates 2 ∘ g) (Icc (-T) T))
    (h0 : Amplitude (toAmp c (v 0))) :
    (∀ s ∈ Icc (-T) T, Amplitude (toAmp c (v s))) ∧
      ContinuousOn (fun s => ampLp (toAmp c (v s))) (Icc (-T) T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.norm
  let C := Real.sqrt (Fintype.card Component)
  have hinc (s t : ℝ) (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) :
      Amplitude (toAmp c (v s - v t)) ∧ normAmp (toAmp c (v s - v t)) ≤
        C * ((Real.sqrt c.hbar)⁻¹ * (C * M)) * |s - t| :=
    amplitude_of_velocity_bound c (f := v) (g := g) (M := C * M) hv
      (fun s hs => ⟨hg s hs, (xNorm_le_coordinates (hg s hs)).trans
        (mul_le_mul_of_nonneg_left (hM ⟨s, hs, rfl⟩) (Real.sqrt_nonneg _))⟩) hd s t hs ht
  have ha (s : ℝ) (hs : s ∈ Icc (-T) T) : Amplitude (toAmp c (v s)) := by
    have hT := (abs_nonneg s).trans (abs_le.mpr hs)
    have hs0 : (0 : ℝ) ∈ Icc (-T) T := abs_le.mp (by simpa only [abs_zero] using hT)
    have hsum := amplitude_add (hinc s 0 hs hs0).1 h0
    rwa [toAmp_sub_eq, sub_add_cancel] at hsum
  refine ⟨ha, ?_⟩
  let K := C * ((Real.sqrt c.hbar)⁻¹ * (C * M))
  let K₀ : ℝ≥0 := ⟨max 0 K, le_max_left _ _⟩
  have hLip : LipschitzOnWith K₀ (fun s => ampLp (toAmp c (v s))) (Icc (-T) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (ampLp (toAmp c (v s))) (ampLp (toAmp c (v t))) ≤ max 0 K * dist s t
    rw [dist_eq_norm, ← ampLp_sub (ha s hs) (ha t ht), ← toAmp_sub_eq,
      ampLp_norm (hinc s t hs ht).1, Real.dist_eq]
    exact (hinc s t hs ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  exact hLip.continuousOn

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c}

/-- A smooth tangent with square-integrable initial physical amplitude remains
an L² amplitude on the closed slab and satisfies the amplitude evolution
equation at interior times. -/
theorem tangent_amplitude (G : PhaseGradient B) {r T : ℝ} {x : Amp} {y v : ℝ → Amp}
    (hr : r ≤ G.radius) (hy : solves r G.grad x y T) (hv : G.Tangent y v T)
    (h0 : Amplitude (toAmp c (v 0))) :
    (∀ t, |t| ≤ T → Amplitude (toAmp c (v t))) ∧
      ContinuousOn (fun t => ampLp (toAmp c (v t))) (Icc (-T) T) ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => ampLp (toAmp c (v s)))
        (ampLp (toAmp c (vectorField (G.linearization (y t) (v t))))) t := by
  let g (s : ℝ) := G.linearization (y s) (v s)
  have hyB (s : ℝ) (hs : s ∈ Icc (-T) T) : inBall G.radius (y s) ∧ SmoothEnergy (y s) :=
    ⟨⟨(hy.2 s hs).1.1, (hy.2 s hs).1.2.trans_le hr⟩, (hy.2 s hs).2.1⟩
  have hvS (s : ℝ) (hs : s ∈ Icc (-T) T) : SmoothEnergy (v s) := (hv s (abs_le.mpr hs)).1
  have hg (s : ℝ) (hs : s ∈ Icc (-T) T) : X 2 (g s) :=
    G.linearization_smoothEnergy (hyB s hs).1 (hyB s hs).2 (hvS s hs) 2
  have hd (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivAt (coordinates 0 ∘ v)
      (coordinates 0 (vectorField (g s))) s := (hv s (abs_le.mpr hs)).2 0
  have hyD (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ y) (Icc (-T) T) :=
    contDiffOn_zero.mpr fun s hs =>
      (solves_coordinates_hasDerivAt hy m s hs).continuousAt.continuousWithinAt
  have hvD (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ v) (Icc (-T) T) :=
    contDiffOn_zero.mpr fun s hs => ((hv s (abs_le.mpr hs)).2 m).continuousAt.continuousWithinAt
  have hc : ContinuousOn (coordinates 2 ∘ g) (Icc (-T) T) :=
    (G.contDiffOn_linearization (y := y) (v := v) hyB hvS hyD hvD 2).continuousOn
  obtain ⟨ha, hcont⟩ := amplitude_continuousOn c (v := v) (g := g)
    (fun s hs => hvS s hs 0) hg hd hc h0
  exact ⟨fun s hs => ha s (abs_le.mp hs), hcont,
    fun s hs => amplitude_hasDerivAt c (v := v) (g := g) hs (fun z hz => hvS z hz 0) hg hd hc ha⟩

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
