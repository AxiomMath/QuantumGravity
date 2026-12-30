import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondOneLeg

/-! The one-leg test in the physical coordinates of the signed closing word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Canonical.InstalledSupply

variable {c : Constants} {x : Realized c}

/-- Transport the annular-count projector by the actual identification
between the cut and physical coordinates. -/
def sharpBandOnePhysical (S : Sectors x.H) {V : Set Space3} (hV : MeasurableSet V) : Op x.H :=
  ((unitaryOp x.J).comp (sharpBandOne S hV)).comp (unitaryOp x.J.symm)

private theorem sharpBandOnePhysical_apply (S : Sectors x.H) {V : Set Space3}
    (hV : MeasurableSet V) (v : x.H.E) :
    sharpBandOnePhysical (x := x) S hV (x.J v) = x.J (sharpBandOne S hV v) := by
  change x.J (sharpBandOne S hV (x.J.symm (x.J v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem sharpBandOnePhysical_project (S : Sectors x.H) {V : Set Space3}
    (hV : MeasurableSet V) : Body.project (sharpBandOnePhysical (x := x) S hV) := by
  let P := sharpBandOne S hV
  have hP := sharpBandOne_project S hV
  refine ⟨?_,?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    change (((unitaryOp x.J).comp P).comp (unitaryOp x.J.symm)).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      show (unitaryOp x.J).adjoint = unitaryOp x.J.symm from x.J.adjoint_eq_symm,
      show (unitaryOp x.J.symm).adjoint = unitaryOp x.J from x.J.symm.adjoint_eq_symm,
      hP.1.adjoint_eq]
    rfl
  · ext v
    obtain ⟨u,rfl⟩ := x.J.surjective v
    rw [mul_apply_eq_comp,sharpBandOnePhysical_apply,sharpBandOnePhysical_apply]
    exact congrArg x.J (DFunLike.congr_fun hP.2 u)

/-- For the installed second kick whose annulus misses the shear support,
one fixed physical projection has uniformly positive norm and pairing at
every duration and on every normalized incident row outside the annulus. -/
theorem sharpReturn_secondPhysicalOneLeg_high (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x) (z : Label)
    {V : Set Space3} (hV : MeasurableSet V) (hHigh : ∀ k ∈ V, lowEdge x ≤ c.length*‖k‖)
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    (hgN : 0 < normAmp (amplitude c.hbar z))
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0) :
    let rate := (L*b)^2 * (normAmp (amplitude c.hbar z))^2
    let μ := Real.exp (-rate/2) * |L*b| * normAmp (amplitude c.hbar z)
    0 < μ ∧ ∀ (t : ℝ) {v : x.H.E}, ‖v‖ = 1 →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
      let u := sharpReturnSecond w z L b t (x.J v)
      let y := sharpBandOnePhysical (x := x) S hV u
      ‖y‖ = μ ∧ ⟪y,u⟫_ℂ = ((μ^2 : ℝ) : ℂ) := by
  let g := amplitude c.hbar z
  have hg : Amplitude g := amplitude_valid c.quantum z
  obtain ⟨hμ,hpair⟩ := sharpReturn_secondOneLeg_uniform S hV hL hb hg hgN hgV
  refine ⟨hμ,fun t {v} hvN hv => ?_⟩
  let f : Amp := (L*b) • dilate L (-freeFlight t g)
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  have hfHigh : HighFieldSupport x f := hgV.mono fun k hk hl => by
    have h := hk (fun h => hl.not_ge (hHigh k h))
    funext i
    simp [f,g,dilate,freeFlight,congrFun h i]
  change ‖sharpBandOnePhysical (x := x) S hV (w.W f (x.J v))‖ = _ ∧
    ⟪sharpBandOnePhysical (x := x) S hV (w.W f (x.J v)),w.W f (x.J v)⟫_ℂ = _
  rw [high_field_action A S B hx w hf hfHigh,sharpBandOnePhysical_apply,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]
  exact hpair t hvN hv

/-- A uniform Hilbert-norm estimate on the twist defect transfers an
ordinary lower overlap to the actual signed second kick, at that same
duration and for that same incident row. -/
theorem sharpReturn_secondPhysicalOneLeg_of_twistBound
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (t : ℝ) {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {V : Set Space3} (hV : MeasurableSet V) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0)
    {v : x.H.E} (hvN : ‖v‖ = 1)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V)
    {η : ℝ}
    (hTwist : ‖A.twist S B (shift ((L*b) • dilate L (-freeFlight t (amplitude c.hbar z)))) v-v‖ ≤ η) :
    let rate := (L*b)^2 * (normAmp (amplitude c.hbar z))^2
    let μ := Real.exp (-rate/2) * |L*b| * normAmp (amplitude c.hbar z)
    let u := sharpReturnSecond w z L b t (x.J v)
    let y := sharpBandOnePhysical (x := x) S hV u
    μ - η ≤ ‖y‖ ∧ (max 0 (μ-η))^2 ≤ (⟪y,u⟫_ℂ).re := by
  let g := amplitude c.hbar z
  let f : Amp := (L*b) • dilate L (-freeFlight t g)
  let rate := (L*b)^2 * (normAmp g)^2
  let μ := Real.exp (-rate/2) * |L*b| * normAmp g
  let P := sharpBandOnePhysical (x := x) S hV
  let u := sharpReturnSecond w z L b t (x.J v)
  let u₀ := x.J (S.displacement f v)
  have hg : Amplitude g := amplitude_valid c.quantum z
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _
  obtain ⟨_,hOrd⟩ := sharpReturn_secondOneLeg_uniform S hV hL hb hg hgN hgV
  have hNorm : ‖P u₀‖ = μ := by
    change ‖sharpBandOnePhysical (x := x) S hV (x.J (S.displacement f v))‖ = μ
    rw [sharpBandOnePhysical_apply,LinearIsometryEquiv.norm_map]
    exact (hOrd t hvN hv).1
  have hErr : ‖u-u₀‖ ≤ η := by
    change ‖w.W f (x.J v) - x.J (S.displacement f v)‖ ≤ η
    rw [field_action x A S B hx w hf,A.W_apply,← map_sub,LinearIsometryEquiv.norm_map,
      ← map_sub,LinearIsometryEquiv.norm_map]
    exact hTwist
  have hP := sharpBandOnePhysical_project (x := x) S hV
  have hPair (z : x.H.E) : ⟪P z,P z⟫_ℂ = ⟪P z,z⟫_ℂ := by
    have hidem : P (P z) = P z := DFunLike.congr_fun hP.2 z
    have h := P.adjoint_inner_right (P z) z
    rwa [hP.1.adjoint_eq,hidem] at h
  have hContract (z : x.H.E) : ‖P z‖ ≤ ‖z‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (P z) z
    rw [← hPair,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),pow_two] at h
    by_cases hp : ‖P z‖ = 0
    · rw [hp]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left h (lt_of_le_of_ne (norm_nonneg _) (fun he => hp he.symm))
  have hProjectedErr : ‖P u₀-P u‖ ≤ η := by
    rw [← map_sub]
    exact (hContract (u₀-u)).trans (by rwa [norm_sub_rev])
  have hLower : μ-η ≤ ‖P u‖ := by
    have htriangle := norm_sub_le (P u₀-P u) (-P u)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hNorm] at htriangle
    linarith
  refine ⟨hLower,?_⟩
  change (max 0 (μ-η))^2 ≤ (⟪P u,u⟫_ℂ).re
  rw [← hPair]
  calc
    _ ≤ ‖P u‖^2 := pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) hLower) 2
    _ = _ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- A single strict twist tolerance works for every duration in the test
interval and every sufficiently large row. -/
theorem sharpReturn_secondPhysicalOneLeg_uniform_of_twistBound
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0)
    {V : Set Space3} (hV : MeasurableSet V) (hgN : 0 < normAmp (amplitude c.hbar z))
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0)
    {ι : Type*} {l : Filter ι} (v : ι → x.H.E) (I : Set ℝ) {η : ℝ} :
    let g := amplitude c.hbar z
    let rate := (L*b)^2 * (normAmp g)^2
    let μ := Real.exp (-rate/2) * |L*b| * normAmp g
    η < μ →
    (∀ᶠ i in l, ‖v i‖ = 1 ∧
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 → ∀ j, k j ∉ V) ∧
      (∀ t ∈ I, ‖A.twist S B (shift ((L*b) • dilate L (-freeFlight t g))) (v i)-v i‖ ≤ η)) →
    0 < μ-η ∧ ∀ᶠ i in l, ∀ t ∈ I,
      let u := sharpReturnSecond w z L b t (x.J (v i))
      let y := sharpBandOnePhysical (x := x) S hV u
      μ-η ≤ ‖y‖ ∧ (μ-η)^2 ≤ (⟪y,u⟫_ℂ).re := by
  intro g rate μ hη hRows
  have hmargin : 0 < μ-η := sub_pos.mpr hη
  refine ⟨hmargin, ?_⟩
  filter_upwards [hRows] with i hi t ht
  obtain ⟨hnorm, hpair⟩ := sharpReturn_secondPhysicalOneLeg_of_twistBound
    A S B hx w z t hL hb hV hgN hgV hi.1 hi.2.1 (hi.2.2 t ht)
  change (max 0 (μ-η))^2 ≤ _ at hpair
  rw [max_eq_right hmargin.le] at hpair
  exact ⟨hnorm, hpair⟩

end QG.Scalar.Fields
