import QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondPhysicalTest

/-! A commuting configuration probe detects a physical second-kick
excitation independently of a bound on the shear phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {H : Hilbert}

private theorem compression_read_error (K : Submodule ℂ H.E) [K.HasOrthogonalProjection]
    (U : Unitary H H) {u : H.E} (hu : ‖u‖ = 1) {α : ℂ} (hα : ‖α‖ ≤ 1)
    (hp : ⟪K.starProjection u,U (K.starProjection u)⟫_ℂ = α * (‖K.starProjection u‖ : ℂ)^2) :
    ‖⟪u,U u⟫_ℂ-α‖ ≤ 3*‖u-K.starProjection u‖ := by
  let p := K.starProjection u
  let q := Kᗮ.starProjection u
  have hsplit : p+q=u := K.starProjection_add_starProjection_orthogonal u
  have hq : u-p=q := by rw [← hsplit,add_sub_cancel_left]
  have hpN : ‖p‖ ≤ 1 := (K.norm_starProjection_apply_le u).trans_eq hu
  have hqN : ‖q‖ ≤ 1 := (Kᗮ.norm_starProjection_apply_le u).trans_eq hu
  have hsq : 1 = ‖p‖^2+‖q‖^2 := by
    simpa only [hu,one_pow] using K.norm_sq_eq_add_norm_sq_starProjection u
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) q (U u)
  rw [U.norm_map,hu,mul_one] at h₁
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) p (U q)).trans
    (mul_le_of_le_one_left (by simp) hpN)
  rw [U.norm_map] at h₂
  have hScalar : ‖α * (‖q‖ : ℂ)^2‖ ≤ ‖q‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg q)]
    exact (mul_le_of_le_one_left (sq_nonneg _) hα).trans (by
      simpa only [pow_two] using mul_le_of_le_one_left (norm_nonneg q) hqN)
  have hInner : ⟪u,U u⟫_ℂ - α = ⟪q,U u⟫_ℂ + ⟪p,U q⟫_ℂ - α * (‖q‖ : ℂ)^2 := by
    have hline := congrArg (fun r : ℝ => (r : ℂ)) hsq
    push_cast at hline
    have hsplitInner : ⟪u,U u⟫_ℂ = ⟪q,U u⟫_ℂ + ⟪p,U q⟫_ℂ + ⟪p,U p⟫_ℂ := by
      calc
        _ = ⟪p+q,U u⟫_ℂ := by rw [hsplit]
        _ = ⟪p,U (p+q)⟫_ℂ + ⟪q,U u⟫_ℂ := by rw [inner_add_left,hsplit]
        _ = _ := by rw [map_add,inner_add_right]; ring
    rw [hsplitInner,show ⟪p,U p⟫_ℂ = α * (‖p‖ : ℂ)^2 from hp]
    linear_combination -α * hline
  change ‖⟪u,U u⟫_ℂ - α‖ ≤ 3*‖u-p‖
  rw [hInner,hq]
  exact (norm_sub_le _ _).trans (by linarith only [norm_add_le ⟪q,U u⟫_ℂ ⟪p,U q⟫_ℂ,h₁,h₂,hScalar])

private theorem zeroBand_projection_support (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (u : H.E) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n ((sharpOffBand S V).starProjection u) k σ ≠ 0 →
      ∀ j, k j ∉ V := by
  rw [← sharpBandCount_zero_projection S hV u]
  intro n
  filter_upwards [(sharpBandCount V hV).spectral_event S {0} (measurableSet_singleton 0) n u]
    with k hk σ hn j hj
  have hcnt : (sharpBandCount V hV).value n k ∈ ({0} : Set ℝ) := by
    by_contra h
    exact hn (by rw [hk,ite_eq_right h]; rfl)
  rw [Set.mem_singleton_iff,sharpBandCount_eq_sum] at hcnt
  have hjle := Finset.single_le_sum (f := fun i : Fin n => if k i ∈ V then (1 : ℝ) else 0)
    (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
  rw [ite_eq_left hj,hcnt] at hjle
  exact (not_le_of_gt zero_lt_one) hjle

/-- The CCR with an ordinary configuration probe gives positive occupation
outside the band-vacuum sector whenever the probe reads a nontrivial phase.
The bound has no dependence on the incident occupation outside the band. -/
theorem sharpReturn_secondPhysical_nonvacuum_of_probe
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) {e : Amp} (he : Amplitude e) (hProbe : shift e = 0)
    (t : ℝ) {L : ℝ} (hL : 0 < L) (b : ℝ) {V : Set Space3} (hV : MeasurableSet V)
    (hProbeV : ∀ᵐ k ∂volume, k ∉ V → e k = 0)
    {v : x.H.E} (hvN : ‖v‖ = 1)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    let f := (L*b) • dilate L (-freeFlight t (amplitude c.hbar z))
    let ω := ordinaryPhase e f / ordinaryPhase f e
    let β := Real.exp (-(normAmp e)^2/2)
    let u := x.J.symm (sharpReturnSecond w z L b t (x.J v))
    β*‖ω-1‖ ≤ 3*‖u-(sharpOffBand S V).starProjection u‖ := by
  intro f ω β u
  let K := sharpOffBand S V
  let U := S.displacement e
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_neg
    (freeFlight_valid t (amplitude_valid c.quantum z)))) _
  have hu : u = A.W S B f v := by
    change x.J.symm (w.W f (x.J v)) = _
    rw [field_action x A S B hx w hf,LinearIsometryEquiv.symm_apply_apply]
  have huN : ‖u‖ = 1 := by rw [hu,(A.W S B f).norm_map,hvN]
  have hRead (a : x.H.E)
      (ha : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n a k σ ≠ 0 → ∀ j, k j ∉ V) :
      ⟪a,U a⟫_ℂ = (β : ℂ) * (‖a‖ : ℂ)^2 := by
    have hka : K.starProjection a = a := K.starProjection_eq_self_iff.mpr
      (sharpOffBand_mem_of_wave S hV ha)
    calc
      _ = ⟪K.starProjection a,U a⟫_ℂ := by rw [hka]
      _ = ⟪a,K.starProjection (U a)⟫_ℂ := K.inner_starProjection_left_eq_right _ _
      _ = _ := by
        rw [sharpReturn_firstKick_bandProjection S hV he hProbeV ha,inner_smul_right,
          inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal]
  have hPhase : U u = ω • A.W S B f (U v) := by
    have hOrd (a : x.H.E) : A.W S B e a = U a := by
      rw [A.W_apply,hProbe,A.twist_zero]
    rw [← hOrd,← hOrd,hu,A.W_mul S B he hf,A.W_mul S B hf he,add_comm f e,smul_smul]
    have hne : ordinaryPhase f e ≠ 0 := Complex.exp_ne_zero _
    rw [show ω * ordinaryPhase f e = ordinaryPhase e f from div_mul_cancel₀ _ hne]
  have hU : ⟪u,U u⟫_ℂ = ω * (β : ℂ) := by
    rw [hPhase,inner_smul_right,hu,LinearIsometryEquiv.inner_map_map,hRead v hv,hvN,
      Complex.ofReal_one,one_pow,mul_one]
  have hβ : β ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have hβNorm : ‖(β : ℂ)‖ = β := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h := compression_read_error K U huN (hβNorm.trans_le hβ)
    (hRead (K.starProjection u) (zeroBand_projection_support S hV u))
  rw [hU,show ω * (β : ℂ) - (β : ℂ) = (β : ℂ) * (ω-1) by ring,norm_mul,hβNorm] at h
  exact h

/-- A nonzero commuting shift of the closing pulse provides a configuration
probe inside its reflection-symmetric band with CCR phase exactly `-1`. -/
theorem sharpReturn_secondPhysical_nonvacuum_of_shift_ne_zero
    {c : Constants} {x : Realized c}
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (w : Field x) (z : Label) (t : ℝ) {L : ℝ} (hL : 0 < L) (b : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) (hSym : ∀ k, -k ∈ V ↔ k ∈ V)
    (hgV : ∀ᵐ k ∂volume, k ∉ V → amplitude c.hbar z (L • k) = 0)
    {v : x.H.E} (hvN : ‖v‖ = 1)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    let f := (L*b) • dilate L (-freeFlight t (amplitude c.hbar z))
    let d := shift f
    let e := configuration ((Real.pi / ‖d‖^2) • d)
    let β := Real.exp (-(normAmp e)^2/2)
    let u := x.J.symm (sharpReturnSecond w z L b t (x.J v))
    d ≠ 0 → 0 < 2*β/3 ∧ 2*β/3 ≤ ‖u-(sharpOffBand S V).starProjection u‖ := by
  intro f d e β u hd
  have hf : Amplitude f := line_valid (dilate_valid hL (amplitude_neg
    (freeFlight_valid t (amplitude_valid c.quantum z)))) _
  have hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0 := hgV.mono fun k hk hn => by
    funext i
    simp [f,dilate,freeFlight,congrFun (hk hn) i]
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hfV
  have heV : ∀ᵐ k ∂volume, k ∉ V → e k = 0 := by
    filter_upwards [hfV,hNeg,shift_rep hf,config_smul (Real.pi / ‖d‖^2) d] with k hk hn hr hs hOut
    have hk₁ := hk hOut
    have hk₂ := hn ((hSym k).not.mpr hOut)
    change configuration ((Real.pi / ‖d‖^2) • d) k = 0
    rw [hs]
    funext i
    simp [configuration,Pi.smul_apply,show frameRep d k = shiftAmp f k from hr,
      shiftAmp,rotateScalar,signAmp,undoScalar,realMate,hk₁,hk₂]
  have hN : ‖d‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  have hIm : 2 * (pairAmp e f).im = Real.pi := by
    rw [← shift_inner _ hf]
    change ⟪(Real.pi / ‖d‖^2) • d,d⟫_ℝ = Real.pi
    calc
      _ = (Real.pi / ‖d‖^2) * ⟪d,d⟫_ℝ := real_inner_smul_left d d _
      _ = (Real.pi / ‖d‖^2) * ‖d‖^2 := congrArg _ (real_inner_self_eq_norm_sq d)
      _ = _ := div_mul_cancel₀ _ hN
  have hSwap : (pairAmp f e).im = -(pairAmp e f).im := by rw [← pair_conj,Complex.conj_im]
  have hω : ordinaryPhase e f / ordinaryPhase f e = -1 := by
    rw [ordinaryPhase,ordinaryPhase,← Complex.exp_sub,hSwap,← Complex.exp_neg_pi_mul_I]
    congr 1
    have hcast := congrArg Complex.ofReal hIm
    push_cast at hcast
    push_cast
    linear_combination -Complex.I * hcast
  have h := sharpReturn_secondPhysical_nonvacuum_of_probe A S B hx w z
    (config_valid _) (shift_config _) t hL b hV heV hvN hv
  change β * ‖ordinaryPhase e f / ordinaryPhase f e - 1‖ ≤
    3 * ‖u - (sharpOffBand S V).starProjection u‖ at h
  rw [hω,show (-1 : ℂ)-1 = -(2 : ℂ) by norm_num,norm_neg,Complex.norm_two] at h
  exact ⟨div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num), by linarith⟩

end QG.Scalar.Fields
