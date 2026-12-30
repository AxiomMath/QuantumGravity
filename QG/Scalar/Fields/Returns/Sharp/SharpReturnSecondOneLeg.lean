import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Scalar.Fields.Returns.Sharp.SharpReturnPhysicalPairing
import QG.Scalar.Fields.Operators.HighField

/-! The exact one-annular-leg overlap for the second ordinary kick. -/

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- A fixed spectral projection on the completed Fock space, selecting the
addition of exactly one band leg when the incoming row is off the band. -/
def sharpBandOne (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V) : Op H :=
  ((sharpBandCount V hV).spectral S).P {1}

theorem sharpBandOne_project (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V) :
    Body.project (sharpBandOne S hV) := by
  let A := (sharpBandCount V hV).spectral S
  have hm : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  refine ⟨A.symm _ hm, ?_⟩
  change A.P {1} * A.P {1} = A.P {1}
  rw [← A.inter _ _ hm hm,inter_self]

/-- The projection used for the second kick agrees with the first-kick
finite-count projection at cutoff one, since the shell count is integral. -/
theorem sharpBandOne_eq_boundedOne (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V) :
    sharpBandOne S hV = ((sharpBandCount V hV).spectral S).P (Ioc 0 1) := by
  ext v
  apply S.ext
  intro n
  filter_upwards [(sharpBandCount V hV).spectral_event S {1} (measurableSet_singleton 1) n v,
    (sharpBandCount V hV).spectral_event S (Ioc 0 1) measurableSet_Ioc n v] with k hOne hSmall
  change S.wave n (((sharpBandCount V hV).spectral S).P {1} v) k = _
  rw [hOne,hSmall]
  have hCount : (sharpBandCount V hV).value n k =
      ((Finset.univ.filter fun j : Fin n => k j ∈ V).card : ℝ) := by
    rw [sharpBandCount_eq_sum hV,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const]
    simp
  rw [hCount]
  have hSame {m : ℕ} : (m : ℝ) ∈ ({1} : Set ℝ) ↔ (m : ℝ) ∈ Ioc 0 1 := by
    simp only [Set.mem_singleton_iff,Set.mem_Ioc,Nat.cast_eq_one,Nat.cast_pos,Nat.cast_le_one]
    omega
  simp only [hSame]
  split_ifs <;> rfl

/-- At any label rate `rate`, the projected squared norm and the complex
self-overlap are both exactly `exp (-rate) * rate`, for every normalized
incident row with no in-band legs. -/
theorem sharpBandOne_norm_pair (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0)
    {v : H.E} (hvN : ‖v‖ = 1)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    let rate := (normAmp g)^2
    let u := S.displacement g v
    let y := sharpBandOne S hV u
    ‖y‖^2 = Real.exp (-rate) * rate ∧
      ⟪y,u⟫_ℂ = ((Real.exp (-rate) * rate : ℝ) : ℂ) := by
  let A := (sharpBandCount V hV).spectral S
  let u := S.displacement g v
  let rate : ℝ≥0 := ⟨(normAmp g)^2,sq_nonneg _⟩
  have hm : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  have pre : (Nat.cast : ℕ → ℝ) ⁻¹' {1} = {1} := by ext n; simp [Nat.cast_eq_one]
  have hNorm : ‖sharpBandOne S hV u‖^2 = Real.exp (-(rate:ℝ)) * rate := by
    change ‖A.P {1} u‖^2 = _
    rw [← A.mass _ _ hm, sharpReturn_bandCount_poisson S hV hg hgV hvN hv, measureReal_def,
      Measure.map_apply (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)) hm, pre,
      ← measureReal_def]
    change (poissonMeasure rate).real {1} = _
    rw [poissonMeasure_real_singleton rate 1]
    simp
  refine ⟨hNorm, ?_⟩
  let P := sharpBandOne S hV
  have hP := sharpBandOne_project S hV
  have hidem : P (P u) = P u := DFunLike.congr_fun hP.2 u
  have hPair : ⟪P u,P u⟫_ℂ = ⟪P u,u⟫_ℂ := by
    have h := P.adjoint_inner_right (P u) u
    rwa [hP.1.adjoint_eq,hidem] at h
  rw [← hPair,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal]
  change (‖sharpBandOne S hV u‖ : ℂ)^2 = ((Real.exp (-(rate:ℝ)) * (rate:ℝ) : ℝ) : ℂ)
  exact (Complex.ofReal_pow _ _).symm.trans (congrArg Complex.ofReal hNorm)

private theorem flight_self_pair (t : ℝ) (f : Amp) :
    pairAmp (freeFlight t f) (freeFlight t f) = pairAmp f f := by
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => by
    let z := Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))
    have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp,Complex.mul_re]
    change conj (z * f k i) * (z * f k i) = _
    rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',hz]
    simp

private theorem second_label_valid (hL : 0 < L) (b t : ℝ)
    {g : Amp} (hg : Amplitude g) : Amplitude ((L*b) • dilate L (-freeFlight t g)) :=
  line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hg))) _

/-- The signed free-flight label in the second kick has a constant rate
`(L*b)² ‖g‖²`, including the prescribed dilation and pulse strength. -/
theorem sharpReturn_second_rate {L : ℝ} (hL : 0 < L) (b t : ℝ) {g : Amp}
    (hg : Amplitude g) (hgShift : Amplitude ((L*b) • dilate L (-freeFlight t g))) :
    (normAmp ((L*b) • dilate L (-freeFlight t g)))^2 = (L*b)^2 * (normAmp g)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow,
    ← pair_norm_sq hgShift,← pair_norm_sq hg]
  have he : ((L*b) • dilate L (-freeFlight t g) : Amp) =
      (((L*b : ℝ) : ℂ)) • dilate L (-freeFlight t g) := by
    funext k i
    rfl
  rw [he,pair_smul_left,pair_smul_right,dilate_pair hL,← neg_one_smul ℂ (freeFlight t g),
    pair_smul_left,pair_smul_right,flight_self_pair]
  push_cast
  simp only [map_neg,map_one,map_mul,Complex.conj_ofReal]
  ring

/-- Scaling and the free-flight phase give a duration-independent, positive
one-leg pairing for any nonzero ordinary second-kick label. -/
theorem sharpReturn_secondOneLeg_uniform (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : b ≠ 0) {g : Amp} (hg : Amplitude g)
    (hgN : 0 < normAmp g) (hgV : ∀ᵐ k ∂volume, k ∉ V → g (L • k) = 0) :
    let rate := (L*b)^2 * (normAmp g)^2
    let μ := Real.exp (-rate/2) * |L*b| * normAmp g
    0 < μ ∧ ∀ (t : ℝ) {v : H.E}, ‖v‖ = 1 →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
      let u := S.displacement ((L*b) • dilate L (-freeFlight t g)) v
      let y := sharpBandOne S hV u
      ‖y‖ = μ ∧ ⟪y,u⟫_ℂ = ((μ^2 : ℝ) : ℂ) := by
  let rate := (L*b)^2 * (normAmp g)^2
  let μ := Real.exp (-rate/2) * |L*b| * normAmp g
  have hμ : 0 < μ := mul_pos (mul_pos (Real.exp_pos _) (abs_pos.mpr (mul_ne_zero hL.ne' hb))) hgN
  have hμSq : μ^2 = Real.exp (-rate) * rate := by
    dsimp only [μ]
    rw [mul_pow,mul_pow,sq_abs,← Real.exp_nat_mul]
    rw [show (↑(2:ℕ) : ℝ) * (-rate/2) = -rate by push_cast; ring]
    dsimp only [rate]
    ring
  refine ⟨hμ,fun t {v} hvN hv => ?_⟩
  let f : Amp := (L*b) • dilate L (-freeFlight t g)
  have hf : Amplitude f := second_label_valid hL b t hg
  have hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0 := hgV.mono fun k hk hn => by
    funext i
    simp [f,dilate,freeFlight,congrFun (hk hn) i]
  have hrate := sharpReturn_second_rate hL b t hg hf
  obtain ⟨he,hp⟩ := sharpBandOne_norm_pair S hV hf hfV hvN hv
  rw [hrate,← hμSq] at he hp
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hμ.le).mp he,hp⟩

end QG.Scalar.Fields
