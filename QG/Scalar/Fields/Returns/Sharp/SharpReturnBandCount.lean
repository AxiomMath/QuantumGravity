import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import Mathlib.Probability.Distributions.Poisson.Basic

/-! The actual number of legs in the first kick's momentum band. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate Classical Topology NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

open Classical in
private def bandIndicator (V : Set Space3) : Space3 → ℝ :=
  fun k => if k ∈ V then 1 else 0

private theorem bandIndicator_measurable {V : Set Space3} (hV : MeasurableSet V) :
    Measurable (bandIndicator V) := measurable_const.indicator hV

def sharpBandCount (V : Set Space3) (hV : MeasurableSet V) : ShellObservable ℝ :=
  sharpAdditiveObservable (bandIndicator V) (bandIndicator_measurable hV)

private theorem bandPhase_fixes_offBand (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    (t : ℝ) {v : H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    ((sharpBandCount V hV).spectral S).bounded (wave t) v = v := by
  apply S.ext
  intro n
  filter_upwards [(sharpBandCount V hV).spectral_bounded S (waveBB t) n v,hv n] with k hk hvk
  rw [hk]
  funext σ
  by_cases hz : S.wave n v k σ = 0
  · simp [hz]
  · have he : (sharpBandCount V hV).value n k = 0 := by
      simp [sharpBandCount,sharpAdditiveObservable,bandIndicator,hvk σ hz]
    simp [he,wave]

private theorem bandPhase_eq_of_supported {V : Set Space3} (t : ℝ) {g : Amp}
    (hgV : ∀ᵐ k ∂volume, k ∉ V → g k = 0) :
    sharpMomentumPhase (bandIndicator V) t g =ᵐ[volume] wave t 1 • g := by
  filter_upwards [hgV] with k hk
  by_cases hmem : k ∈ V
  · simp [sharpMomentumPhase,bandIndicator,hmem]
  · simp [sharpMomentumPhase,bandIndicator,hmem,hk hmem]

private theorem offBand_displacement_pair (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) {v : H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    ⟪v,S.displacement f v⟫_ℂ = Complex.exp (-pairAmp f f / 2) * ‖v‖^2 := by
  let K := sharpOffBand S V
  have he : K.starProjection v = v := K.starProjection_eq_self_iff.mpr
    (sharpOffBand_mem_of_wave S hV hv)
  have hcoeff : ((Real.exp (-(normAmp f)^2/2) : ℝ) : ℂ) = Complex.exp (-pairAmp f f / 2) := by
    rw [pair_norm_sq hf]
    push_cast
    rfl
  calc
    _ = ⟪K.starProjection v,S.displacement f v⟫_ℂ := by rw [he]
    _ = ⟪v,K.starProjection (S.displacement f v)⟫_ℂ := K.inner_starProjection_left_eq_right _ _
    _ = _ := by
      rw [sharpReturn_firstKick_bandProjection S hV hf hfV hv,hcoeff,inner_smul_right,
        inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal]

/-- The normalized post-kick law counts only the new annular legs and is
Poisson with rate equal to the squared amplitude norm, uniformly over every
normalized packet whose legs are initially outside that band. -/
theorem sharpReturn_bandCount_poisson (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) {v : H.E} (hvN : ‖v‖ = 1)
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) :
    let rate : ℝ≥0 := ⟨(normAmp f)^2,sq_nonneg _⟩
    ((sharpBandCount V hV).spectral S).law (S.displacement f v) =
      (poissonMeasure rate).map (Nat.cast : ℕ → ℝ) := by
  let rate : ℝ≥0 := ⟨(normAmp f)^2,sq_nonneg _⟩
  let A := (sharpBandCount V hV).spectral S
  change A.law (S.displacement f v) = (poissonMeasure rate).map (Nat.cast : ℕ → ℝ)
  let := A.finite (S.displacement f v)
  apply Measure.ext_of_charFun
  funext t
  let z := wave t 1
  have hz : conj z * z = 1 := by
    simpa only [show ‖z‖ = 1 from waveNorm t 1,Complex.ofReal_one,one_pow] using Complex.conj_mul' z
  have hf' : Amplitude (z • f) := amplitude_smul z hf
  have he := sharpAdditiveObservable_phase_covariance S (bandIndicator_measurable hV) t hf v
  change A.bounded (wave t) (S.displacement f v) =
    S.displacement (sharpMomentumPhase (bandIndicator V) t f) (A.bounded (wave t) v) at he
  have hfix : A.bounded (wave t) v = v := bandPhase_fixes_offBand S hV t hv
  rw [hfix,
    S.displacement_congr (sharpMomentumPhase_valid (bandIndicator_measurable hV) t hf) hf' (bandPhase_eq_of_supported t hfV)] at he
  have hgV : ∀ᵐ k ∂volume, k ∉ V → (-f+z • f) k = 0 := by
    filter_upwards [hfV] with k hk hn
    simp [hk hn]
  have hpair : pairAmp f f = (rate : ℝ) := by
    rw [pair_norm_sq hf,← Complex.ofReal_pow]
    rfl
  have hInner : ⟪S.displacement f v,S.displacement (z • f) v⟫_ℂ =
      ⟪v,S.displacement (-f) (S.displacement (z • f) v)⟫_ℂ := by
    rw [← S.displacement_symm hf]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (S.displacement f).inner_map_map v ((S.displacement f).symm (S.displacement (z • f) v))
  rw [← waveChar (A.law _) t, ← boundedDiag _ (waveBB t), he,hInner,
    S.displacement_mul (amplitude_neg hf) hf',inner_smul_right,
    offBand_displacement_pair S hV (amplitude_add (amplitude_neg hf) hf') hgV hv,hvN,
    Complex.ofReal_one,one_pow,mul_one,ordinaryPhase_eq,← Complex.exp_add,
    charFun_map_cast_poissonMeasure]
  have hfneg : -f = (-1 : ℂ) • f := by simp
  have hsum : -f+z • f = (z-1) • f := by rw [sub_smul,one_smul,sub_eq_add_neg,add_comm]
  rw [hsum,hfneg, pair_smul_left, pair_smul_right,pair_smul_left,pair_smul_right,
    pair_smul_left,pair_smul_right,hpair]
  congr 1
  have hzt : Complex.exp ((t : ℂ) * Complex.I) = z := by
    simp [z,wave,mul_comm]
  rw [hzt]
  simp only [map_neg,map_one,map_sub]
  linear_combination ((rate : ℝ) : ℂ) * (-hz) / 2

private theorem sharpBandCount_eq_zero {V : Set Space3} (hV : MeasurableSet V)
    {n : ℕ} {k : Shell n} : (sharpBandCount V hV).value n k = 0 ↔ ∀ j, k j ∉ V := by
  constructor
  · intro h j hj
    have h₁ : (1 : ℝ) ≤ (sharpBandCount V hV).value n k := by
      have hb := Finset.single_le_sum (f := fun i : Fin n => if k i ∈ V then (1 : ℝ) else 0)
        (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
      rw [ite_eq_left hj] at hb
      exact hb
    linarith
  · intro h
    simp [sharpBandCount,sharpAdditiveObservable,bandIndicator,h]

theorem sharpBandCount_eq_sum {V : Set Space3} (hV : MeasurableSet V)
    {n : ℕ} (k : Shell n) :
    (sharpBandCount V hV).value n k = ∑ j, if k j ∈ V then (1 : ℝ) else 0 := rfl

/-- The spectral projection onto zero annular occupation is the projection
onto the completed off-band subspace. -/
theorem sharpBandCount_zero_projection (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) (v : H.E) :
    ((sharpBandCount V hV).spectral S).P {0} v = (sharpOffBand S V).starProjection v := by
  let A := (sharpBandCount V hV).spectral S
  let K := sharpOffBand S V
  have hm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
  have hout : A.P {0} v ∈ K := by
    apply sharpOffBand_mem_of_wave S hV
    intro n
    filter_upwards [(sharpBandCount V hV).spectral_event S {0} hm n v] with k hk σ hne
    apply (sharpBandCount_eq_zero hV).mp
    by_contra hn
    exact hne (by rw [hk,ite_eq_right (show _ ∉ ({0} : Set ℝ) from hn)]; rfl)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hout
  let L := innerSL ℂ (v - A.P {0} v)
  have hK : K ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,hgV,rfl⟩
      have hgfix : A.P {0} (S.expVec g) = S.expVec g := by
        apply S.ext
        intro n
        have hgAll : ∀ᵐ k : Shell n ∂volume, ∀ i, k i ∈ V → g (k i) = 0 :=
          ae_all_iff.mpr fun j =>
            (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae hgV
        filter_upwards [(sharpBandCount V hV).spectral_event S {0} hm n (S.expVec g),
          S.exponential hg n,hgAll] with k hk he hga
        rw [hk,he]
        by_cases h : (sharpBandCount V hV).value n k = 0
        · exact ite_eq_left (show _ ∈ ({0} : Set ℝ) from h)
        · rw [ite_eq_right (show _ ∉ ({0} : Set ℝ) from h)]
          obtain ⟨j,hj⟩ := not_forall.mp (mt (sharpBandCount_eq_zero hV).mpr h)
          funext σ
          have hz : g (k j) (σ j) = 0 := congrFun (hga j (not_not.mp hj)) (σ j)
          rw [exponentialSector,Finset.prod_eq_zero (Finset.mem_univ j) hz,zero_div]
          rfl
      change ⟪v-A.P {0} v,S.expVec g⟫_ℂ = 0
      rw [inner_sub_left,← (A.symm _ hm).adjoint_eq,ContinuousLinearMap.adjoint_inner_left,hgfix,sub_self]
    · exact L.isClosed_ker
  exact fun y hy => hK hy

private theorem sharpWave_sub (S : Sectors H) (n : ℕ) (v w : H.E) :
    S.wave n (v-w) =ᵐ[volume] S.wave n v-S.wave n w := by
  have hneg : S.wave n (-w) =ᵐ[volume] -S.wave n w := by
    simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) w
  simpa only [sub_eq_add_neg] using (S.wave_add n v (-w)).trans (EventuallyEq.rfl.add hneg)

/-- At a fixed band label, one finite cutoff makes the first nonvacuum
remainder arbitrarily close in Hilbert norm for every normalized incident
packet. The approximant is exactly supported on positive added counts at
most that cutoff. -/
theorem sharpReturn_bandCount_truncation (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hfV : ∀ᵐ k ∂volume, k ∉ V → f k = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {v : H.E}, ‖v‖ = 1 →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 → ∀ j, k j ∉ V) →
      let u := S.displacement f v
      let β := Real.exp (-(normAmp f)^2/2)
      let y := ((sharpBandCount V hV).spectral S).P (Ioc 0 (M:ℝ)) u
      ‖(u - (β : ℂ) • v)-y‖ < ε := by
  let rate : ℝ≥0 := ⟨(normAmp f)^2,sq_nonneg _⟩
  let μ := (poissonMeasure rate).map (Nat.cast : ℕ → ℝ)
  let A := (sharpBandCount V hV).spectral S
  have hlim : Tendsto (fun M : ℕ => μ (Ioi (M:ℝ))) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := fun M : ℕ => Ioi (M:ℝ))
      (fun _ => measurableSet_Ioi.nullMeasurableSet)
      (fun i j hij => Ioi_subset_Ioi (Nat.cast_le.mpr hij))
      ⟨0,measure_ne_top _ _⟩
    have he : (⋂ M : ℕ, Ioi (M:ℝ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨M,hM⟩ := exists_nat_gt t
      exact hM.not_gt (mem_iInter.mp ht M)
    rwa [he,measure_empty] at ht
  have hlim' : Tendsto (fun M : ℕ => (μ (Ioi (M:ℝ))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨M,hM⟩ := (hlim'.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨M,fun {v} hvN hv => ?_⟩
  dsimp only
  let u := S.displacement f v
  have h₀ : A.P {0} u = ((Real.exp (-(normAmp f)^2/2) : ℝ) : ℂ) • v := by
    rw [sharpBandCount_zero_projection S hV,sharpReturn_firstKick_bandProjection S hV hf hfV hv]
  have hs : u - A.P {0} u - A.P (Ioc 0 (M:ℝ)) u = A.P (Ioi (M:ℝ)) u := by
    apply S.ext
    intro n
    filter_upwards [(sharpBandCount V hV).spectral_event S {0} (measurableSet_singleton 0) n u,
      (sharpBandCount V hV).spectral_event S (Ioc 0 (M:ℝ)) measurableSet_Ioc n u,
      (sharpBandCount V hV).spectral_event S (Ioi (M:ℝ)) measurableSet_Ioi n u,
      sharpWave_sub S n u (A.P {0} u),
      sharpWave_sub S n (u-A.P {0} u) (A.P (Ioc 0 (M:ℝ)) u)] with k hzero hsmall hlarge hsub hsub'
    dsimp only [A] at hsub hsub' ⊢
    simp only [hsub', Pi.sub_apply, hsub, hzero, hsmall, hlarge]
    have he : 0 ≤ (sharpBandCount V hV).value n k := by
      change 0 ≤ ∑ i : Fin n, bandIndicator V (k i)
      exact Finset.sum_nonneg fun i _ => by unfold bandIndicator; split <;> norm_num
    rcases he.eq_or_lt with h | h
    · simp [← h,show ¬((M:ℝ) < 0) from not_lt.mpr (Nat.cast_nonneg _)]
    · by_cases hM' : (sharpBandCount V hV).value n k ≤ (M:ℝ)
      · simp [h.ne',h,hM',not_lt.mpr hM']
      · simp [h.ne',hM',lt_of_not_ge hM']

  change ‖u - ((Real.exp (-(normAmp f)^2/2) : ℝ) : ℂ) • v - A.P (Ioc 0 (M:ℝ)) u‖ < ε
  rw [← h₀,hs,← sq_lt_sq₀ (norm_nonneg _) hε.le,← A.mass _ _ measurableSet_Ioi,
    sharpReturn_bandCount_poisson S hV hf hfV hvN hv]
  exact hM

end QG.Scalar.Fields
