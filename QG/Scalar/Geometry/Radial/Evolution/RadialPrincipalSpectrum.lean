import QG.Scalar.Geometry.Radial.Evolution.RadialConformalSpectrum
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutedPrice
import QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets

/-! Homogeneous Fourier prices for the two wave coefficients. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields
open private radial_cropped_prod_sup radial_cropped_prod_l2 radial_diff_word_concat
  from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
open private radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

private theorem radial_rpow_positive_jet_price {ι : Type*} {f : ι → Function3}
    {B U : ℝ} (hB : 0 ≤ B) (hU : 1 ≤ U)
    (hf : ∀ t (n : ℕ), ContDiff ℝ n (f t))
    (hRange : ∀ t x, f t x ∈ Icc 1 U)
    (hF : ∀ t i, RadialCoefficientJets B (partialD (f t) i))
    (hR : ∀ t i, RadialRateJets B (partialD (f t) i)) (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t,
      RadialCoefficientJets C (fun x => f t x ^ p) ∧ RadialValueJets C (fun x => f t x ^ p) := by
  let v (p : ℝ) (t : ι) (x : Space3) := f t x ^ p
  have hPos (t : ι) (x : Space3) : 0 < f t x := zero_lt_one.trans_le (hRange t x).1
  have hv (p : ℝ) (t : ι) (n : ℕ) : ContDiff ℝ n (v p t) :=
    (hf t n).rpow_const_of_ne (fun x => (hPos t x).ne')
  have h0 (p : ℝ) (t : ι) (x : Space3) : ‖v p t x‖ ≤ U ^ |p| := by
    change ‖f t x ^ p‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hPos t x).le _)]
    exact (Real.rpow_le_rpow_of_exponent_le (hRange t x).1 (le_abs_self _)).trans
      (Real.rpow_le_rpow (hPos t x).le (hRange t x).2 (abs_nonneg _))
  have hD (p : ℝ) (t : ι) (i : Axis) : partialD (v p t) i =
      p • (v (p-1) t * partialD (f t) i) := by
    funext x
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hPos t x).ne')).comp_hasFDerivAt x
      ((hf t 1).differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ ((fun y : ℝ => y ^ p) ∘ f t) x (axis i) = _
    rw [h.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, Pi.smul_apply, Pi.mul_apply, v, partialD]
    ring
  have hJets (n : ℕ) (hn : n ≤ 6) (p : ℝ) :
      ∃ C ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n →
        (∀ x, ‖spatialDerivative (v p t) l x‖ ≤ C) ∧
        (0 < l.length → MemLp (spatialDerivative (v p t) l) 2 volume ∧
          lpNorm (spatialDerivative (v p t) l) 2 volume ≤ C) := by
    induction n generalizing p with
    | zero =>
      refine ⟨U ^ |p|, Real.rpow_nonneg (zero_le_one.trans hU) _, fun t l hl => ?_⟩
      have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      subst l
      exact ⟨h0 p t, fun h => by simp at h⟩
    | succ n ih =>
      obtain ⟨C, hC, hPrev⟩ := ih (n.le_succ.trans hn) (p-1)
      let E := ‖p‖ * (64 * (C * B))
      refine ⟨max (U ^ |p|) E, (Real.rpow_nonneg (zero_le_one.trans hU) _).trans (le_max_left _ _),
        fun t l hl => ?_⟩
      rcases l.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
      · exact ⟨fun x => (h0 p t x).trans (le_max_left _ _), fun h => by simp at h⟩
      have ha : a.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have ha₆ : a.length ≤ 6 := by omega
      have hSup := radial_cropped_prod_sup (hv (p-1) t) (hF t i).smooth hC hB a ha₆
        (fun l hl => (hPrev t l (hl.trans ha)).1)
        (fun l hl => (hF t i).bound l (hl.trans ha₆))
      have hL2 := radial_cropped_prod_l2 (hv (p-1) t) (hR t i).smooth hC hB a ha₆
        (fun l hl => (hPrev t l (hl.trans ha)).1)
        (fun l hl => (hR t i).bound l (hl.trans ha₆))
      rw [← radial_diff_word_concat, hD, radial_word_scale]
      refine ⟨fun x => ?_, fun _ => ⟨hL2.1.const_smul _, ?_⟩⟩
      · rw [Pi.smul_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_left (hSup x) (norm_nonneg _)).trans (le_max_right _ _)
      · rw [lpNorm_const_smul, coe_nnnorm]
        exact (mul_le_mul_of_nonneg_left hL2.2 (norm_nonneg _)).trans (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := hJets 6 le_rfl p
  exact ⟨C, hC, fun t => ⟨⟨hv p t, fun l hl => (h t l hl).1⟩,
    ⟨hv p t, (h t [] (by decide)).1, fun l hp hl => (h t l hl).2 hp⟩⟩⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Removing the constant one from the actual coefficient `(1 + lapse increment) * (1 +
conformal increment)^p` gives an angular spectrum with a common gradient moment bound on
compact dates. Taking p = 1/2 or -3/2 gives the two Volume IV wave coefficients. -/
theorem radial_wave_coefficient_jet_spectrum_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    ∃ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      RadialCoefficientJets B (fun x => (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ p) ∧
      ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (fun x => (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ p - 1) = inverseReal d ∧
      MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume ∧
      lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume ≤ C := by
  obtain ⟨B, hB, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 7
  let V (t : K) (q : AuxiliarySlot) := auxiliarySlot (A.a t.1) q
  let H (t : K) (x : Space3) := 1 + V t (false, none) x
  let N (t : K) (x : Space3) := 1 + V t (true, none) x
  have hReg (t : K) (q : AuxiliarySlot) := (A.lift t.1).2.2.2.2.2.1.regular _
    (auxiliarySlot_mem (A.a t.1) q)
  have hAuxH (t : K) (x : Space3) : H t x ∈ Icc 1 (1 + B) := by
    have hψ : 1 ≤ conf (A.D t.1) ‖x‖ :=
      regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t.1)) x
    have hEq := ((A.lift t.1).2.2.2.1 x).1
    have hUpper := (hAux t.1 t.2 (false, none) [] (by decide)).1 x
    have hLo : 1 ≤ conf (A.D t.1) ‖x‖ ^ 4 := one_le_pow₀ hψ
    have hNorm : V t (false, none) x ≤ B := (le_abs_self _).trans hUpper
    exact ⟨by change 1 ≤ 1 + (A.a t.1).1.1 x; linarith, add_le_add_right hNorm 1⟩
  have hD (t : K) (q : AuxiliarySlot) (i : Axis) :
      partialD (fun x => 1 + V t q x) i = partialD (V t q) i := by
    funext x
    simp only [partialD, fderiv_const_add]
  have hCD (t : K) (q : AuxiliarySlot) (i : Axis) :
      RadialCoefficientJets B (partialD (fun x => 1 + V t q x) i) ∧
      RadialRateJets B (partialD (fun x => 1 + V t q x) i) := by
    rw [hD]
    have hs (n : ℕ) := partialD_smooth ((hReg t q).1 (n+1)) i
    refine ⟨⟨hs, ?_⟩, ⟨hs, ?_⟩⟩
    · intro l hl
      rw [radial_diff_word_concat]
      exact (hAux t.1 t.2 q (l ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)).1
    · intro l hl
      rw [radial_diff_word_concat]
      exact ((hAux t.1 t.2 q (l ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)).2.2 (by simp)).1
  obtain ⟨F, hF, hPow⟩ := radial_rpow_positive_jet_price hB (le_add_of_nonneg_right hB)
    (f := H) (fun t n => contDiff_const.add ((hReg t (false, none)).1 n)) hAuxH
    (fun t i => (hCD t (false, none) i).1) (fun t i => (hCD t (false, none) i).2) p
  let U : ℝ := 1 + B
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hN (t : K) : RadialValueJets U (N t) := by
    refine ⟨fun n => contDiff_const.add ((hReg t (true, none)).1 n), ?_, ?_⟩
    · intro x
      change ‖1 + V t (true, none) x‖ ≤ 1 + B
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      exact add_le_add_right ((hAux t.1 t.2 (true, none) [] (by decide)).1 x) 1
    · intro l hl hl₆
      rcases l.eq_nil_or_concat' with rfl | ⟨a,i,rfl⟩
      · simp at hl
      rw [← radial_diff_word_concat]
      have h := (hCD t (true, none) i).2.bound a
        (by simp only [List.length_append, List.length_singleton] at hl₆; omega)
      exact ⟨h.1, h.2.trans (le_add_of_nonneg_left zero_le_one)⟩
  have hNSup (t : K) (l : List Axis) (hl : l.length ≤ 6) (x : Space3) :
      ‖spatialDerivative (N t) l x‖ ≤ U := by
    rcases l.eq_nil_or_concat' with rfl | ⟨a,i,rfl⟩
    · exact (hN t).value x
    rw [← radial_diff_word_concat]
    exact ((hCD t (true, none) i).1.bound a
      (by simp only [List.length_append, List.length_singleton] at hl; omega) x).trans
        (le_add_of_nonneg_left zero_le_one)
  let G : ℝ := 64 * (F * U)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let Z : ℝ := (Fintype.card Axis : ℝ) * (2^2 *
    (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^2))) * G
  obtain ⟨D, hDfin, hDprice⟩ := radial_screen_coefficient_integrable
  refine ⟨G, hG, D.toReal * Z, by dsimp only [Z]; positivity, fun t ht => ?_⟩
  let s : K := ⟨t, ht⟩
  have hCoeff : RadialCoefficientJets G (fun x => N s x * H s x ^ p) := by
    refine ⟨fun n => ((hN s).smooth n).mul ((hPow s).1.smooth n), fun l hl x => ?_⟩
    have h := radial_cropped_prod_sup ((hPow s).1.smooth) ((hN s).smooth)
      hF hU l hl (fun a ha => (hPow s).1.bound a (ha.trans hl))
      (fun a ha => hNSup s a (ha.trans hl)) x
    rw [show (fun x => N s x * H s x ^ p) = (fun x => H s x ^ p * N s x) from
      funext fun x => mul_comm _ _]
    exact h
  refine ⟨hCoeff, ?_⟩
  let f (x : Space3) := N s x * H s x ^ p - 1
  have hVs : RadialValueJets G (fun x => H s x ^ p * N s x) :=
    radial_coefficient_mul_homogeneous hF hU (hPow s).1 (hPow s).2 (hN s)
  have hSmooth (n : ℕ) : ContDiff ℝ n f := by
    have hs := (hVs.smooth n).sub (contDiff_const (c := (1 : ℝ)))
    convert hs using 1
    funext x
    exact congrArg (· - 1) (mul_comm _ _)
  have hEnd : Tendsto f (Bornology.cobounded Space3) (𝓝 0) := by
    have hNend : Tendsto (N s) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [add_zero] using ((hReg s (true, none)).2.1.const_add (1 : ℝ))
    have hHend : Tendsto (H s) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [add_zero] using ((hReg s (false, none)).2.1.const_add (1 : ℝ))
    have hPowEnd := (Real.continuousAt_rpow_const 1 p
      (Or.inl one_ne_zero)).tendsto.comp hHend
    simpa only [f, Function.comp_apply, Real.one_rpow, one_mul, sub_self] using
      (hNend.mul hPowEnd).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hJ (i : Axis) (a : List Axis) (ha : a.length ≤ 2) :
      MemLp (spatialDerivative (partialD f i) a) 2 volume ∧
        lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ G := by
    have hS : partialD f i = partialD (fun x => H s x ^ p * N s x) i := by
      funext x
      change partialD (fun x => N s x * H s x ^ p - 1) i x = _
      simp only [mul_comm (N s _), partialD, fderiv_sub_const]
    rw [hS, radial_diff_word_concat]
    exact hVs.bound (a ++ [i]) (by simp) (by simp only [List.length_append, List.length_singleton]; omega)
  let J (i : Axis) : SpatialLpJets 2 2 (partialD f i) :=
    ⟨fun n => partialD_smooth (hSmooth (n+1)) i, fun a ha => (hJ i a ha).1⟩
  obtain ⟨d, hd, hd₁, _, hEq, hDiff⟩ := radial_homogeneous_spectrum (hSmooth 2) hEnd J
  have hPrice := radial_homogeneous_spectrum_price (m := 0) hd J (fun i a ha => (hJ i a ha).2) hDiff
  simp only [pow_zero, one_mul, zero_add] at hPrice
  obtain ⟨_, hp, hpBound⟩ := hDprice hd hPrice.1
  refine ⟨d, hd, hd₁, hEq, hp, ?_⟩
  have hFin := (ENNReal.mul_lt_top hDfin hPrice.1.eLpNorm_lt_top).ne
  have h := ENNReal.toReal_mono hFin hpBound
  rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hPrice.2 ENNReal.toReal_nonneg)

/-- The compact-date first moment of the homogeneous wave spectrum. -/
theorem radial_wave_coefficient_spectrum_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (fun x => (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ p - 1) = inverseReal d ∧
      MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume ∧
      lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume ≤ C := by
  obtain ⟨_, _, C, hC, h⟩ := radial_wave_coefficient_jet_spectrum_on_compact A hK p
  exact ⟨C, hC, fun t ht => (h t ht).2⟩

/-- The two powers in the spectra are exactly the Volume IV weights read from the conformal
factor of the selected continuation. -/
theorem radial_wave_coefficient_physical_readout (A : Canonical.BH.Continuation g J)
    (t : ℝ) (x : Space3) :
    (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ (1 / 2 : ℝ) =
      (1 + (A.a t).2.1 x) * conf (A.D t) ‖x‖ ^ 2 ∧
    (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ (-3 / 2 : ℝ) =
      (1 + (A.a t).2.1 x) * (conf (A.D t) ‖x‖ ^ 6)⁻¹ := by
  let ψ := conf (A.D t) ‖x‖
  have hψ : 0 ≤ ψ := zero_le_one.trans
    (regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x)
  have hCon : 1 + (A.a t).1.1 x = ψ ^ 4 := by
    rw [((A.lift t).2.2.2.1 x).1]
    dsimp only [ψ]
    ring
  have hPow (p : ℝ) : (ψ ^ (4 : ℕ)) ^ p = ψ ^ ((4 : ℝ) * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hψ]
    norm_num
  have h2 : ψ ^ (2 : ℝ) = ψ ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast ψ 2
  have h6 : ψ ^ (6 : ℝ) = ψ ^ (6 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast ψ 6
  constructor
  · rw [hCon, hPow, show (4 : ℝ) * (1 / 2) = 2 by norm_num, h2]
  · rw [hCon, hPow, show (4 : ℝ) * (-3 / 2) = -6 by norm_num, Real.rpow_neg hψ, h6]

/-- For each wave coefficient after subtracting its constant end, either
placement of one spatial derivative on the normalized commutator is
bounded on frequency Lebesgue L² uniformly in compact dates. This is
the commutator applied after the ordered spatial derivatives. -/
theorem radial_wave_coefficient_commutator_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (fun x => (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ p - 1) = inverseReal d ∧
      ∀ (u : Space3 → ℂ) (a b : Component) (i : Axis) (outputDerivative : Bool),
        Measurable u → MemLp u 2 volume →
        let H := fun k => (radialAngularFactor : ℂ) *
          ∫ z, radialScreenCommutatorKernel outputDerivative d u a b i k z
        MemLp H 2 volume ∧ lpNorm H 2 volume ≤ C * lpNorm u 2 volume := by
  obtain ⟨D, hD, hCoef⟩ := radial_wave_coefficient_spectrum_on_compact A hK p
  obtain ⟨F, hF, hKernel⟩ := radial_screen_commutator_weighted_L2
  refine ⟨‖(radialAngularFactor : ℂ)‖ * (F * D), by positivity, fun t ht => ?_⟩
  obtain ⟨d, hd, hd₁, he, hP, hp⟩ := hCoef t ht
  refine ⟨d, hd, hd₁, he, ?_⟩
  intro u a b i out hu hU H
  let V (k : Space3) := ∫ z, radialScreenCommutatorKernel out d u a b i k z
  let price (k : Space3) := ‖k‖ * ‖d k‖
  have hZero (k : Space3) : radialScreenWeight 0 k = 1 := pow_zero _
  have hWeighted := hKernel 0 d u a b i out hd hu
  simp only [hZero, Complex.ofReal_one, one_mul] at hWeighted
  have hV : MemLp V 2 volume ∧ eLpNorm V 2 volume ≤ ‖F‖ₑ * eLpNorm price 1 volume * eLpNorm u 2 volume :=
    hWeighted hP hU
  have hFin := (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top hP.eLpNorm_lt_top)
    hU.eLpNorm_lt_top : ‖F‖ₑ * eLpNorm price 1 volume * eLpNorm u 2 volume < ∞).ne
  have hReal : lpNorm V 2 volume ≤ F * lpNorm price 1 volume * lpNorm u 2 volume := by
    have h := ENNReal.toReal_mono hFin hV.2
    simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hF, toReal_eLpNorm] using h
  change MemLp ((radialAngularFactor : ℂ) • V) 2 volume ∧
    lpNorm ((radialAngularFactor : ℂ) • V) 2 volume ≤ _
  refine ⟨hV.1.const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, mul_assoc ‖(radialAngularFactor : ℂ)‖]
  exact mul_le_mul_of_nonneg_left (hReal.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hF) lpNorm_nonneg)) (norm_nonneg _)

end QG.Scalar.Geometry.Dirichlet
