import QG.Scalar.Laboratory.Controls.ScoreFinite
import QG.Scalar.Laboratory.Controls.ScoreConstants

/-! The canonical Fourier prices of the measured carrier profile. -/

noncomputable section

open MeasureTheory LineDeriv
open scoped ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Boson.Labels

private def carrierContribution (s : ℕ) (Q : ℝ) (divide mean : Bool) (l : ℤ)
    (u v : Test) : ℝ≥0∞ :=
  if l = 0 then scoreModePrice s Q divide false 0 (transform u)
  else if mean then 0
  else 2 * scoreModePrice s Q divide false l (scorePlus Q l u v)

private def carrierQTest (c : Constants) (j : ℕ) (a : Component) (u : Label) : Test :=
  sliceComponent a (scoreRescaleLabel (apertureLength_pos c j) u).1

private def carrierPTest (c : Constants) (j : ℕ) (a : Component) (u : Label) : Test :=
  sliceComponent a (scoreRescaleLabel (apertureLength_pos c j) u).2

private theorem carrierQTest_apply (c : Constants) (j : ℕ) (a : Component) (u : Label) :
    (carrierQTest c j a u : Function3) =
      fun p => sliceComponent a u.1 ((physicalS j * c.length) • p) :=
  funext fun p => (scoreRescaleLabel_apply (apertureLength_pos c j) u a p).1

private theorem carrierPTest_apply (c : Constants) (j : ℕ) (a : Component) (u : Label) :
    (carrierPTest c j a u : Function3) =
      fun p => (physicalS j * c.length) * sliceComponent a u.2 ((physicalS j * c.length) • p) :=
  funext fun p => (scoreRescaleLabel_apply (apertureLength_pos c j) u a p).2

private theorem carrierTransform_deriv (u : Test) (m : Axis) (k : Space3) :
    transform (∂_{axis m} u : Test) k = Complex.I * (k m : ℂ) * transform u k := by
  rw [← transformSchwartz_apply, transformSchwartz_lineDeriv, transformSchwartz_apply]

private theorem carrierPlus_deriv (Q : ℝ) (l : ℤ) (u v : Test) (m : Axis) (k : Space3) :
    scorePlus Q l (∂_{axis m} u) (∂_{axis m} v) k =
      Complex.I * ((k + (Q * (l : ℝ)) • axis 2) m : ℂ) * scorePlus Q l u v k := by
  simp only [scorePlus, carrierTransform_deriv]
  ring

private theorem carrier_deriv_comm (w t f : ℂ) :
    w * (Complex.I * t * f) = Complex.I * t * (w * f) := by ring

private theorem carrierTone_zero {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (i : Fin d) :
    apertureTone Z false i = 0 ↔ Z.tag i = none := by
  have he := apertureTone_high_cast Z i
  constructor
  · intro hm
    rw [hm, Int.cast_zero] at he
    cases htag : Z.tag i with
    | none => rfl
    | some slot =>
      exfalso
      have hs : side slot ≠ 0 := by
        by_cases hs : slot.val % 4 = 0 ∨ slot.val % 4 = 3 <;> simp [side, hs]
      exact (mul_ne_zero hs (by positivity : (100 + (slot.val : ℝ)) ≠ 0)) (by
        simpa only [htag, tone] using he.symm)
  · intro ht
    rw [ht, tone] at he
    exact_mod_cast he

private theorem carrier_zero_div_price (s : ℕ) (Q : ℝ) (f : Test) :
    scoreModePrice s Q true false 0 (transform f) ≤
      scoreModePrice s Q false false 0 (transform f) := by
  have hc : Continuous (transform f) := by
    rw [show transform f = (transformSchwartz f : Space3 → ℂ) from
      funext fun k => (transformSchwartz_apply f k).symm]
    exact (transformSchwartz f).continuous
  have hm (p : ℝ≥0∞) :
      eLpNorm (fun k => (scoreModeWeight s Q true 0 k : ℂ) * transform f k) p volume ≤
        eLpNorm (fun k => (scoreModeWeight s Q false 0 k : ℂ) * transform f k) p volume := by
    apply eLpNorm_mono
      ((Complex.continuous_ofReal.comp (continuous_scoreModeWeight s Q true 0)).mul hc).aestronglyMeasurable
    intro k
    change ‖(scoreModeWeight s Q true 0 k : ℂ) * transform f k‖ ≤
      ‖(scoreModeWeight s Q false 0 k : ℂ) * transform f k‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [scoreModeWeight, Int.cast_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero,
      Real.sqrt_one, one_mul, mul_zero, zero_smul, ite_true, Bool.false_eq_true, ite_false, div_one]
    have hbr : 1 ≤ bracket k := by
      simpa only [Real.sqrt_one, bracket] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖k‖) : (1 : ℝ) ≤ 1 + ‖k‖^2)
    have hnum : 0 ≤ (bracket k)^s := by unfold bracket; positivity
    rw [Real.norm_of_nonneg hnum, Real.norm_of_nonneg (div_nonneg hnum (zero_le_one.trans hbr))]
    exact div_le_self hnum hbr
  exact add_le_add (hm 1) (hm 2)

private theorem carrier_small_le_large (j : ℕ) : 1 ≤ Real.sqrt (physicalS j * carrier j) := by
  have hS : 1 ≤ physicalS j :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hQ : 1 ≤ physicalS j * carrier j :=
    hS.trans (le_mul_of_one_le_right (physicalS_pos_score j).le (one_le_carrier j))
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hQ

set_option maxHeartbeats 1200000 in
private theorem carrier_mode_bounds {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    {Z : Aperture w j d} {z : Readings d} (A : ApertureScoreQuadratures Z z false)
    (hj : 1 ≤ j) (s : ℕ) (a : Component) (i : Fin d) (m : Axis) :
    let Q := physicalS j * carrier j
    let l := apertureTone Z false i
    let U := carrierQTest c j a (A.u i)
    let V := carrierQTest c j a (A.v i)
    let P := carrierPTest c j a (A.u i)
    let T := carrierPTest c j a (A.v i)
    let C := 2 * (scoreLowConstant c Z.R s + scoreHighConstant c Z.R s)
    let B := C * (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹))
    let B' := C * (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q))
    carrierContribution s Q false false l U V ≤ B ∧
    carrierContribution s Q true false l P T ≤ B ∧
    carrierContribution s Q false true l P T ≤ B ∧
    carrierContribution s Q false false l P T ≤ B' ∧
    carrierContribution s Q false false l (∂_{axis m} U) (∂_{axis m} V) ≤ B' := by
  let Q := physicalS j * carrier j
  let l := apertureTone Z false i
  let U := carrierQTest c j a (A.u i)
  let V := carrierQTest c j a (A.v i)
  let P := carrierPTest c j a (A.u i)
  let T := carrierPTest c j a (A.v i)
  let L := scoreLowConstant c Z.R s
  let H := scoreHighConstant c Z.R s
  let C := 2 * (L + H)
  let S₀ := ‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹)
  let S₁ := ‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q)
  let S₂ := ‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹ * (Real.sqrt Q)⁻¹)
  have hS₀ : S₀ ≤ S₁ := by
    unfold S₀ S₁
    gcongr
    exact le_mul_of_one_le_right (inv_nonneg.mpr (physicalS_pos_score j).le) (carrier_small_le_large j)
  have hS₂ : S₂ ≤ S₀ := by
    unfold S₂ S₀
    gcongr
    exact mul_le_of_le_one_right (inv_nonneg.mpr (physicalS_pos_score j).le)
      (inv_le_one_of_one_le₀ (carrier_small_le_large j))
  have hL : 2 * (L * S₀) ≤ C * S₀ := by
    unfold C
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right (show 0 ≤ H from bot_le)
  have hH (S : ℝ≥0∞) : 2 * (H * S) ≤ C * S := by
    unfold C
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left (show 0 ≤ L from bot_le)
  have hu : amplitude c.hbar (A.u i) = z i • Z.f i := A.amplitude_u i
  have hv : amplitude c.hbar (A.v i) = Complex.I • (z i • Z.f i) := A.amplitude_v i
  have hU : (U : Function3) = fun p => sliceComponent a (A.u i).1
      ((physicalS j * c.length) • p) := carrierQTest_apply c j a (A.u i)
  have hV : (V : Function3) = fun p => sliceComponent a (A.v i).1
      ((physicalS j * c.length) • p) := carrierQTest_apply c j a (A.v i)
  have hP : (P : Function3) = fun p => (physicalS j * c.length) * sliceComponent a (A.u i).2
      ((physicalS j * c.length) • p) := carrierPTest_apply c j a (A.u i)
  have hT : (T : Function3) = fun p => (physicalS j * c.length) * sliceComponent a (A.v i).2
      ((physicalS j * c.length) • p) := carrierPTest_apply c j a (A.v i)
  change carrierContribution s Q false false l U V ≤ C * S₀ ∧
    carrierContribution s Q true false l P T ≤ C * S₀ ∧
    carrierContribution s Q false true l P T ≤ C * S₀ ∧
    carrierContribution s Q false false l P T ≤ C * S₁ ∧
    carrierContribution s Q false false l (∂_{axis m} U) (∂_{axis m} V) ≤ C * S₁
  cases htag : Z.tag i with
  | none =>
    have hz : l = 0 := (carrierTone_zero Z i).2 htag
    obtain ⟨hq, hp, hd⟩ := apertureLow_weighted_rows Z htag (A.u i) (z i) hu s a m
    have hq' : scoreModePrice s Q false false 0 (transform U) ≤ 2 * (L * S₀) := by
      simpa [scoreModePrice, scoreModeWeight, hU, L, S₀] using hq
    have hp' : scoreModePrice s Q false false 0 (transform P) ≤ 2 * (L * S₀) := by
      simpa [scoreModePrice, scoreModeWeight, hP, L, S₀] using hp
    have hd' : scoreModePrice s Q false false 0 (transform (∂_{axis m} U : Test)) ≤ 2 * (L * S₀) := by
      simpa [scoreModePrice, scoreModeWeight, carrierTransform_deriv, carrier_deriv_comm,
        hU, L, S₀] using hd
    have hL' : 2 * (L * S₀) ≤ C * S₁ := hL.trans (mul_le_mul' le_rfl hS₀)
    simp only [carrierContribution, hz, ite_true]
    exact ⟨hq'.trans hL, (carrier_zero_div_price s Q P).trans (hp'.trans hL),
      hp'.trans hL, hp'.trans hL', hd'.trans hL'⟩
  | some slot =>
    have hn : l ≠ 0 := fun h => Option.some_ne_none _ (htag.symm.trans ((carrierTone_zero Z i).1 h))
    have ht : (l : ℝ) = tone (Z.tag i) := apertureTone_high_cast Z i
    have hshift : (physicalS j * carrier j * tone (Z.tag i)) • axis 2 =
        (tone (Z.tag i) * physicalS j * carrier j) • axis 2 := by
      congr 1
      ring
    obtain ⟨hq, hpd, hp, hd⟩ :=
      apertureHigh_weighted_rows Z i htag hj (A.u i) (A.v i) (z i) hu hv s a m
    have hq' : scoreModePrice s Q false false l (scorePlus Q l U V) ≤ H * S₂ := by
      simpa only [scoreModePrice, scoreModeWeight, scorePlus, ht, hshift, hU, hV, H, S₂, Q,
        Bool.false_eq_true, ite_false, div_one, add_zero] using hq
    have hpd' : scoreModePrice s Q true false l (scorePlus Q l P T) ≤ H * S₂ := by
      simpa only [scoreModePrice, scoreModeWeight, scorePlus, ht, hshift, hP, hT, H, S₂, Q,
        ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_div, div_mul_eq_mul_div] using hpd
    have hp' : scoreModePrice s Q false false l (scorePlus Q l P T) ≤ H * S₁ := by
      simpa only [scoreModePrice, scoreModeWeight, scorePlus, ht, hshift, hP, hT, H, S₁, Q,
        Bool.false_eq_true, ite_false, div_one] using hp
    have hd' :
        scoreModePrice s Q false false l (scorePlus Q l (∂_{axis m} U) (∂_{axis m} V)) ≤ H * S₁ := by
      simp only [scoreModePrice, scoreModeWeight, Bool.false_eq_true, ite_false, div_one,
        carrierPlus_deriv, carrier_deriv_comm]
      simpa only [scorePlus, ht, hshift, hU, hV, H, S₁, Q] using hd
    have hsmall : 2 * (H * S₂) ≤ C * S₀ := (hH S₂).trans (mul_le_mul' le_rfl hS₂)
    simp only [carrierContribution, hn, ite_false, Bool.false_eq_true, ite_true]
    exact ⟨(mul_le_mul' le_rfl hq').trans hsmall, (mul_le_mul' le_rfl hpd').trans hsmall,
      bot_le, (mul_le_mul' le_rfl hp').trans (hH S₁), (mul_le_mul' le_rfl hd').trans (hH S₁)⟩

private theorem carrier_profile_cap {d : ℕ} (Q : ℝ) (l : Fin d → ℤ) (U V : Fin d → Test)
    (s : ℕ) (divide mean : Bool) (B : Fin d → ℝ≥0∞)
    (h : ∀ i, carrierContribution s Q divide mean (l i) (U i) (V i) ≤ B i) :
    aNorm s (scoreProfile Q l U V) Q divide mean false ≤ ∑ i, B i :=
  (aNorm_scoreProfile_le_zero_split Q l U V s divide mean false).trans
    (Finset.sum_le_sum (fun i _ => h i))

/-- Raw finite configuration and rate prices for the measured carrier
quadratures. Both bound the exact prices used by the canonical input. -/
theorem apertureCarrier_prices_sum {c : Constants} {x : Realized c}
    {w : Field x} {j d : ℕ} {Z : Aperture w j d} {z : Readings d}
    (A : ApertureScoreQuadratures Z z false) (hj : 1 ≤ j) (s : ℕ) (a : Component) :
    let Q := physicalS j * carrier j
    let C := 2 * (scoreLowConstant c Z.R s + scoreHighConstant c Z.R s)
    let T := ∑ i, ‖z i‖ₑ
    aNorm s (A.data.q a) + aNorm s (A.data.p a) Q true + aNorm s (A.data.p a) 0 false true ≤
      3 * (C * (T * ENNReal.ofReal ((physicalS j)⁻¹))) ∧
    aNorm s (A.data.p a) + ∑ m, aNorm s (modulationD Q (A.data.q a) m) ≤
      4 * (C * (T * ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q))) := by
  let Q := physicalS j * carrier j
  let l := apertureTone Z false
  let U := fun i => carrierQTest c j a (A.u i)
  let V := fun i => carrierQTest c j a (A.v i)
  let P := fun i => carrierPTest c j a (A.u i)
  let W := fun i => carrierPTest c j a (A.v i)
  let C := 2 * (scoreLowConstant c Z.R s + scoreHighConstant c Z.R s)
  let B := fun i : Fin d => C * (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹))
  let B' := fun i : Fin d => C * (‖z i‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q))
  have hq : A.data.q a = scoreProfile Q l U V := rfl
  have hp : A.data.p a = scoreProfile Q l P W := rfl
  have hQ := carrier_profile_cap Q l U V s false false B
    (fun i => (carrier_mode_bounds A hj s a i 0).1)
  have hPd := carrier_profile_cap Q l P W s true false B
    (fun i => (carrier_mode_bounds A hj s a i 0).2.1)
  have hPm := carrier_profile_cap Q l P W s false true B
    (fun i => (carrier_mode_bounds A hj s a i 0).2.2.1)
  have hP := carrier_profile_cap Q l P W s false false B'
    (fun i => (carrier_mode_bounds A hj s a i 0).2.2.2.1)
  have hD (m : Axis) := carrier_profile_cap Q l (fun i => ∂_{axis m} (U i))
    (fun i => ∂_{axis m} (V i)) s false false B'
    (fun i => (carrier_mode_bounds A hj s a i m).2.2.2.2)
  have hqs : aNorm s (A.data.q a) ≤ ∑ i, B i := by
    rw [hq]
    exact hQ
  have hps : aNorm s (A.data.p a) Q true ≤ ∑ i, B i := by
    rw [hp]
    exact hPd
  have hms : aNorm s (A.data.p a) 0 false true ≤ ∑ i, B i := by
    rw [hp]
    exact hPm
  have hpl : aNorm s (A.data.p a) ≤ ∑ i, B' i := by
    rw [hp]
    exact hP
  have hds : ∑ m, aNorm s (modulationD Q (A.data.q a) m) ≤ 3 * (∑ i, B' i) := by
    calc
      _ ≤ ∑ _ : Axis, ∑ i, B' i := by
        apply Finset.sum_le_sum
        intro m _
        rw [hq, modulationD_scoreProfile]
        exact hD m
      _ = _ := by simp [Axis, nsmul_eq_mul]
  have hbs : (∑ i, B i) = C * ((∑ i, ‖z i‖ₑ) * ENNReal.ofReal ((physicalS j)⁻¹)) := by
    simp only [B, Finset.mul_sum, Finset.sum_mul]
  have hbl : (∑ i, B' i) = C *
      ((∑ i, ‖z i‖ₑ) * ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q)) := by
    simp only [B', Finset.mul_sum, Finset.sum_mul]
  constructor
  · calc
      _ ≤ (∑ i, B i) + (∑ i, B i) + (∑ i, B i) := add_le_add (add_le_add hqs hps) hms
      _ = _ := by rw [hbs]; ring
  · calc
      _ ≤ (∑ i, B' i) + 3 * (∑ i, B' i) := add_le_add hpl hds
      _ = _ := by rw [hbl]; ring

private theorem carrier_readings_sum {d : ℕ} (z : Readings d) {R : ℝ} (hR : 0 ≤ R)
    (hz : radiusSq z ≤ R^2) : (∑ i, ‖z i‖ₑ) ≤ ENNReal.ofReal ((d : ℝ) * R) := by
  have hNorm (i : Fin d) : ‖z i‖ ≤ R := by
    have hsq : ‖z i‖^2 ≤ R^2 := (Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ‖z i‖^2) (fun k _ => sq_nonneg ‖z k‖) (Finset.mem_univ i)).trans hz
    simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR] using sq_le_sq.mp hsq
  calc
    _ ≤ ∑ _ : Fin d, ENNReal.ofReal R := by
      apply Finset.sum_le_sum
      intro i _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hNorm i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Uniform polynomial carrier prices at every fixed Fourier order. -/
theorem apertureCarrier_prices_poly (c : Constants) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x : Realized c} {w : Field x} {j d : ℕ}
        {Z : Aperture w j d} {z : Readings d} (A : ApertureScoreQuadratures Z z false),
        1 ≤ j → radiusSq z ≤ Z.R^2 → ∀ a : Component,
        let Q := physicalS j * carrier j
        let B := C * (1 + Z.R + d)^(s+6) * (physicalS j)⁻¹
        aNorm s (A.data.q a) + aNorm s (A.data.p a) Q true + aNorm s (A.data.p a) 0 false true ≤
          ENNReal.ofReal B ∧
        aNorm s (A.data.p a) + ∑ m, aNorm s (modulationD Q (A.data.q a) m) ≤
          ENNReal.ofReal (B * Real.sqrt Q) := by
  obtain ⟨K, hK, hKR⟩ := scoreConstants_poly c s
  refine ⟨16 * K, by positivity, ?_⟩
  intro x w j d Z z A hj hz a
  let Q := physicalS j * carrier j
  let R := Z.R
  let ρ := 1 + R + (d : ℝ)
  let M := K * R^(s+4)
  let P := 2 * (scoreLowConstant c R s + scoreHighConstant c R s)
  let T := ∑ i, ‖z i‖ₑ
  have hR := Z.finite.1
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hρ₀ : 0 ≤ ρ := by unfold ρ; positivity
  have hρR : R ≤ ρ := by unfold ρ; linarith
  have hρd : (d : ℝ) ≤ ρ := by unfold ρ; linarith
  have hM : 0 ≤ M := by unfold M; positivity
  have hS : 0 ≤ (physicalS j)⁻¹ := inv_nonneg.mpr (physicalS_pos_score j).le
  have hT : T ≤ ENNReal.ofReal ((d : ℝ) * R) := carrier_readings_sum z hR₀ hz
  have hP : P ≤ ENNReal.ofReal (4 * M) := by
    obtain ⟨hlo, hhi⟩ := hKR R hR
    calc
      _ ≤ 2 * (ENNReal.ofReal M + ENNReal.ofReal M) :=
        mul_le_mul' le_rfl (add_le_add hlo hhi)
      _ = _ := by
        rw [← ENNReal.ofReal_add hM hM, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hpow : R^(s+4) * ((d : ℝ) * R) ≤ ρ^(s+6) := by
    calc
      _ ≤ ρ^(s+4) * ρ^2 := by rw [pow_two ρ]; gcongr
      _ = _ := by rw [← pow_add]
  have hcap {n : ℕ} (hn : n ≤ 4) {t : ℝ} (ht : 0 ≤ t) :
      (n : ℝ≥0∞) * (P * (T * ENNReal.ofReal t)) ≤
        ENNReal.ofReal (16 * K * ρ^(s+6) * t) := by
    calc
      _ ≤ 4 * (ENNReal.ofReal (4 * M) * (ENNReal.ofReal ((d : ℝ) * R) * ENNReal.ofReal t)) :=
        mul_le_mul' (by exact_mod_cast hn) (mul_le_mul' hP (mul_le_mul' hT le_rfl))
      _ = ENNReal.ofReal (16 * K * (R^(s+4) * ((d : ℝ) * R)) * t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hd₀ hR₀),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * M), ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        unfold M
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  obtain ⟨hq, hp⟩ := apertureCarrier_prices_sum A hj s a
  have hcapq := hcap (n := 3) (by norm_num) hS
  have hcapp := hcap (n := 4) le_rfl (mul_nonneg hS (Real.sqrt_nonneg Q))
  refine ⟨hq.trans hcapq, hp.trans ?_⟩
  convert hcapp using 1
  congr 1
  unfold ρ Q
  ring

end QG.Scalar.Laboratory
