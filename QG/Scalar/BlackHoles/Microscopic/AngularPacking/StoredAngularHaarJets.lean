import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularWaveDerivativeBound
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularMagneticBasis
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularSpinJets
import Mathlib.Data.Nat.Choose.Bounds

/-! The original Haar factor has Cartesian derivatives uniform in the stored angular list. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding QG.Scalar.Binding.MovingSpinCover
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.StoredAngularHaarJets

open StoredPartnerColumns (count)
open StoredPolygonCoordinates (length_pos)
open StoredPartnerRegularity
open StoredAngularUniformOpening (width)
open StoredAngularUniformCut (fixedWeights fixedWeights_smooth)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (factor wave)
open StoredAngularAction (label)
open StoredAngularFrame (orientation orientation_smooth)
open StoredAngularSpinJets (properFrame properFrame_val opening_spin_smoothAt opening_spin_derivative_bound)
open StoredAngularMagneticBasis (magnetic magnetic_expansion)
open private partnerSpinIndex_card from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorSpan
open private opening_price_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization

private theorem entry_norm_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hEntry : (Matrix.toEuclideanCLM (𝕜 := ℂ) A e).ofLp i = A i j := by
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hEntry, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [he, mul_one]))

private def entryCLM {ι : Type*} [Fintype ι] (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun A => by
        change ‖A i j‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using entry_norm_le A i j)

private theorem entryCLM_norm_le {ι : Type*} [Fintype ι] (i j : ι) : ‖entryCLM i j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem character_norm (a b : PartnerFrame.Signs) : ‖PartnerFrame.character a b‖ = 1 := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> simp [PartnerFrame.character]

private theorem degree_upper {s : IdleLaw.Setting} {m : ℝ} (hm : threshold s ≤ m) :
    (Jp s : ℝ) ≤ 2*m^2 ∧ 1 ≤ m := by
  let R := r s.1
  have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have ht : R^(9/10:ℝ) ≤ m := hm
  have hm₁ := (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 9/10)).trans ht
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hR) (9/8:ℝ))).le
  change (Jp s : ℝ) ≤ R^(9/8:ℝ)+1 at hceil
  have hp : R^(9/8:ℝ) ≤ m^2 := by
    calc
      _ ≤ R^((9/10:ℝ)*2) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ = (R^(9/10:ℝ))^2 := by rw [Real.rpow_mul (zero_le_one.trans hR), Real.rpow_two]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hR) _) ht _
  have h1 : 1 ≤ m^2 := one_le_pow₀ hm₁
  exact ⟨hceil.trans (by linarith only [hp, h1]), hm₁⟩

private theorem index_card_bound {s : IdleLaw.Setting} {m : ℝ} (hm : threshold s ≤ m) :
    (Fintype.card (PartnerSpinIndex s) : ℝ) ≤ 343*m^6 := by
  obtain ⟨hJ, hm₁⟩ := degree_upper hm
  have h1 : 1 ≤ m^2 := one_le_pow₀ hm₁
  rw [partnerSpinIndex_card]
  refine (Nat.choose_le_pow_div 3 (2*Jp s+3)).trans ?_
  push_cast
  calc
    _ ≤ (2*(Jp s : ℝ)+3)^3 := div_le_self (by positivity) (by norm_num)
    _ ≤ (7*m^2)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hJ, h1]) _
    _ = _ := by ring

private theorem magnetic_weight_bound {s : IdleLaw.Setting} {m : ℝ} (hm : threshold s ≤ m)
    (a : PartnerSpinIndex s) : Real.sqrt (2*a.1.val+1 : ℝ) ≤ 6*m^2 := by
  obtain ⟨hJ, hm₁⟩ := degree_upper hm
  have h1 : 1 ≤ m^2 := one_le_pow₀ hm₁
  have hj : (a.1.val : ℝ) ≤ Jp s := Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.1.isLt)
  calc
    _ ≤ 2*(a.1.val : ℝ)+1 := (Real.sqrt_le_self_iff).mpr (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) a.1.val]))
    _ ≤ _ := by linarith only [hJ, hj, h1]

/-- Uniform Cartesian derivatives of the original angular basis factor,
including the original reflected character. -/
theorem haar_factor_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      {B : QG.Canonical.BH.System w f J F} {m τ C : ℝ} {s : IdleLaw.Setting} {μ : Measure Mat3}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ), uniformFrames μ →
      ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m), threshold s ≤ m →
      ∀ (j : Fin D.n × Bool) (k : Shell (count odd)),
        k ∈ tsupport (envelope (τ := τ) P hp hd hm odd).envelope.fn →
        ‖iteratedFDeriv ℝ q (fun u => factor (W := fixedWeights odd) (odd := odd) D j (shape u)) k‖ ≤
          K * m^8 * ((Jp s : ℝ)/P.d.partner)^q := by
  obtain ⟨M, hM, hjet⟩ := opening_spin_derivative_bound c odd q
  refine ⟨2058*M, mul_nonneg (by norm_num) (zero_le_one.trans hM), ?_⟩
  intro x w f J F B m τ C s μ P D hμ hp hd hm ht j k hk
  obtain ⟨b, hb, hread⟩ := magnetic_expansion hμ D j.1
  let U := (envelope (τ := τ) P hp hd hm odd).envelope
  let θ := fun u : Shell (count odd) => label (fixedWeights odd) false (shape u)
  let χ := PartnerFrame.character (j.2, odd) (θ k)
  let z (a : PartnerSpinIndex s) := χ * b a * (Real.sqrt (2*a.1.val+1 : ℝ) : ℂ)
  let S (a : PartnerSpinIndex s) (u : Shell (count odd)) := descended a.1.val (properFrame odd u)
  let Q (a : PartnerSpinIndex s) := entryCLM a.2.1 a.2.2 ∘ S a
  let G (u : Shell (count odd)) := ∑ a, z a • Q a u
  have ho := U.oriented k hk
  have hr := U.regular hk
  have hc : ContinuousAt (fun u => orientation (fixedWeights odd) (shape u)) k :=
    ((orientation_smooth (fixedWeights_smooth odd)).contDiffAt.comp k
      (shape_contDiffAt hr.2.1 hr.2.2.1.ne')).continuousAt
  have hθ : θ =ᶠ[𝓝 k] (fun _ => θ k) := by
    rcases lt_or_gt_of_ne ho with hn | hp'
    · filter_upwards [hc.eventually (eventually_lt_nhds hn)] with u hu
      simp [θ, label, hn, hu]
    · filter_upwards [hc.eventually (eventually_gt_nhds hp')] with u hu
      simp [θ, label, not_lt_of_ge hp'.le, not_lt_of_ge hu.le]
  have hG : (fun u => factor (W := fixedWeights odd) (odd := odd) D j (shape u)) =ᶠ[𝓝 k] G := by
    filter_upwards [hc.eventually_ne ho, hθ] with u hu hθu
    change θ u = θ k at hθu
    have he : (properFrame odd u).val = StoredAngularFrame.frame (fixedWeights odd) (shape u) :=
      properFrame_val hu
    rw [factor, PartnerFrame.Data.section, ← he, hread]
    change (∑ a, b a * magnetic a (properFrame odd u)) * PartnerFrame.character (j.2, odd) (θ u) = _
    rw [hθu, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change b a * ((↑(Real.sqrt (2*a.1.val+1 : ℝ)) : ℂ) * S a u a.2.1 a.2.2) * χ =
      χ * b a * (↑(Real.sqrt (2*a.1.val+1 : ℝ)) : ℂ) * S a u a.2.1 a.2.2
    ring
  have hSmooth (a : PartnerSpinIndex s) : ContDiffAt ℝ ∞ (S a) k :=
    opening_spin_smoothAt P hp hd hm hk a.1.val
  have hQs (a : PartnerSpinIndex s) : ContDiffAt ℝ ∞ (Q a) k :=
    (entryCLM a.2.1 a.2.2).contDiff.contDiffAt.comp k (hSmooth a)
  have hQ (a : PartnerSpinIndex s) : ‖iteratedFDeriv ℝ q (Q a) k‖ ≤
      M * ((Jp s : ℝ)/P.d.partner)^q := by
    let E := entryCLM a.2.1 a.2.2
    have hi : (a.1.val : ℝ) ≤ Jp s := Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.1.isLt)
    have hj := hjet P hp hd hm a.1.val k hk
    exact ((E.norm_iteratedFDeriv_comp_left (hSmooth a) (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (entryCLM_norm_le _ _)).trans hj)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (Nat.cast_nonneg _) (opening_price_pos P).le)
        (div_le_div_of_nonneg_right hi (opening_price_pos P).le) _) (zero_le_one.trans hM))
  have hz (a : PartnerSpinIndex s) : ‖z a‖ ≤ 6*m^2 := by
    rw [show ‖z a‖ = ‖b a‖ * Real.sqrt (2*a.1.val+1 : ℝ) by
      simp only [z, norm_mul, character_norm, χ, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hb a)).trans (magnetic_weight_bound ht a)
  rw [(hG.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds]
  change ‖iteratedFDeriv ℝ q (fun u => ∑ a, z a • Q a u) k‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun a _ => ((hQs a).const_smul (z a)).of_le (by simp))]
  have hterm (a : PartnerSpinIndex s) : iteratedFDeriv ℝ q (fun u => z a • Q a u) k =
      z a • iteratedFDeriv ℝ q (Q a) k :=
    iteratedFDeriv_const_smul_apply' ((hQs a).of_le (by simp))
  simp_rw [hterm]
  calc
    _ ≤ 2058*M * m^8 * ((Jp s : ℝ)/P.d.partner)^q := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul]
      calc
        _ ≤ ∑ _a : PartnerSpinIndex s, (6*m^2)*(M*((Jp s : ℝ)/P.d.partner)^q) :=
          Finset.sum_le_sum fun a _ => mul_le_mul (hz a) (hQ a) (norm_nonneg _) (by positivity)
        _ = (Fintype.card (PartnerSpinIndex s) : ℝ) * ((6*m^2)*(M*((Jp s : ℝ)/P.d.partner)^q)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (343*m^6)*((6*m^2)*(M*((Jp s : ℝ)/P.d.partner)^q)) :=
          mul_le_mul_of_nonneg_right (index_card_bound ht) (by
            have := (opening_price_pos P).le
            positivity)
        _ = _ := by ring

/-- The actual Haar-normalized wave satisfies the Cartesian Lebesgue
jet bound at the exact original opening width. -/
theorem haar_wave_derivative_integral_bound (c : Constants) (odd : Bool) (C : ℝ) (q : ℕ) :
    ∃ K ≥ (0 : ℝ),
      ∀ {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting} {m τ : ℝ}
        {μ : Measure Mat3} (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ),
        uniformFrames μ → ∀ (hp : 7*P.ports.C < C) (hd : P.d.C < C) (hm : 0 < m),
        threshold s ≤ m → 0 ≤ τ → τ ≤ 7/36 →
        ∀ j : Fin D.n × Bool,
        (∫ k, ‖iteratedFDeriv ℝ q (wave D (envelope (τ := τ) P hp hd hm odd).envelope j) k‖^2) ≤
          K * m^(2*(3*count odd-2+8)+3*count odd) *
            (((width odd P.d.partner m τ C)⁻¹ + (Jp s : ℝ)/P.d.partner)^(2*q)) := by
  choose L hL hhaar using haar_factor_derivative_bound c odd
  obtain ⟨K, hK, hwave⟩ :=
    StoredAngularWaveDerivativeBound.wave_derivative_integral_bound c odd C 8 q L hL
  refine ⟨K, hK, ?_⟩
  intro x w f J F B s m τ μ P D hμ hp hd hm ht hτ₀ hτ j
  exact hwave P D hp hd hm ht hτ₀ hτ
    (fun i _ j k hk => hhaar i P D hμ hp hd hm ht j k hk) j

end QG.Scalar.Microscopic.StoredAngularHaarJets
