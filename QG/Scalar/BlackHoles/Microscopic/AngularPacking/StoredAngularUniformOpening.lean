import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut

/-! The dimensionless stored shape is shared across the original opening prices. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Binding
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Matrix.Norms.Elementwise

namespace QG.Scalar.Microscopic.StoredAngularUniformOpening

open StoredPartnerColumns (count)
open StoredAngularUniformCut StoredAngularProfiles StoredAngularFrameDerivatives
open StoredAngularScaledBands (collar original_price_two_ports)
open StoredPolygonCoordinates (length_pos)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {μ : Measure Mat3} {m τ C : ℝ}

def width (odd : Bool) (e m τ C : ℝ) : ℝ :=
  min (e/(64*count odd)) (C*m^(-1+τ)/4)

private theorem width_pos {e : ℝ} (he : 0 < e) (hm : 0 < m) (hC : 0 < C) (odd : Bool) :
    0 < width odd e m τ C := by
  have hN : 0 < (count odd : ℝ) := by cases odd <;> norm_num [StoredPartnerColumns.count]
  exact lt_min (by positivity) (div_pos (mul_pos hC (Real.rpow_pos_of_pos hm _)) (by norm_num))

/-- The entire original representation at the original price and energy
budget, with fixed dimensionless shape margins in both scalar sectors. -/
theorem install (P : QG.Canonical.BH.IdleLaw.Opening B s) (D : PartnerFrame.Data s μ)
    (hμ : uniformFrames μ) (hm : 0 < m) (hports : 7*P.ports.C < C) (hdesign : P.d.C < C) :
    ∃ (U : ∀ odd, UniformEnvelope c s P.d.partner m τ C odd) (v : D.Index → x.H.E),
      PartnerFrame.Carries D x v ∧ ∀ j, BodyPlacement.Partner x s P.d.partner m τ C (v j) ∧
        x.F.wave (count j.2.2) (v j) =ᵐ[volume]
          vacancyScalarSector (wave D (U j.2.2).envelope (j.1,j.2.1)) := by
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hC : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.ports.large)).trans hports
  let U (odd : Bool) : UniformEnvelope c s P.d.partner m τ C odd :=
    makeEnvelope he (width_pos he hm hC odd) (min_le_left _ _) (collar P hports hdesign odd) (by
      have h := min_le_right (P.d.partner/(64*count odd)) (C*m^(-1+τ)/4)
      have hb := mul_nonneg hC.le (Real.rpow_nonneg hm.le (-1+τ))
      change 2*width odd P.d.partner m τ C ≤ _
      unfold width
      linarith)
  obtain ⟨v, h⟩ := StoredAngularFock.install x D (fun odd => (U odd).envelope) fixedWeights_smooth hμ
  exact ⟨U, v, h⟩

/-- All finite-order derivatives of the common frame on the envelope
support have a scale-independent constant before the inverse price factor. -/
theorem envelope_frame_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K : ℝ, ∀ {s : IdleLaw.Setting} {e m τ C : ℝ}, 0 < e →
      ∀ (U : UniformEnvelope c s e m τ C odd) k, k ∈ tsupport U.envelope.fn →
        ‖iteratedFDeriv ℝ q (read (fixedWeights odd)) k‖ ≤ K * ((e/c.length)⁻¹)^q := by
  have hN : 0 < count odd := by cases odd <;> decide
  obtain ⟨K, hK⟩ := read_bound (W := fixedWeights odd) c hN (fixedWeights_smooth odd)
    (by norm_num : (0:ℝ) < 1/28) (by norm_num : (0:ℝ) < 1/12000) 2 q
  refine ⟨K, fun he U k hk => ?_⟩
  obtain ⟨hcore, hleg, hdet⟩ := U.scaled k hk
  exact hK (div_pos he (length_pos c)) k hcore hleg hdet

private theorem price_scale_lower (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) : PartnerPorts.bandScale s/C ≤ P.d.partner := by
  have hp : 0 < P.ports.C := zero_lt_one.trans P.ports.large
  have hh : 0 ≤ PartnerPorts.bandScale s := by unfold PartnerPorts.bandScale r; positivity
  have h := div_le_div_of_nonneg_left hh hp (show P.ports.C ≤ C by linarith)
  have h' := original_price_two_ports P
  linarith only [h, h', div_nonneg hh hp.le]

/-- The small physical cut has an inverse width bounded by the sum of the
inverse price and the prescribed inverse energy-momentum window. -/
theorem width_inv_le {e : ℝ} (he : 0 < e) (hm : 0 < m) (hC : 0 < C) (odd : Bool) :
    (width odd e m τ C)⁻¹ ≤ 448/e + (4/C)*m^(1-τ) := by
  have hN : (count odd : ℝ) ≤ 7 := by cases odd <;> norm_num [StoredPartnerColumns.count]
  have hn : 0 ≤ (4/C)*m^(1-τ) := by positivity
  have hE : 0 ≤ 448/e := by positivity
  unfold width
  by_cases h : e/(64*count odd) ≤ C*m^(-1+τ)/4
  · rw [min_eq_left h, inv_div]
    exact (div_le_div_of_nonneg_right (by linarith : 64*(count odd : ℝ) ≤ 448) he.le).trans
      (le_add_of_nonneg_right hn)
  · rw [min_eq_right (le_of_not_ge h), inv_div]
    have hm₀ := Real.rpow_pos_of_pos hm (-1+τ)
    rw [show 4/(C*m^(-1+τ)) = (4/C)*(m^(-1+τ))⁻¹ by field_simp [hC.ne', hm₀.ne'],
      ← Real.rpow_neg hm.le,
      show -(-1+τ) = 1-τ by ring]
    exact le_add_of_nonneg_left hE

/-- The angular degree divided by the literal price is bounded by the
stated dyadic scale and hence by the inverse momentum window at high mass. -/
theorem degree_rate (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hm : threshold s ≤ m) (hτ : τ ≤ 7/36) :
    (Jp s : ℝ)/P.d.partner ≤ 2*C*m^(1-τ) := by
  let R := r s.1
  have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hC : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.ports.large)).trans hports
  have hscale : (R^(2/5:ℝ))/C ≤ P.d.partner := price_scale_lower P hports
  have hceil : (Jp s : ℝ) ≤ 2*R^(9/8:ℝ) := by
    have h₁ := (Nat.ceil_lt_add_one (Real.rpow_nonneg hR₀.le (9/8:ℝ))).le
    have h₂ := Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 9/8)
    change (⌈R^(9/8:ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hmass : R^(9/10:ℝ) ≤ m := hm
  have hpow : R^(29/40:ℝ) ≤ m^(1-τ) := by
    calc
      _ ≤ R^((9/10:ℝ)*(1-τ)) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = (R^(9/10:ℝ))^(1-τ) := Real.rpow_mul hR₀.le _ _
      _ ≤ m^(1-τ) := Real.rpow_le_rpow (Real.rpow_nonneg hR₀.le _) hmass (by linarith)
  calc
    _ ≤ 2*R^(9/8:ℝ)/P.d.partner := div_le_div_of_nonneg_right hceil he.le
    _ ≤ 2*R^(9/8:ℝ)/(R^(2/5:ℝ)/C) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos (Real.rpow_pos_of_pos hR₀ _) hC) hscale
    _ = 2*C*R^(29/40:ℝ) := by
      rw [div_div_eq_mul_div, show (29/40:ℝ) = 9/8-2/5 by norm_num, Real.rpow_sub hR₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The two geometric rate factors fit the manuscript scale at high mass. -/
theorem width_and_degree_rate (P : QG.Canonical.BH.IdleLaw.Opening B s)
    (hports : 7*P.ports.C < C) (hm : threshold s ≤ m) (hτ : τ ≤ 7/36) (odd : Bool) :
    (width odd P.d.partner m τ C)⁻¹ + (Jp s : ℝ)/P.d.partner ≤
      (450*C+4/C)*m^(1-τ) := by
  let R := r s.1
  have hR : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have hC : 0 < C := (mul_pos (by norm_num) (zero_lt_one.trans P.ports.large)).trans hports
  have he : 0 < P.d.partner := P.d.allowed.2.2.2.2.2.2.2.2.1
  have hm₁ : 1 ≤ m := (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 9/10)).trans hm
  have hmp : 0 < m := zero_lt_one.trans_le hm₁
  have hscale : (R^(2/5:ℝ))/C ≤ P.d.partner := price_scale_lower P hports
  have hprice : 1/C ≤ P.d.partner := (div_le_div_of_nonneg_right
    (Real.one_le_rpow hR (by norm_num : (0:ℝ) ≤ 2/5)) hC.le).trans hscale
  have hrate : 448/P.d.partner ≤ 448*C*m^(1-τ) := by
    calc
      _ ≤ 448/(1/C) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hprice
      _ = 448*C := by field_simp [hC.ne']
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm₁ (by linarith))
  have hw := width_inv_le (τ := τ) he hmp hC odd
  have hj := degree_rate P hports hm hτ
  linarith only [hw, hj, hrate, show (450*C+4/C)*m^(1-τ) =
    448*C*m^(1-τ) + (4/C)*m^(1-τ) + 2*C*m^(1-τ) by ring]

end QG.Scalar.Microscopic.StoredAngularUniformOpening
