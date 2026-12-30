import QG.Scalar.Fields.Newton.Activation.NewtonSignedJet
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedRow
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! A normalized signed jet supplies the displaced row on the projected
incident ball, with its original first variation. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Laboratory (NewtonSignedRow newton_lower_label newton_projected_power)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Rescale the jet at large observation scale and read the lower graph
orders from the graph of the same projected incident vector. -/
theorem NewtonSignedJet.signedRow (c : Constants) {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {C M : ℝ} {f : Amp} {T : Op H} {t : Amp → ℝ},
      C ≤ L^(1/64:ℝ) → C ≤ c.hbar * M →
      NewtonSignedJet S c L f (L⁻¹ • T) t C →
      ∃ D : Amp, NewtonSignedRow c S T L M (t f) f D ∧
        (∀ k, Amplitude (weightAmp (labelWeight k) D)) ∧
        ∀ h : Amp, Amplitude h → (∀ k, Amplitude (weightAmp (labelWeight k) h)) →
          HasDerivAt (fun r : ℝ => t (f + r • h)) (-2 * (pairAmp D h).im) 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47/64)).eventually_ge_atTop 20]
    with L hL hLarge
  intro C M f T t hSmall hPrice hJet
  have hLpos := zero_lt_one.trans_le hL
  obtain ⟨D, U, Q, Z, jet, line, form⟩ := hJet
  have hPrice₀ := (norm_nonneg _).trans jet.op
  have hLabel := newton_lower_label (by decide : 17 ≤ 321) line.valid (line.weighted 321)
  have hLabelPrice : normAmp (weightAmp (labelWeight 17) D) ≤ L^(1/2:ℝ) :=
    hLabel.2.trans (line.price.trans (hSmall.trans
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))))
  have hQuadraticPrice : L^(1/64:ℝ) * L^(1/4:ℝ) ≤ L/20 := calc
    _ = L^(17/64:ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    _ = L^(1:ℝ) / L^(47/64:ℝ) := by rw [← Real.rpow_sub hLpos]; norm_num
    _ = L / L^(47/64:ℝ) := by rw [Real.rpow_one]
    _ ≤ _ := div_le_div_of_nonneg_left hLpos.le (by norm_num) hLarge
  refine ⟨D, ⟨line.valid, hLabel.1, hLabelPrice, ?_⟩, line.weighted, line.deriv⟩
  intro E V v y hv hy hyN G hG l hl
  have hE : E.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hCore : v ∈ movingEnergyCore E := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨u, hu, _⟩ := newton_projected_power hE (Nat.cast_nonneg (α := ℝ) k)
      (Real.rpow_nonneg hLpos.le (1/8:ℝ)) v
    rw [hv] at hu
    exact hu.1
  let v₀ : movingEnergyCore E := ⟨v, hCore⟩
  have hY : movingCorePower E 320 v₀ = y := graphUnique (movingCorePower_graph E 320 v₀) hy
  have hInput (k : ℕ) (hk : k ≤ 320) : ‖movingCorePower E k v₀‖ ≤ ‖y‖ := by
    obtain ⟨u, hu, huN⟩ := powerMono hE (show (k : ℝ) ≤ 320 by exact_mod_cast hk) hy
    rwa [graphUnique hu (movingCorePower_graph E k v₀)] at huN
  have hU : (U v₀).val = l := graphUnique (line.stone G hG v₀) hl
  let q : H.E := (Q v₀).val
  let z₀ := ((L⁻¹ : ℝ) : ℂ) • Z v₀
  let z : H.E := z₀.val
  refine ⟨q, z, ?_, ?_, ?_, ?_⟩
  · refine ⟨movingCorePower E 16 (Q v₀), movingCorePower_graph E 16 (Q v₀), ?_⟩
    calc
      _ ≤ C * ‖movingCorePower E (16 + 64) v₀‖ := jet.quadratic 16 (by decide) v₀
      _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_left (hInput _ (by decide)) hPrice₀
      _ ≤ L^(1/64:ℝ) * L^(1/4:ℝ) :=
        (mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hyN (by positivity))
      _ ≤ _ := hQuadraticPrice
  · intro w hw
    have hw₀ : Graph (E.power (320 + 320)) v (movingCorePower E 640 v₀) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using movingCorePower_graph E (320 + 320) v₀
    rw [graphUnique hw hw₀]
    exact (form v₀).trans (by rw [hY]; exact mul_le_mul_of_nonneg_right hPrice (sq_nonneg _))
  · refine ⟨movingCorePower E 40 z₀, movingCorePower_graph E 40 z₀, ?_⟩
    simp only [z₀, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]
    calc
      _ ≤ L⁻¹ * (C * ‖movingCorePower E (40 + 96) v₀‖) :=
        mul_le_mul_of_nonneg_left (jet.cubic 40 (by decide) v₀) (by positivity)
      _ ≤ L⁻¹ * (L^(1/64:ℝ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (hInput _ (by decide)) hPrice₀).trans
            (mul_le_mul_of_nonneg_right hSmall (norm_nonneg _))) (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_neg_one L, ← Real.rpow_add hLpos]; norm_num
  · let W := newtonJetColumn L (t f) U Q Z v₀
    have hCancel : (L : ℂ) * ((L⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hLpos.ne', Complex.ofReal_one]
    have hCoeff₂ : (L : ℂ) * ((L⁻¹ : ℝ) : ℂ)^2 = ((L⁻¹ : ℝ) : ℂ) := by
      rw [pow_succ' _ 1, ← mul_assoc, hCancel, one_mul, pow_one]
    have hCoeff₃ : (L : ℂ) * ((L⁻¹ : ℝ) : ℂ)^3 = ((L⁻¹ : ℝ) : ℂ)^2 := by
      rw [pow_succ' _ 2, ← mul_assoc, hCancel, one_mul]
    have hColumn : L • W.val = (L * t f) • v + l + L⁻¹ • (q + z) := by
      simp only [W, newtonJetColumn, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply, Submodule.coe_add, Submodule.coe_smul, hU, q, z, z₀,
        ← Complex.coe_smul, Complex.ofReal_mul, smul_add, smul_smul,
        ← pow_two, hCancel, hCoeff₂, hCoeff₃, one_smul]
      abel
    have hRescale : T (V v) - V ((L * t f) • v + l + L⁻¹ • (q + z)) =
        L • ((L⁻¹ • T) (V v) - V W.val) := by
      rw [smul_sub, smul_apply, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul,
        ← Complex.coe_smul L (V W.val), ← map_smul, Complex.coe_smul, hColumn]
    rw [hRescale, norm_smul, Real.norm_of_nonneg hLpos.le]
    have h128 := (hInput 128 (by decide)).trans hyN
    calc
      _ ≤ L * (C * (L⁻¹ ^ 4 * ‖movingCorePower E 128 v₀‖)) :=
        mul_le_mul_of_nonneg_left (jet.error v₀) hLpos.le
      _ ≤ L * (L^(1/64:ℝ) * (L⁻¹ ^ 4 * L^(1/4:ℝ))) := by gcongr
      _ = L^(1:ℝ) * (L^(1/64:ℝ) * (L^(-4:ℝ) * L^(1/4:ℝ))) := by
        rw [Real.rpow_one, ← Real.rpow_neg_one L, ← Real.rpow_mul_natCast hLpos.le]
        norm_num
      _ = L^(-175/64:ℝ) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

end QG.Scalar.Fields
