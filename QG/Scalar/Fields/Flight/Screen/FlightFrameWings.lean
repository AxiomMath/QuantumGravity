import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Opposite eighth momentum weights on a localized launch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Scalar.Geometry
open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem wing_norm_sq {f : Amp} (hf : Amplitude f) :
    normAmp f ^ 2 = ∑ a, ∫ k, ‖f k a‖ ^ 2 := by
  rw [normAmp_componentwise hf.1]
  exact Finset.sum_congr rfl fun a _ => lpNorm_two_sq_complex (hf.1 a).aestronglyMeasurable

private theorem wing_norm_bound {f : Amp} (hf : Amplitude f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a, (∫ k, ‖f k a‖ ^ 2) ≤ M ^ 2) :
    normAmp f ≤ Real.sqrt (Fintype.card Component) * M := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [wing_norm_sq hf, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _a : Component, M ^ 2 := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem wing_weight_valid {z : Amp} (hz : SmoothEnergy z) {d : ℝ} (hd : 0 ≤ d) :
    Amplitude (weightedAmp z (fun k => (1 + d * ‖k‖) ^ 8)) := by
  have hm : Measurable (fun k : Space3 => (1 + d * ‖k‖) ^ 8) := by fun_prop
  refine (weighted_amplitude_of_X (hz 8) hm (B := (1 + d) ^ 8) (fun k => ?_)).1
  have hOne : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖k‖])
  have hNorm : ‖k‖ ≤ bracket k := by
    unfold bracket
    exact Real.le_sqrt (norm_nonneg _) (by positivity) |>.2 (by linarith)
  rw [abs_of_nonneg (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add hOne (mul_le_mul_of_nonneg_left hNorm hd)

private theorem wing_weight_norm (z : Amp) (a : Component) {w : Space3 → ℝ}
    (hw : ∀ k, 0 ≤ w k) (k : Space3) :
    ‖weightedAmp z w k a‖ = w k * ‖z k a‖ := by
  change ‖w k • z k a‖ = _
  rw [norm_smul, Real.norm_of_nonneg (hw k)]

theorem flight_frame_wings {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (1:ℝ), ∀ {l R : ℝ} {p : Space3} {z : Amp}, 1 ≤ l → 1 ≤ R → ‖p‖ = 1 →
    SmoothEnergy z → normAmp z = 1 →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^8 * ‖z k a‖)^2) ≤ R^2) →
    (∀ a, (∫ k in {k : Space3 | 1/2*l^2 ≤ ‖k-l^2 • p‖}, ‖z k a‖^2) ≤ (R*(l⁻¹)^16)^2) →
    let w := fun k : Space3 => (1+b*‖k‖)^8
    Amplitude (weightedAmp z w) ∧ normAmp (weightedAmp z w) ≤ C*R*l^16 ∧
    Amplitude (weightedAmp z (fun k => (w k)⁻¹)) ∧
      normAmp (weightedAmp z (fun k => (w k)⁻¹)) ≤ C*R*(l⁻¹)^16 := by

  let A := (1 + b) ^ 8
  let B := (2 / b) ^ 8
  let N := Real.sqrt (Fintype.card Component)
  have hA : 1 ≤ A := one_le_pow₀ (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hN : 1 ≤ N := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card Component))
  refine ⟨N * (A + (B + 1)), one_le_mul_of_one_le_of_one_le hN (by linarith), ?_⟩
  intro l R p z hl hR hp hz hUnit hMoment hTail w
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hz₀ : Amplitude z := by
    have he : xWeight 0 z = z := by
      funext k
      simp [xWeight, weightedAmp]
    exact he ▸ hz 0
  let H (k : Space3) := (1 + ‖k‖ / l ^ 2) ^ 8
  have hH : ∀ k, 0 ≤ H k := fun k => by dsimp [H]; positivity
  have hHValid : Amplitude (weightedAmp z H) := by
    simpa only [H, div_eq_mul_inv, mul_comm (l ^ 2)⁻¹] using
      wing_weight_valid hz (inv_nonneg.mpr (sq_nonneg l))
  have hw : ∀ k, 1 ≤ w k := fun k => one_le_pow₀
    (le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg k)))
  have hw₀ : ∀ k, 0 ≤ w k := fun k => zero_le_one.trans (hw k)
  have hwInv : ∀ k, 0 ≤ (w k)⁻¹ := fun k => inv_nonneg.mpr (hw₀ k)
  have hwInvLe : ∀ k, (w k)⁻¹ ≤ 1 := fun k => inv_le_one_of_one_le₀ (hw k)
  let F := weightedAmp z w
  let V := weightedAmp z (fun k => (w k)⁻¹)
  have hF : Amplitude F := wing_weight_valid hz hb.le
  have hV : Amplitude V := by
    have hMeas : Measurable (fun k => (w k)⁻¹) := by dsimp [w]; fun_prop
    exact (weighted_amplitude_of_X (hz 0) hMeas (B := 1) (fun k => by
      simpa only [pow_zero, mul_one, abs_of_nonneg (hwInv k)] using hwInvLe k)).1
  have hScale : ∀ k, w k ≤ (A * l ^ 16) * H k := by
    intro k
    have hBase : 1 + b * ‖k‖ ≤ ((1 + b) * l ^ 2) * (1 + ‖k‖ / l ^ 2) := by
      have hL₂ : 1 ≤ l ^ 2 := one_le_pow₀ hl
      have he : ((1 + b) * l ^ 2) * (1 + ‖k‖ / l ^ 2) = (1 + b) * (l ^ 2 + ‖k‖) := by
        field_simp [hl₀.ne']
      rw [he]
      nlinarith [norm_nonneg k, mul_nonneg hb.le (sq_nonneg l)]
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + b * ‖k‖) hBase 8
    simpa only [w, A, H, mul_pow, ← pow_mul] using he
  have hPositive (a : Component) : (∫ k, ‖F k a‖ ^ 2) ≤ (A * R * l ^ 16) ^ 2 := by
    have hInt : Integrable (fun k => (H k * ‖z k a‖) ^ 2) := by
      simpa only [wing_weight_norm z a hH] using (hHValid.1 a).integrable_norm_pow (by decide : 2 ≠ 0)
    calc
      _ ≤ ∫ k, (A * l ^ 16) ^ 2 * (H k * ‖z k a‖) ^ 2 := by
        apply integral_mono ((hF.1 a).integrable_norm_pow (by decide)) (hInt.const_mul _)
        intro k
        change ‖weightedAmp z w k a‖ ^ 2 ≤ (A * l ^ 16) ^ 2 * (H k * ‖z k a‖) ^ 2
        rw [wing_weight_norm z a hw₀, ← mul_pow, ← mul_assoc]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hScale k) (norm_nonneg _)) 2
      _ = (A * l ^ 16) ^ 2 * (∫ k, (H k * ‖z k a‖) ^ 2) := integral_const_mul _ _
      _ ≤ (A * l ^ 16) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left (hMoment a) (sq_nonneg _)
      _ = _ := by ring
  let s := (l⁻¹) ^ 16
  let D : Set Space3 := {k | 1/2 * l ^ 2 ≤ ‖k‖}
  let T : Set Space3 := {k | 1/2 * l ^ 2 ≤ ‖k - l ^ 2 • p‖}
  have hD : MeasurableSet D := measurableSet_le measurable_const measurable_norm
  have hMass (a : Component) : (∫ k, ‖z k a‖ ^ 2) ≤ 1 := by
    have he := wing_norm_sq hz₀
    rw [hUnit, one_pow] at he
    rw [he]
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j : Component => ∫ k, ‖z k j‖ ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)
  have hCarrier : ‖l ^ 2 • p‖ = l ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), hp, mul_one]
  have hNear : Dᶜ ⊆ T := by
    intro k hk
    change ¬ (1/2 * l ^ 2 ≤ ‖k‖) at hk
    change 1/2 * l ^ 2 ≤ ‖k - l ^ 2 • p‖
    calc
      _ ≤ ‖l ^ 2 • p‖ - ‖k‖ := by rw [hCarrier]; linarith [lt_of_not_ge hk]
      _ ≤ ‖k - l ^ 2 • p‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hInvScale {k : Space3} (hk : k ∈ D) : (w k)⁻¹ ≤ B * s := by
    have hbase : b / 2 * l ^ 2 ≤ 1 + b * ‖k‖ := by
      have hn := mul_le_mul_of_nonneg_left (show 1/2 * l ^ 2 ≤ ‖k‖ from hk) hb.le
      linarith
    calc
      _ ≤ ((b / 2 * l ^ 2) ^ 8)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 8)
      _ = _ := by simp only [B, s, ← inv_pow, mul_inv, inv_div, mul_pow, ← pow_mul]
  have hNegative (a : Component) : (∫ k, ‖V k a‖ ^ 2) ≤ ((B + 1) * R * s) ^ 2 := by
    have hZInt : Integrable (fun k => ‖z k a‖ ^ 2) :=
      (hz₀.1 a).integrable_norm_pow (by decide)
    have hVInt : Integrable (fun k => ‖V k a‖ ^ 2) :=
      (hV.1 a).integrable_norm_pow (by decide)
    have hFarBound : (∫ k in D, ‖V k a‖ ^ 2) ≤ (B * s) ^ 2 := by
      calc
        _ ≤ ∫ k in D, (B * s) ^ 2 * ‖z k a‖ ^ 2 := by
          apply setIntegral_mono_on hVInt.integrableOn (hZInt.const_mul _).integrableOn hD
          intro k hk
          rw [wing_weight_norm z a hwInv, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (hInvScale hk) (norm_nonneg _)) 2
        _ = (B * s) ^ 2 * (∫ k in D, ‖z k a‖ ^ 2) := integral_const_mul _ _
        _ ≤ (B * s) ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            ((setIntegral_le_integral hZInt (.of_forall fun _ => sq_nonneg _)).trans (hMass a))
            (sq_nonneg _)
    have hNearBound : (∫ k in Dᶜ, ‖V k a‖ ^ 2) ≤ (R * s) ^ 2 := by
      calc
        _ ≤ ∫ k in Dᶜ, ‖z k a‖ ^ 2 := by
          apply setIntegral_mono_on hVInt.integrableOn hZInt.integrableOn hD.compl
          intro k _
          rw [wing_weight_norm z a hwInv]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_of_le_one_left (norm_nonneg _) (hwInvLe k)) 2
        _ ≤ ∫ k in T, ‖z k a‖ ^ 2 :=
          setIntegral_mono_set hZInt.integrableOn (.of_forall fun _ => sq_nonneg _)
            (.of_forall fun k hk => hNear hk)
        _ ≤ _ := hTail a
    rw [← integral_add_compl hD hVInt]
    calc
      _ ≤ (B * s) ^ 2 + (R * s) ^ 2 := add_le_add hFarBound hNearBound
      _ ≤ (B * (R * s)) ^ 2 + (R * s) ^ 2 := by
        apply add_le_add_left
        exact pow_le_pow_left₀ (by dsimp [s]; positivity)
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by dsimp [s]; positivity) hR) hB) 2
      _ ≤ (B * (R * s) + R * s) ^ 2 := by
        have hCross := mul_nonneg (show 0 ≤ B * (R * s) by dsimp [s]; positivity)
          (show 0 ≤ R * s by dsimp [s]; positivity)
        nlinarith only [hCross]
      _ = _ := by ring
  refine ⟨hF, ?_, hV, ?_⟩
  · have hC : A ≤ A + (B + 1) := by linarith
    calc
      _ ≤ N * (A * R * l ^ 16) := wing_norm_bound hF (by positivity) hPositive
      _ = (N * A) * R * l ^ 16 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by dsimp [N]; positivity)) hR₀)
        (pow_nonneg hl₀.le _)
  · have hC : B + 1 ≤ A + (B + 1) := by linarith
    change normAmp V ≤ N * (A + (B + 1)) * R * s
    calc
      _ ≤ N * ((B + 1) * R * s) := wing_norm_bound hV (by dsimp [s]; positivity) hNegative
      _ = (N * (B + 1)) * R * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by dsimp [N]; positivity)) hR₀)
        (by dsimp [s]; positivity)

end QG.Scalar.Fields
