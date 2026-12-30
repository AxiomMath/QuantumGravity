import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveCount
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFinitePrice
import QG.Scalar.BlackHoles.Records.Memory.Entropy
import QG.Scalar.BlackHoles.Records.Memory.EntropyIso
import QG.Scalar.BlackHoles.Records.Memory.Inverse
import QG.ScalarModel.Communication

/-! The passive support rank implies the frozen good and bad information profiles. -/

noncomputable section

open scoped ENNReal
namespace QG.Scalar.Laboratory
open QG.Scalar.Binding QG.Scalar.Records QG.ScalarModel QG.Witness QG.Recognition

private theorem passive_log_polynomial {Z C p Q : ℝ} (hZ : 1 ≤ Z) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hsize : Q ≤ C * Z ^ p) :
    Real.log (2 + Q) ≤ (Real.log (2+C) + 4*p) * Z ^ (1/4 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hZp := Real.one_le_rpow hZ hp
  have hZq := Real.one_le_rpow hZ (by norm_num : (0 : ℝ) ≤ 1/4)
  have hC' : 0 < 2+C := by linarith
  have hf : 0 ≤ Real.log (2+C) := Real.log_nonneg (by linarith)
  have hs : 2 + Q ≤ (2+C) * Z^p := by linarith only [hsize, hZp]
  calc
    _ ≤ Real.log ((2+C) * Z^p) := Real.log_le_log (by positivity) hs
    _ = Real.log (2+C) + p * Real.log Z := by rw [Real.log_mul hC'.ne' (by positivity), Real.log_rpow hZ₀]
    _ ≤ _ := by
      have hl := Real.log_le_rpow_div hZ₀.le (by norm_num : (0 : ℝ) < 1/4)
      have hl' := mul_le_mul_of_nonneg_left hl hp
      nlinarith only [hl', mul_nonneg hf (sub_nonneg.mpr hZq)]

private theorem good_above_crossover {B A cU cD : ℝ}
    (hB : 1 ≤ B) (hA : 1 ≤ A) (hU : 1 ≤ cU) (hD : 1 ≤ cD)
    (hcross : oneDateCrossover B < A) :
    let a := cU / cD ^ 4
    let U := cU * B * A ^ (5/3 : ℝ)
    let D := cD * B * A ^ (-1/4 : ℝ)
    D ^ 3 * (1 + Real.log (1 + U / D ^ 4)) ≤
      cD ^ 3 * (3 + Real.log (1+a)) * oneDateGoodInformation B A := by
  let x := A / oneDateCrossover B
  let a := cU / cD ^ 4
  let U := cU * B * A ^ (5/3 : ℝ)
  let D := cD * B * A ^ (-1/4 : ℝ)
  have hb := zero_lt_one.trans_le hB
  have ha := zero_lt_one.trans_le hA
  have hcU := zero_lt_one.trans_le hU
  have hcD := zero_lt_one.trans_le hD
  have hx : 1 ≤ x := (one_le_div (Real.rpow_pos_of_pos hb _)).mpr hcross.le
  have hx₀ := zero_lt_one.trans_le hx
  have hA₄ : (A ^ (-1/4 : ℝ)) ^ 4 = A⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg_one]
  have hx₁ : x ^ (8/3 : ℝ) = A ^ (8/3 : ℝ) / B ^ 3 := by
    dsimp [x, oneDateCrossover]
    rw [Real.div_rpow ha.le (by positivity), ← Real.rpow_mul hb.le]
    norm_num [Real.rpow_natCast]
  have hratio : U / D ^ 4 = a * x ^ (8/3 : ℝ) := by
    rw [hx₁]
    have hA' : A ^ (8/3 : ℝ) * A⁻¹ = A ^ (5/3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ha]
      norm_num
    dsimp [U, D, a]
    rw [mul_pow, mul_pow, hA₄, ← hA']
    field_simp
  have hx₂ : x ^ (-3/4 : ℝ) = A ^ (-3/4 : ℝ) * B ^ (27/32 : ℝ) := by
    dsimp [x, oneDateCrossover]
    rw [Real.div_rpow ha.le (by positivity), ← Real.rpow_mul hb.le,
      show (9/8 : ℝ) * (-3/4) = -(27/32) by norm_num, Real.rpow_neg hb.le, div_inv_eq_mul]
  have hb₃ : B ^ (69/32 : ℝ) * B ^ (27/32 : ℝ) = B ^ 3 := by
    rw [← Real.rpow_add hb]
    norm_num [Real.rpow_natCast]
  have hD₃ : D ^ 3 = cD ^ 3 * (B ^ (69/32 : ℝ) * x ^ (-3/4 : ℝ)) := by
    dsimp [D]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (A ^ (-1/4 : ℝ)), ← Real.rpow_mul ha.le,
      show (-1/4 : ℝ) * (3 : ℕ) = -3/4 by norm_num, hx₂, ← hb₃]
    ring
  have ht : 1 ≤ x ^ (8/3 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log (1 + a * x ^ (8/3 : ℝ)) ≤ Real.log (1+a) + (8/3) * Real.log x := by
    have hs : 1 + a * x ^ (8/3 : ℝ) ≤ (1+a) * x ^ (8/3 : ℝ) := by linarith only [ht]
    have h := Real.log_le_log (show 0 < 1 + a * x ^ (8/3 : ℝ) by dsimp [a]; positivity) hs
    rwa [Real.log_mul (by dsimp [a]; positivity) (by positivity), Real.log_rpow hx₀] at h
  have haL : 0 ≤ Real.log (1 + a) :=
    Real.log_nonneg (by
      have ha₀ : 0 ≤ a := by dsimp [a]; positivity
      linarith)
  have hX := Real.log_nonneg hx
  have hbound : 1 + Real.log (1 + U / D ^ 4) ≤
      (3 + Real.log (1+a)) * (1 + Real.log x) := by
    rw [hratio]
    nlinarith only [hlog, hX, mul_nonneg haL hX]
  change D ^ 3 * (1 + Real.log (1 + U/D^4)) ≤ cD^3 * (3 + Real.log (1+a)) * _
  rw [oneDateGoodInformation, ite_eq_right (not_le.mpr hcross)]
  change _ ≤ cD^3 * (3 + Real.log (1+a)) * (B^(69/32 : ℝ) * (x^(-3/4 : ℝ) * (1+Real.log x)))
  refine (mul_le_mul_of_nonneg_left hbound (by dsimp [D]; positivity)).trans_eq ?_
  rw [hD₃]
  ring

variable {N : ℕ} {Mode : Fin N → Type*} [∀ j, Fintype (Mode j)]

/-- An upper ceiling in units where the lower edge of shell `j` is `2^j`. -/
def oneDatePassiveCeiling (cU B s : ℝ) (good : Bool) : ℝ :=
  if good then cU * B * s ^ (5/3 : ℝ) else cU * (B * s)

/-- The cutoff through which the good component has all but 32 particles. -/
def oneDatePassiveCheapCutoff (cD B s : ℝ) : ℝ := cD * B * s ^ (-1/4 : ℝ)

/-- The support used for the passive rank. Below the crossover the full
energy ceiling suffices. -/
def oneDatePassiveSupport (price : (Σ j, Mode j) → ℝ) (cU cD B s : ℝ) (good : Bool) :
    Finset ((Σ j, Mode j) → ℕ) := by
  classical
  let U := oneDatePassiveCeiling cU B s good
  exact if good ∧ oneDateCrossover B < s then
    oneDatePassiveOccupations price U (oneDatePassiveCheapCutoff cD B s) 32
    else affordableOccupations price U

/-- The passive rank bound has one constant for all apertures, means, dyads,
site families, and prices with the stated fixed bounds. -/
theorem oneDatePassive_log_card_le_profile {cU cD C Csites p : ℝ}
    (hU : 1 ≤ cU) (hD : 1 ≤ cD) (hC : 0 ≤ C) (hCs : 0 ≤ Csites) (hp : 0 ≤ p) :
    ∃ K ≥ 0, ∀ {B m s : ℝ} (good : Bool) {N : ℕ} {Mode : Fin N → Type}
      [∀ j, Fintype (Mode j)] (price : (Σ j, Mode j) → ℝ),
      1 ≤ B → 1 ≤ m → 1 ≤ s →
      (∀ (j : Fin N) i, (2 : ℝ) ^ (j : ℕ) ≤ price ⟨j, i⟩) →
      (∀ j, (Fintype.card (Mode j) : ℝ) ≤ C * ((2 : ℝ) ^ (j : ℕ)) ^ 3) →
      (Fintype.card (Σ j, Mode j) : ℝ) ≤ Csites * (2+B+m+s)^p →
      Real.log ((oneDatePassiveSupport price cU cD B s good).card : ℝ) ≤
        K * oneDateComponentProfile B m good s := by
  let Kf := (1+50*C) * cU^(3/4 : ℝ)
  let Kg := (1+2*C) * cD ^ 3 * (3 + Real.log (1+cU/cD^4))
  let Ke := 32 * (Real.log (2+Csites) + 4*p) + 1
  have hcU := zero_lt_one.trans_le hU
  have hcD := zero_lt_one.trans_le hD
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hKg : 0 ≤ Kg := by
    have hl : 0 ≤ Real.log (1+cU/cD^4) := Real.log_nonneg (by linarith [show 0 ≤ cU/cD^4 by positivity])
    dsimp [Kg]
    positivity
  have hKe : 0 ≤ Ke := by
    have hl : 0 ≤ Real.log (2+Csites) := Real.log_nonneg (by linarith)
    dsimp [Ke]
    positivity
  let K := Kf + Kg + Ke
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro B m s good n Mode' _ price hb hm hs hprice hcard hsite
  let Z := 2+B+m+s
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hs₀ := zero_lt_one.trans_le hs
  have hZ₄ : 1 ≤ Z^(1/4 : ℝ) := Real.one_le_rpow hZ (by norm_num)
  have he : (32 : ℝ) * Real.log (2 + Fintype.card (Σ j, Mode' j)) + 1 ≤ Ke * Z^(1/4 : ℝ) := by
    have hl := passive_log_polynomial hZ hCs hp (Nat.cast_nonneg _) hsite
    dsimp only [Ke]
    nlinarith only [hl, hZ₄]
  have hfullFalse : 1 ≤ cU * (B*s) := one_le_mul_of_one_le_of_one_le hU (one_le_mul_of_one_le_of_one_le hb hs)
  have hfullTrue : 1 ≤ cU*B*s^(5/3 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU hb)
      (Real.one_le_rpow hs (by norm_num))
  have hcombine {l f : ℝ} (hf : 0 ≤ f) (hl : l ≤ Kf * f) : l ≤ K * (Z^(1/4 : ℝ) + f) := by
    calc
      _ ≤ K * f := hl.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hf)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hZ₄]) hK
  cases good with
  | false =>
    simp only [oneDatePassiveSupport, Bool.false_eq_true, false_and, ite_false, oneDatePassiveCeiling,
      oneDateComponentProfile]
    apply hcombine (by positivity)
    have hc := oneDatePassive_log_card_le hfullFalse hC hprice hcard
    refine hc.trans_eq ?_
    rw [Real.mul_rpow hcU.le (by positivity), mul_assoc]
  | true =>
    simp only [oneDatePassiveSupport, true_and, oneDatePassiveCeiling, oneDateComponentProfile, ite_true]
    by_cases hcross : oneDateCrossover B < s
    · rw [ite_eq_left hcross]
      let D := oneDatePassiveCheapCutoff cD B s
      let U := cU * B * s ^ (5/3 : ℝ)
      let f := oneDateGoodInformation B s
      have hf : 0 ≤ f := by
        simp only [f, oneDateGoodInformation, ite_eq_right (not_le.mpr hcross)]
        have hlog := Real.log_nonneg ((one_le_div (Real.rpow_pos_of_pos hb₀ _)).mpr hcross.le)
        exact mul_nonneg (Real.rpow_nonneg hb₀.le _)
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hs₀.le (Real.rpow_nonneg hb₀.le _)) _)
            (add_nonneg zero_le_one hlog))
      have hmain := good_above_crossover hb hs hU hD hcross
      have hc := oneDatePassive_log_card_le_with_exceptions (zero_lt_one.trans_le hfullTrue) hC hprice hcard 32
        (D := D)
      change _ ≤ (if 1 ≤ D then (1+2*C)*D^3*(1+Real.log (1+U/D^4)) else 0) +
        32 * Real.log (2 + Fintype.card (Σ j, Mode' j)) + 1 at hc
      have hterm : (if 1 ≤ D then (1+2*C)*D^3*(1+Real.log (1+U/D^4)) else 0) ≤ Kg * f := by
        split_ifs
        · calc
            _ = (1+2*C)*(D^3*(1+Real.log (1+U/D^4))) := by ring
            _ ≤ _ := (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq
              (by dsimp [Kg, f]; ring)
        · exact mul_nonneg hKg hf
      change _ ≤ K * (Z^(1/4 : ℝ) + f)
      have hupper : Real.log ((oneDatePassiveOccupations price U D 32).card : ℝ) ≤
          Ke * Z^(1/4 : ℝ) + Kg*f := by linarith only [hc, hterm, he]
      refine hupper.trans ?_
      dsimp only [K]
      have hZq := zero_le_one.trans hZ₄
      nlinarith only [mul_nonneg hKf hZq, mul_nonneg hKf hf,
        mul_nonneg hKg hZq, mul_nonneg hKe hf]
    · rw [ite_eq_right hcross, oneDateGoodInformation_below hb₀ hs₀.le (le_of_not_gt hcross)]
      apply hcombine (by positivity)
      have hc := oneDatePassive_log_card_le hfullTrue hC hprice hcard
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hcU.le hb₀.le,
        ← Real.rpow_mul hs₀.le, show (5/3 : ℝ)*(3/4) = 5/4 by norm_num] at hc
      exact hc.trans_eq (by dsimp [Kf]; ring)

/-- Compress an actual state whose full mass reads on the occupation span.
The entropy is the entropy of the original state on the passive factor. -/
theorem oneDatePassive_entropy_of_support {ι : Type} {H : Hilbert} (J : Finset ι)
    (V : Iso (Register ↥J) H) (σ : State H) (hσ : σ.read (projector V) = 1) :
    ∃ a, EntropyRead σ a ∧ a ≤ Real.log J.card := by
  obtain ⟨v, hv⟩ := compressedState_of_read_projector V σ hσ
  have ha := finiteEntropy v
  refine ⟨entropy v, (EntropyRead_isometry V hv _).mpr ha, ?_⟩
  have hu := entropy_le_log_rank ha
  change entropy v ≤ Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥J)) at hu
  rwa [finrank_euclideanSpace, Fintype.card_coe] at hu

private theorem passive_marked_error_le {Z : ℝ} (hZ : 1 ≤ Z) :
    Z^(3/16 : ℝ) * Real.log Z + 1 ≤ 17 * Z^(1/4 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hl := Real.log_le_rpow_div hZ₀.le (by norm_num : (0 : ℝ) < 1/16)
  have hr := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hZ₀.le (3/16 : ℝ))
  have he : Z^(3/16 : ℝ) * (Z^(1/16 : ℝ) / (1/16 : ℝ)) = 16 * Z^(1/4 : ℝ) := by
    rw [show (1/16 : ℝ) = 16⁻¹ by norm_num, div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add hZ₀,
      show (3/16 : ℝ) + 16⁻¹ = 1/4 by norm_num, mul_comm]
  rw [he] at hr
  linarith only [hr, Real.one_le_rpow hZ (by norm_num : (0 : ℝ) ≤ 1/4)]

private theorem passive_component_overhead_le {B m s : ℝ} (hB : 1 ≤ B) (hs : 1 ≤ s)
    (good : Bool) : (2+B+m+s)^(1/4 : ℝ) ≤ oneDateComponentProfile B m good s := by
  refine le_add_of_nonneg_right ?_
  cases good with
  | false => simp only [Bool.false_eq_true, ite_false]; positivity
  | true =>
    have hb := zero_lt_one.trans_le hB
    have hs₀ := zero_lt_one.trans_le hs
    simp only [ite_true]
    by_cases h : s ≤ oneDateCrossover B
    · rw [oneDateGoodInformation_below hb hs₀.le h]; positivity
    · rw [oneDateGoodInformation, ite_eq_right h]
      have hlog := Real.log_nonneg ((one_le_div (Real.rpow_pos_of_pos hb _)).mpr (le_of_not_ge h))
      exact mul_nonneg (Real.rpow_nonneg hb.le _)
        (mul_nonneg (Real.rpow_nonneg (div_nonneg hs₀.le (Real.rpow_nonneg hb.le _)) _)
          (add_nonneg zero_le_one hlog))

/-- Read the component profile on the actual extracted joint state. The two
physical inputs are mass one of the occupation span on the pre-shear marginal
and the marked information comparison with that same marginal. -/
theorem oneDateMarkedPassive_componentInformationBound {cU cD C Csites p Cε : ℝ}
    (hU : 1 ≤ cU) (hD : 1 ≤ cD) (hC : 0 ≤ C) (hCs : 0 ≤ Csites) (hp : 0 ≤ p)
    (hε : 0 ≤ Cε) :
    ∃ K ≥ 0, ∀ {B m s : ℝ} (good : Bool) {N : ℕ} {Mode : Fin N → Type}
      [∀ j, Fintype (Mode j)] (price : (Σ j, Mode j) → ℝ),
      1 ≤ B → 1 ≤ m → 1 ≤ s →
      (∀ (j : Fin N) i, (2 : ℝ) ^ (j : ℕ) ≤ price ⟨j, i⟩) →
      (∀ j, (Fintype.card (Mode j) : ℝ) ≤ C * ((2 : ℝ) ^ (j : ℕ)) ^ 3) →
      (Fintype.card (Σ j, Mode j) : ℝ) ≤ Csites * (2+B+m+s)^p →
      ∀ {L R E H : Hilbert} {n : ℕ} (Y : Split (Dits n) R E)
        (Λ : Channel L E) (P : Channel L H) (ω : State L) (τ : State E) (σ : State H)
        (V : Iso (Register ↥(oneDatePassiveSupport price cU cD B s good)) H) (I : ℝ≥0∞),
      Reduced P.pull ω σ → σ.read (projector V) = 1 →
      Reduced Λ.pull ω τ → Comm.quantumInfo Y τ I →
      (∀ a, Reduced P.pull ω σ → Reduced Λ.pull ω τ → Comm.quantumInfo Y τ I →
        EntropyRead σ a →
        I ≤ ENNReal.ofReal (2*a + Cε * ((2+B+m+s)^(3/16 : ℝ) * Real.log (2+B+m+s) + 1))) →
      I ≤ ENNReal.ofReal (K * oneDateComponentProfile B m good s) := by
  obtain ⟨Kr, hKr, hcount⟩ := oneDatePassive_log_card_le_profile hU hD hC hCs hp
  refine ⟨2*Kr+17*Cε, by positivity, ?_⟩
  intro B m s good N Mode _ price hb hm hs hprice hcard hsize L R E H n Y Λ P ω τ σ V I
    hσ hsupport hτ hI hmarked
  let Z := 2+B+m+s
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith
  obtain ⟨a, ha, har⟩ := oneDatePassive_entropy_of_support _ V σ hsupport
  have hr := har.trans (hcount good price hb hm hs hprice hcard hsize)
  have ho : Z^(1/4 : ℝ) ≤ oneDateComponentProfile B m good s :=
    passive_component_overhead_le hb hs good
  have he := (passive_marked_error_le hZ).trans (mul_le_mul_of_nonneg_left ho (by norm_num))
  refine (hmarked a hσ hτ hI ha).trans (ENNReal.ofReal_le_ofReal ?_)
  change 2*a+Cε*(Z^(3/16 : ℝ)*Real.log Z + 1) ≤ _
  nlinarith only [hr, mul_le_mul_of_nonneg_left he hε]

end QG.Scalar.Laboratory
