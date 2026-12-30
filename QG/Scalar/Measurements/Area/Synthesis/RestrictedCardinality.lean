import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry
import QG.Scalar.Measurements.Area.LowBlock.Restriction
import QG.Scalar.Measurements.Area.LowBlock.JointPolynomial

/-! Explicit polynomial bounds on all the finite index sets of the
restricted-pair construction. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records
open QG.Scalar.Measurements.Area.LowBlock

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

private theorem ceil_add_one_le_pow {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    (⌈a^n⌉₊ : ℝ) + 1 ≤ a^(n+2) := by
  have hA : 1 ≤ a := by linarith only [ha]
  have hp : 1 ≤ a^n := one_le_pow₀ hA
  have hq : (3 : ℝ) ≤ a^2 := (by norm_num : (3 : ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) ha 2)
  have h : (⌈a^n⌉₊ : ℝ) ≤ a^n+1 :=
    (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hA) n)).le
  calc
    _ ≤ 3*a^n := by linarith only [h, hp]
    _ ≤ a^n * a^2 := by
      rw [mul_comm (a^n)]
      exact mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem restricted_degree_bound {a : ℝ} (ha : 2 ≤ a) :
    (jointDegree ⌈a^8⌉₊ : ℝ) + 1 ≤ a^50 := by
  let m := ⌈a^8⌉₊
  have hA : 1 ≤ a := by linarith only [ha]
  have hm : (m : ℝ) ≤ a^9 := by
    have h : (m : ℝ) ≤ a^8 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a^8)).le
    calc
      _ ≤ 2*a^8 := by linarith only [h, one_le_pow₀ hA (n := 8)]
      _ ≤ a^8*a := by
        rw [mul_comm (a^8)]
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by ring
  have h45 : (m : ℝ)^5 ≤ a^45 := by
    rw [show (45 : ℕ) = 9*5 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm _
  have h27 : (27 : ℝ) ≤ a^5 := (by norm_num : (27 : ℝ) ≤ 2^5).trans
    (pow_le_pow_left₀ (by norm_num) ha 5)
  calc
    _ = 4*(m : ℝ)^5+2*(m : ℝ)+21 := by unfold jointDegree; push_cast; ring
    _ ≤ 27*a^45 := by
      linarith only [h45, hm.trans (pow_le_pow_right₀ hA (show 9 ≤ 45 by decide)),
        one_le_pow₀ hA (n := 45)]
    _ ≤ a^50 := by
      rw [show (50 : ℕ) = 5+45 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right h27 (by positivity)

theorem restricted_J_bound {a : ℝ} (ha : 2 ≤ a) :
    (⌈a^1024⌉₊ : ℝ) ≤ a^1026 :=
  (le_add_of_nonneg_right zero_le_one).trans (ceil_add_one_le_pow ha 1024)

private theorem cartIndex_card (d : ℕ) : Fintype.card (CartIndex d) = (d+1)^3 := by
  simp [CartIndex, Axis]

private theorem rotationIndex_card (d M : ℕ) :
    Fintype.card (RotationIndex d M) = (2+3*d+(M+3)+1)^9 := by
  simp [RotationIndex, Axis]

open scoped Classical in
theorem restricted_index_counts {a : ℝ} (ha : 2 ≤ a) (C : ℕ) (k : ℕ) (hk : (k : ℝ) ≤ a) :
    let d := jointDegree ⌈a^8⌉₊
    let M := ⌈a^16⌉₊
    let J := ⌈a^1024⌉₊
    let N := ⌈(a^4096)^3⌉₊
    let T := Component × CartIndex d × CartIndex d
    let ι := ↥(degreeLines ⌊a⌋₊) × T
    let ξ := Fin k × Fin J × ProbeIndex (probeDegree d N C)
    Fintype.card (OrbitIndex d M ⊕ (Option T × Fin (M+1))) < J ∧
    (Fintype.card ι : ℝ) ≤ a^311 ∧
    4*(k : ℝ)*(Fintype.card ι : ℝ) + (Fintype.card ξ : ℝ) ≤ a^(5000+3*(12290*C+55)) ∧
    2*(Fintype.card ι : ℝ) ≤ a^(5000+3*(12290*C+55)) := by
  intro d M J N T ι ξ
  have hA : 1 ≤ a := by linarith only [ha]
  have ha₀ : 0 ≤ a := zero_le_one.trans hA
  have hPow {n p : ℕ} (h : n ≤ p) : a^n ≤ a^p := pow_le_pow_right₀ hA h
  have hBase {n : ℕ} {B : ℝ} (h : B ≤ 2^n) : B ≤ a^n :=
    h.trans (pow_le_pow_left₀ (by norm_num) ha _)
  have hd : (d : ℝ)+1 ≤ a^50 := restricted_degree_bound ha
  have hM : (M : ℝ)+1 ≤ a^18 := ceil_add_one_le_pow ha 16
  have hJ : (J : ℝ) ≤ a^1026 := restricted_J_bound ha
  have hN : (N : ℝ) ≤ a^12290 := by
    change (⌈(a^4096)^3⌉₊ : ℝ) ≤ _
    rw [← pow_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (ceil_add_one_le_pow ha 12288)
  have hT : (Fintype.card T : ℝ) ≤ a^304 := by
    calc
      _ = 10*((d : ℝ)+1)^6 := by
        simp only [T, Fintype.card_prod, cartIndex_card, show Fintype.card Component = 10 by decide,
          Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
        ring
      _ ≤ a^4*(a^50)^6 :=
        mul_le_mul (hBase (by norm_num : (10 : ℝ) ≤ 2^4))
          (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hι : (Fintype.card ι : ℝ) ≤ a^311 := by
    calc
      _ ≤ (18*a^2)*a^304 := by
        simp only [ι, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
        exact mul_le_mul (slot_degreeLines_card hA) hT (by positivity) (by positivity)
      _ ≤ (a^5*a^2)*a^304 := by
        gcongr
        exact hBase (by norm_num)
      _ = _ := by rw [← pow_add, ← pow_add]
  have hA18 : (18 : ℝ) ≤ a^5 := hBase (by norm_num)
  have hRowM : ((degreeLines M).card : ℝ) ≤ a^41 := by
    have hM₁ : 1 ≤ (M : ℝ) := (one_le_pow₀ hA (n := 16)).trans (Nat.le_ceil _)
    have hb : ((degreeLines M).card : ℝ) ≤ 18*(M : ℝ)^2 := by
      simpa only [Nat.floor_natCast] using slot_degreeLines_card hM₁
    calc
      _ ≤ 18*(M : ℝ)^2 := hb
      _ ≤ a^5*(a^18)^2 := mul_le_mul hA18
        (pow_le_pow_left₀ (by positivity) (by linarith only [hM]) _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have hRotBase : (2+3*(d : ℝ)+((M : ℝ)+3)+1) ≤ a^54 := by
    have hp : (M : ℝ) ≤ a^50 := (by linarith only [hM] : (M : ℝ) ≤ a^18).trans (hPow (by decide))
    calc
      _ ≤ 10*a^50 := by linarith only [hd, hp, one_le_pow₀ hA (n := 50)]
      _ ≤ a^4*a^50 := mul_le_mul_of_nonneg_right (hBase (by norm_num)) (by positivity)
      _ = _ := by rw [← pow_add]
  have hOrbit : (Fintype.card (OrbitIndex d M) : ℝ) ≤ a^718 := by
    have hAx : Fintype.card Axis = 3 := by decide
    have hCard : (Fintype.card (OrbitIndex d M) : ℝ) =
        18*((d : ℝ)+1)^3*((M : ℝ)+1)^2*((degreeLines M).card : ℝ)*
          (2+3*(d : ℝ)+((M : ℝ)+3)+1)^9 := by
      simp only [OrbitIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hAx,
        Fintype.card_bool, cartIndex_card, rotationIndex_card, Nat.cast_ofNat, Nat.cast_add,
        Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
      ring
    rw [hCard]
    calc
      _ ≤ a^5*(a^50)^3*(a^18)^2*a^41*(a^54)^9 := by
        gcongr
      _ = _ := by simp only [← pow_mul, ← pow_add]
  have hOpt : (Fintype.card (Option T × Fin (M+1)) : ℝ) ≤ a^323 := by
    calc
      _ = ((Fintype.card T : ℝ)+1)*((M : ℝ)+1) := by
        simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
      _ ≤ (a^305)*(a^18) := by
        refine mul_le_mul ?_ hM (by positivity) (by positivity)
        calc
          _ ≤ 2*a^304 := by linarith only [hT, one_le_pow₀ hA (n := 304)]
          _ ≤ a*a^304 := mul_le_mul_of_nonneg_right ha (by positivity)
          _ = _ := by rw [← pow_succ']
      _ = _ := by rw [← pow_add]
  let p := 12290*C+55
  have hProbe : (probeDegree d N C : ℝ)+1 ≤ a^p := by
    have hn : (N : ℝ)^C ≤ a^(12290*C) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hN _
    have h₁ : (d : ℝ) ≤ a^(12290*C+50) :=
      (by linarith only [hd] : (d : ℝ) ≤ a^50).trans (hPow (by omega))
    have h₂ : (N : ℝ)^C ≤ a^(12290*C+50) := hn.trans (hPow (by omega))
    calc
      _ = 3+3*(d : ℝ)+2*(N : ℝ)^C := by unfold probeDegree; push_cast; ring
      _ ≤ 8*a^(12290*C+50) := by
        linarith only [h₁, h₂, one_le_pow₀ hA (n := 12290*C+50)]
      _ ≤ a^5*a^(12290*C+50) := mul_le_mul_of_nonneg_right (hBase (by norm_num)) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hξ : (Fintype.card ξ : ℝ) ≤ a^(1032+3*p) := by
    have hCard : (Fintype.card ξ : ℝ) =
        (k : ℝ)*(J : ℝ)*20*((probeDegree d N C : ℝ)+1)^3 := by
      simp only [ξ, ProbeIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, cartIndex_card,
        show Fintype.card Component = 10 by decide, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
        Nat.cast_pow, Nat.cast_mul]
      ring
    rw [hCard]
    calc
      _ ≤ a*a^1026*a^5*(a^p)^3 := by
        have h20 : (20 : ℝ) ≤ a^5 := hBase (by norm_num)
        gcongr
      _ = _ := by rw [← pow_mul, mul_comm p, ← pow_succ', ← pow_add, ← pow_add]
  refine ⟨?_, hι, ?_, ?_⟩
  · have hLt : (Fintype.card (OrbitIndex d M ⊕ (Option T × Fin (M+1))) : ℝ) < (J : ℝ) := by
      calc
        _ ≤ 2*a^718 := by
          simp only [Fintype.card_sum, Nat.cast_add]
          linarith only [hOrbit, hOpt.trans (hPow (show 323 ≤ 718 by decide))]
        _ ≤ a*a^718 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = a^719 := (pow_succ' _ _).symm
        _ < a^1024 := pow_lt_pow_right₀ (by linarith only [ha]) (by decide)
        _ ≤ (J : ℝ) := Nat.le_ceil _
    exact_mod_cast hLt
  · have hSmall : 4*(k : ℝ)*(Fintype.card ι : ℝ) ≤ a^314 := by
      calc
        _ ≤ a^2*a*a^311 := by
          have h4 : (4 : ℝ) ≤ a^2 := hBase (by norm_num)
          gcongr
        _ = _ := by rw [← pow_succ, ← pow_add]
    calc
      _ ≤ 2*a^(1032+3*p) := by
        linarith only [hSmall.trans (hPow (by omega : 314 ≤ 1032+3*p)), hξ]
      _ ≤ a^(5000+3*(12290*C+55)) := by
        calc
          _ ≤ a*a^(1032+3*p) := mul_le_mul_of_nonneg_right ha (by positivity)
          _ = a^(1032+3*p+1) := (pow_succ' _ _).symm
          _ ≤ _ := hPow (by dsimp [p]; omega)
  · calc
      _ ≤ a*a^311 := mul_le_mul ha hι (by positivity) ha₀
      _ = a^312 := (pow_succ' _ _).symm
      _ ≤ _ := hPow (by omega)

end QG.Scalar.Measurements.Area.Synthesis
