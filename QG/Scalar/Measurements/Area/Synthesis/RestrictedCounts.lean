import QG.Scalar.Measurements.Area.Synthesis.RestrictedCardinality
import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyRates

/-! Uniform degree, dimension and coefficient bounds for the physical
restricted pairs at the common choices of radius and shell count. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records
open QG.Scalar.Measurements.Area.LowBlock
open scoped Classical

namespace QG.Scalar.Measurements.Area.Synthesis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 768

open private mixedNormalization from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice

def RestrictedCounts (c : Constants) (cut : ShearCut) (C K : ℕ) (H : ℝ)
    (q : ℕ) (a : ℝ) (k : ℕ) : Prop :=
  let m := ⌈a^8⌉₊
  let M := ⌈a^16⌉₊
  let d := jointDegree m
  let J := ⌈a^1024⌉₊
  let R := a^4096
  let N := ⌈R^3⌉₊
  let X := Real.exp (R/128)
  let B := Real.exp (((m : ℝ)+2+1/64)*R)
  let Y := X*B
  let T := Component × CartIndex d × CartIndex d
  let ι := ↥(degreeLines ⌊a⌋₊) × T
  let ξ := Fin k × Fin J × ProbeIndex (probeDegree d N C)
  2 ≤ a ∧ 100000 ≤ R ∧ a^400 ≤ R ∧ a ≤ Real.sqrt R ∧ R ≤ a^q ∧ K ≤ N ∧
  (d : ℝ) ≤ R ∧ |2*mixedNormalization c| ≤ Real.exp R ∧ (cut.first : ℝ) ≤ R/2 ∧
  Fintype.card (OrbitIndex d M ⊕ (Option T × Fin (M+1))) < J ∧
  (Fintype.card (Fin k × Fin J) : ℝ)*(4*Real.log R) ≤ Real.sqrt R ∧
  (J : ℝ)*(H*2^(3*d)) ≤ X ∧
  (J : ℝ)*(36*planePrice*Real.exp (-R^2)) ≤ Real.exp (-(a^16*R)) ∧
  4*(k : ℝ)*(Fintype.card ι : ℝ) + (Fintype.card ξ : ℝ) ≤ a^q ∧
  2*(Fintype.card ι : ℝ) ≤ a^q ∧
  2*(Fintype.card ι : ℝ)*c.hbar*X*Y ≤ Real.exp (((m : ℝ)+2+1/16)*R)

theorem eventually_restrictedCounts (c : Constants) (cut : ShearCut) (C K : ℕ)
    (H : ℝ) (hH : 0 < H) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ a : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ a →
      RestrictedCounts c cut C K H q a k := by
  let q := 5000+3*(12290*C+55)
  refine ⟨q, by dsimp [q]; omega, ?_⟩
  filter_upwards [eventually_ge_atTop (100000 : ℝ), eventually_ge_atTop (K : ℝ),
    eventually_ge_atTop |2*mixedNormalization c|, eventually_ge_atTop (2*(cut.first : ℝ)),
    slot_family_poly_exp H 1026, slot_family_poly_exp (36*planePrice) 1026,
    slot_family_poly_exp (2*c.hbar) 311] with a haBig hKa hMix hFirst hHexp hPlane hHbar
  intro k hk
  unfold RestrictedCounts
  intro m M d J R N X B Y T ι ξ
  have ha : 2 ≤ a := by linarith only [haBig]
  have hA : 1 ≤ a := by linarith only [ha]
  have ha₀ : 0 ≤ a := zero_le_one.trans hA
  have hP {n p : ℕ} (h : n ≤ p) : a^n ≤ a^p := pow_le_pow_right₀ hA h
  have hBase {n : ℕ} {F : ℝ} (h : F ≤ 2^n) : F ≤ a^n :=
    h.trans (pow_le_pow_left₀ (by norm_num) ha _)
  have haR : a ≤ R := le_self_pow₀ hA (by decide)
  have hR₀ : 0 ≤ R := ha₀.trans haR
  have hR₁ : 1 ≤ R := hA.trans haR
  have hJ : (J : ℝ) ≤ a^1026 := restricted_J_bound ha
  have hD : (d : ℝ)+1 ≤ a^50 := restricted_degree_bound ha
  obtain ⟨hOrbit, hι, hCount, hPairs⟩ := restricted_index_counts ha C k hk
  have hSqrt : Real.sqrt R = a^2048 := by
    change Real.sqrt (a^4096) = a^2048
    rw [show (4096 : ℕ) = 2048*2 from rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hRBy (n : ℕ) (hn : n+1 ≤ 4096) (F : ℝ) (hF : F ≤ 2^n) : F*a ≤ R := by
    calc
      _ ≤ a^n*a := mul_le_mul_of_nonneg_right (hBase hF) ha₀
      _ = a^(n+1) := (pow_succ _ _).symm
      _ ≤ _ := hP hn
  have hHa : H*(J : ℝ) ≤ Real.exp a := by
    have hh := mul_le_mul_of_nonneg_left hJ hH.le
    exact hh.trans hHexp
  have hPlanea : (36*planePrice)*(J : ℝ) ≤ Real.exp a :=
    (mul_le_mul_of_nonneg_left hJ (by unfold planePrice; positivity)).trans hPlane
  have hHbara : 2*c.hbar*(Fintype.card ι : ℝ) ≤ Real.exp a :=
    (mul_le_mul_of_nonneg_left hι (mul_nonneg (by norm_num) c.quantum.le)).trans hHbar
  refine ⟨ha, haBig.trans haR, hP (by decide), ?_, hP (by dsimp [q]; omega), ?_,
    (by linarith only [hD] : (d : ℝ) ≤ a^50).trans (hP (by decide)),
    hMix.trans (haR.trans (by linarith only [Real.add_one_le_exp R])),
    by linarith only [hFirst, haR], hOrbit, ?_, ?_, ?_, hCount, hPairs, ?_⟩
  · rw [hSqrt]
    exact le_self_pow₀ hA (by decide)
  · have hKN : (K : ℝ) ≤ (N : ℝ) :=
      hKa.trans (haR.trans ((le_self_pow₀ hR₁ (by decide : (3 : ℕ) ≠ 0)).trans (Nat.le_ceil _)))
    exact_mod_cast hKN
  · have hLog : Real.log R ≤ 4096*a := by
      change Real.log (a^4096) ≤ _
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hA)]) (by norm_num)
    have h4096 : (16384 : ℝ) ≤ a^14 := hBase (by norm_num)
    have hlog₀ : 0 ≤ Real.log R := Real.log_nonneg hR₁
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hSqrt]
    calc
      _ ≤ (a*a^1026)*(4*(4096*a)) := by gcongr
      _ = 16384*a^1028 := by ring
      _ ≤ a^14*a^1028 := mul_le_mul_of_nonneg_right h4096 (by positivity)
      _ = a^1042 := by rw [← pow_add]
      _ ≤ _ := hP (by decide)
  · have hTwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have hTwoD := pow_le_pow_left₀ (by norm_num) hTwo (3*d)
    rw [← Real.exp_nat_mul] at hTwoD
    have hBudget : a + ((3*d : ℕ) : ℝ)*1 ≤ R/128 := by
      have hd' : (d : ℝ) ≤ a^50 := by linarith only [hD]
      have hA50 : a ≤ a^50 := le_self_pow₀ hA (by decide)
      have h512 : (512 : ℝ) ≤ a^9 := hBase (by norm_num)
      have hBound : 512*a^50 ≤ R := by
        calc
          _ ≤ a^9*a^50 := mul_le_mul_of_nonneg_right h512 (by positivity)
          _ = a^59 := by rw [← pow_add]
          _ ≤ _ := hP (by decide)
      push_cast
      linarith only [hd', hA50, hBound]
    calc
      _ = (H*(J : ℝ))*2^(3*d) := by ring
      _ ≤ Real.exp a * Real.exp (((3*d : ℕ) : ℝ)*1) :=
        mul_le_mul hHa hTwoD (by positivity) (Real.exp_nonneg _)
      _ ≤ X := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hBudget
  · have hRa : 2*a ≤ R := hRBy 1 (by decide) 2 (by norm_num)
    have hR16 : 2*a^16 ≤ R := by
      calc
        _ ≤ a*a^16 := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = a^17 := (pow_succ' _ _).symm
        _ ≤ _ := hP (by decide)
    have hRsq : R ≤ R^2 := le_self_pow₀ hR₁ (by decide)
    have hh := mul_le_mul_of_nonneg_right hR16 hR₀
    calc
      _ = (36*planePrice)*(J : ℝ)*Real.exp (-R^2) := by ring
      _ ≤ Real.exp a * Real.exp (-R^2) := mul_le_mul_of_nonneg_right hPlanea (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hRa, hRsq, hh])
  · have ha32 : 32*a ≤ R := hRBy 5 (by decide) 32 (by norm_num)
    calc
      _ = (2*c.hbar*(Fintype.card ι : ℝ))*(X*Y) := by ring
      _ ≤ Real.exp a * (X*Y) := mul_le_mul_of_nonneg_right hHbara (by dsimp [X, Y, B]; positivity)
      _ ≤ _ := by
        dsimp only [X, Y, B]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [ha32])

end QG.Scalar.Measurements.Area.Synthesis
