import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateCodes
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFillingFamilies

/-! Row and moment counts and the logarithmic budget of the joint private code. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Binding.PrivateBudget

open QG.Canonical.BindingRanges (scale)
open MovingFillingFamilies (RowCell midpoint_bounds index_bound)

/-- At each scale the dyad and the mesh index both obey polynomial bounds. The
representative fixes the sign, leaving the two choices of parity. -/
theorem row_count_le (m : ℕ) :
    let J := 5*(m+1)^4
    Nat.card (RowCell m) ≤ 2*(J+1)*(2*J^3+1) := by
  let J := 5*(m+1)^4
  let K := 2*J^3
  have hradius (z : RowCell m) : r z.val.dyad ≤ (J : ℝ) := by
    have h := midpoint_bounds z.val
    rw [z.property.2.1] at h
    have hJ : (J : ℝ) = 5*((m : ℝ)+1)^4 := by
      unfold J
      push_cast
      rfl
    linarith only [h.1, h.2, hJ]
  have hdyad (z : RowCell m) : z.val.dyad ≤ J := by
    have hn : (z.val.dyad : ℝ) ≤ r z.val.dyad := by
      unfold r
      exact_mod_cast (Nat.lt_pow_self (n := z.val.dyad) (by decide : 1 < (2 : ℕ))).le
    exact_mod_cast hn.trans (hradius z)
  have hindex (z : RowCell m) : z.val.index ≤ K := by
    have hpow := pow_le_pow_left₀ (show 0 ≤ r z.val.dyad by unfold r; positivity) (hradius z) 3
    have hi := (index_bound z.val z.property.2.2).le.trans
      (mul_le_mul_of_nonneg_left hpow (by norm_num))
    exact_mod_cast hi
  let e (z : RowCell m) : Fin (J + 1) × Bool × Fin (K + 1) :=
    (⟨z.val.dyad, Nat.lt_succ_of_le (hdyad z)⟩, z.val.parity,
      ⟨z.val.index, Nat.lt_succ_of_le (hindex z)⟩)
  have he : Function.Injective e := by
    intro z w h
    have hd : z.val.dyad = w.val.dyad :=
      congrArg (fun p : Fin (J + 1) × Bool × Fin (K + 1) => p.1.val) h
    have hp : z.val.parity = w.val.parity :=
      congrArg (fun p : Fin (J + 1) × Bool × Fin (K + 1) => p.2.1) h
    have hi : z.val.index = w.val.index :=
      congrArg (fun p : Fin (J + 1) × Bool × Fin (K + 1) => p.2.2.val) h
    have hs := z.property.1.trans w.property.1.symm
    apply Subtype.ext
    exact QG.Canonical.MovingProduct.Cell.mk.injEq _ _ _ _ _ _ _ _ ▸
      show z.val.dyad = w.val.dyad ∧ z.val.positive = w.val.positive ∧
        z.val.parity = w.val.parity ∧ z.val.index = w.val.index from ⟨hd,hs,hp,hi⟩
  have hc := Nat.card_le_card_of_injective e he
  change Nat.card (RowCell m) ≤ 2*(J+1)*(K+1)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hc

theorem moment_count_le (k : ℕ) :
    Fintype.card (PrivateTaylor.Moment k) ≤ (k+1)*3^k := by
  simp only [PrivateTaylor.Moment, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  calc
    ∑ r : Fin (k+1), 3^r.val ≤ ∑ _r : Fin (k+1), 3^k :=
      Finset.sum_le_sum fun r _ => pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) (Nat.le_of_lt_succ r.isLt)
    _ = _ := by simp

private theorem index_le_scale {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ≤ scale m := by
  have h := pow_le_pow_right₀ (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m) (by decide : 1 ≤ 4)
  simpa only [pow_one, scale] using h

private theorem le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

private theorem row_count_exp {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card (RowCell m) : ℝ) ≤ Real.exp (330 * scale m) := by
  let a := scale m
  let J := 5 * ((m : ℝ) + 1)^4
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have ha : 1 ≤ a := hm'.trans (index_le_scale hm)
  have hJ : J + 1 ≤ 81*a := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) + 1)
      (show (m : ℝ) + 1 ≤ 2*(m : ℝ) by linarith only [hm']) 4
    have hp' : ((2 : ℝ)*(m : ℝ))^4 = 16*a := by dsimp only [a, scale]; ring
    rw [hp'] at hp
    dsimp only [J]
    linarith only [hp, ha]
  have hJ0 : 0 ≤ J := by dsimp only [J]; positivity
  have hK : 2*J^3+1 ≤ 3*(J+1)^3 := by
    have hp := pow_le_pow_left₀ hJ0 (show J ≤ J+1 by linarith) 3
    have h1 := one_le_pow₀ (show 1 ≤ J+1 by linarith only [hJ0]) (n := 3)
    linarith only [hp, h1]
  have hnum : (Nat.card (RowCell m) : ℝ) ≤ 2*(J+1)*(2*J^3+1) := by
    dsimp only [J]
    have h := row_count_le m
    dsimp only at h
    exact_mod_cast h
  calc
    _ ≤ 2*(J+1)*(2*J^3+1) := hnum
    _ ≤ 2*(J+1)*(3*(J+1)^3) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = 6*(J+1)^4 := by ring
    _ ≤ Real.exp (6*a) * (Real.exp (81*a))^4 := by
      have hfirst := (show (6 : ℝ) ≤ 6*a by linarith only [ha]).trans (le_exp _)
      have hsecond := pow_le_pow_left₀ (by positivity : 0 ≤ J+1) (hJ.trans (le_exp _)) 4
      exact mul_le_mul hfirst hsecond (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (330*a) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem moment_count_exp {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m+1) :
    (Fintype.card (PrivateTaylor.Moment k) : ℝ) ≤ Real.exp (9 * scale m) := by
  let a := scale m
  have ha : 1 ≤ a := (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m).trans (index_le_scale hm)
  have hkM : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
  have hka : (k : ℝ) ≤ 2*a := by linarith only [hkM, index_le_scale hm, ha]
  have hkplus : (k : ℝ) + 1 ≤ 3*a := by linarith only [hka, ha]
  have hpow : (3 : ℝ)^k ≤ Real.exp (6*a) := by
    calc
      _ ≤ (Real.exp 3)^k := pow_le_pow_left₀ (by norm_num) (le_exp 3) k
      _ = Real.exp ((k : ℝ)*3) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hka])
  calc
    _ ≤ ((k : ℝ)+1)*3^k := by exact_mod_cast moment_count_le k
    _ ≤ Real.exp (3*a) * Real.exp (6*a) :=
      mul_le_mul (hkplus.trans (le_exp _)) hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (9*a) := by rw [← Real.exp_add]; congr 1; ring

private theorem mesh_count_exp {a : ℝ} (ha : 1 ≤ a) :
    ((⌈4*a*Real.exp a⌉₊+2 : ℕ) : ℝ) ≤ Real.exp (8*a) := by
  have ha0 := zero_le_one.trans ha
  have hE : 1 ≤ a * Real.exp a :=
    (Real.one_le_exp ha0).trans (le_mul_of_one_le_left (Real.exp_nonneg _) ha)
  rw [Nat.cast_add, Nat.cast_ofNat]
  calc
    _ ≤ 4*a*Real.exp a+3 := by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*a*Real.exp a)]
    _ ≤ (7*a)*Real.exp a := by linarith only [hE]
    _ ≤ Real.exp (7*a)*Real.exp a := mul_le_mul_of_nonneg_right (le_exp _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem cost_le (c t b d : ℕ) :
    PrivateCodes.cost c t b d ≤ d * (c*t^2 + (4*(t^2+b)+1)^2) := by
  unfold PrivateCodes.cost
  calc
    _ ≤ c*(t*(t*d)) + d*(4*(t*t+b)+1)^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    _ = _ := by ring

/-- All moment orders through `m+1` use only a fixed exponential in the
linear scale as multiplicative overhead over the letter count. -/
theorem cost_le_exp {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m+1) (d : ℕ) :
    let a := scale m
    (PrivateCodes.cost (Nat.card (RowCell m)) (Fintype.card (PrivateTaylor.Moment k))
      (⌈4 * a * Real.exp a⌉₊ + 2) d : ℝ) ≤ (d : ℝ) * Real.exp (1402*a) := by
  let a := scale m
  let c := Nat.card (RowCell m)
  let t := Fintype.card (PrivateTaylor.Moment k)
  let b := ⌈4*a*Real.exp a⌉₊+2
  let M := Real.exp (330*a)
  have ha : 1 ≤ a := (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m).trans (index_le_scale hm)
  have ha0 := zero_le_one.trans ha
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM0 := zero_le_one.trans hM
  have hc : (c : ℝ) ≤ M := row_count_exp hm
  have ht : (t : ℝ) ≤ M := (moment_count_exp hm hk).trans
    (Real.exp_le_exp.mpr (by linarith only [ha0]))
  have hb : (b : ℝ) ≤ M := (mesh_count_exp ha).trans
    (Real.exp_le_exp.mpr (by linarith only [ha0]))
  have hct : (c : ℝ)*(t : ℝ)^2 ≤ M^3 := by
    calc
      _ ≤ M*M^2 := mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) (by positivity) hM0
      _ = _ := by ring
  have htb : 4*((t : ℝ)^2+b)+1 ≤ 9*M^2 := by
    have ht2 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
    have hMb : M ≤ M^2 := by simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : 1 ≤ 2)
    have hM2 := one_le_pow₀ hM (n := 2)
    linarith only [ht2, hb, hMb, hM2]
  have hsum : (c : ℝ)*(t : ℝ)^2 + (4*((t : ℝ)^2+b)+1)^2 ≤ Real.exp (1402*a) := by
    calc
      _ ≤ M^3 + (9*M^2)^2 := add_le_add hct (pow_le_pow_left₀ (by positivity) htb 2)
      _ ≤ 82*M^4 := by nlinarith only [pow_le_pow_right₀ hM (by decide : 3 ≤ 4)]
      _ ≤ Real.exp (82*a)*M^4 :=
        mul_le_mul_of_nonneg_right ((show (82 : ℝ) ≤ 82*a by linarith only [ha]).trans (le_exp _))
          (by positivity)
      _ = _ := by
        dsimp only [M]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
  have hcap : (PrivateCodes.cost c t b d : ℝ) ≤
      (d : ℝ)*((c : ℝ)*(t : ℝ)^2 + (4*((t : ℝ)^2+b)+1)^2) := by
    exact_mod_cast cost_le c t b d
  exact hcap.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- One floor for the entire row and all indicated degrees, dimensions and
positive logarithmic margins. -/
theorem eventually_cost_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let a := scale m
      ∀ k ≤ m+1, ∀ d D : ℕ, 0 < d → 0 < D →
        Real.log d + ε*a^2 ≤ Real.log D →
        PrivateCodes.cost (Nat.card (RowCell m)) (Fintype.card (PrivateTaylor.Moment k))
          (⌈4*a*Real.exp a⌉₊+2) d < D := by
  obtain ⟨floor, hfloor⟩ := exists_nat_gt (1402 / ε)
  filter_upwards [eventually_ge_atTop (max 1 floor)] with m hm
  dsimp only
  intro k hk d D hd hD hlogs
  let a := scale m
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmR : (floor : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right _ _).trans hm)
  have ha : 0 < a := lt_of_lt_of_le (Nat.cast_pos.mpr hm1) (index_le_scale hm1)
  have hgap : (1402 : ℝ) < ε*a := by
    have hcut := (div_lt_iff₀ hε).mp hfloor
    rw [mul_comm (floor : ℝ)] at hcut
    exact hcut.trans_le (mul_le_mul_of_nonneg_left (hmR.trans (index_le_scale hm1)) hε.le)
  have hsmall : (1402 : ℝ)*a < ε*a^2 := by nlinarith only [mul_lt_mul_of_pos_right hgap ha]
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hc : (PrivateCodes.cost (Nat.card (RowCell m)) (Fintype.card (PrivateTaylor.Moment k))
      (⌈4*a*Real.exp a⌉₊+2) d : ℝ) < (D : ℝ) := by
    calc
      _ ≤ (d : ℝ) * Real.exp (1402*a) := cost_le_exp hm1 hk d
      _ = Real.exp (Real.log d + 1402*a) := by rw [Real.exp_add, Real.exp_log hdR]
      _ < Real.exp (Real.log D) := Real.exp_lt_exp.mpr
        ((add_lt_add_right hsmall (Real.log d)).trans_le hlogs)
      _ = _ := Real.exp_log hDR
  exact_mod_cast hc


end QG.Scalar.Binding.PrivateBudget
