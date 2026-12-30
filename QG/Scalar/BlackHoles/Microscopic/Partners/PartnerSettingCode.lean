import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout
import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Data.Nat.Digits.Lemmas

/-! Use the two actual setting coordinates to select an injective
fixed-length spectral code within each dyad. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open QG.Canonical.PartnerPorts

private def settingRadix (j : ℕ) : ℕ := ⌊3 * r j⌋₊ + 1

/-- Mixed-radix packing of the two nonnegative grid addresses
from the clock's actual mass and subweight coordinates. -/
def partnerSettingCode (S : Schedule) (s : IdleLaw.Setting) : ℕ :=
  ⌊s.2.1 / weight S s.1⌋₊ * settingRadix s.1 + ⌊s.2.2 / S.ζ s.1⌋₊

private theorem weight_one_le (S : Schedule) (j : ℕ) : 1 ≤ weight S j := by
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hg : 1 ≤ gain S j := Real.one_le_rpow hr (by positivity)
  exact one_le_pow₀ hg

private theorem activeKey_setting_addresses {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : IdleLaw.Setting} (hs : QG.Canonical.BH.IdleLaw.activeKey B s)
    (hζ : 0 < B.clock.s.ζ s.1) :
    s.2.1 = (⌊s.2.1 / weight B.clock.s s.1⌋₊ : ℝ) * weight B.clock.s s.1 ∧
    s.2.2 = (⌊s.2.2 / B.clock.s.ζ s.1⌋₊ : ℝ) * B.clock.s.ζ s.1 := by
  obtain ⟨n,hn⟩ := hs.2.2.2.2.1
  obtain ⟨m,hm⟩ := hs.2.2.2.2.2
  have hW := zero_lt_one.trans_le (weight_one_le B.clock.s s.1)
  have hpos : 0 < s.2.1 := (mul_pos (by norm_num) (show 0 < r s.1 by unfold r; positivity)).trans_le hs.2.1.1
  have hn' : 0 ≤ n := by
    rw [hn] at hpos
    exact_mod_cast (pos_of_mul_pos_left hpos hW.le).le
  have hEq : s.2.1 = (n.toNat : ℝ) * weight B.clock.s s.1 := by
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn'
    rw [hcast]
    exact hn
  constructor
  · rw [hEq, mul_div_cancel_right₀ _ hW.ne', Nat.floor_natCast]
  · rw [hm, mul_div_cancel_right₀ _ hζ.ne', Nat.floor_natCast]

private theorem settingRadix_pos (j : ℕ) : 0 < settingRadix j := Nat.succ_pos _

private theorem activeKey_setting_addresses_lt {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : IdleLaw.Setting} (hs : QG.Canonical.BH.IdleLaw.activeKey B s)
    (hζ : 0 < B.clock.s.ζ s.1) (hstep : (1/2 : ℝ) ≤ B.clock.s.ζ s.1 * r s.1) :
    ⌊s.2.1 / weight B.clock.s s.1⌋₊ < settingRadix s.1 ∧
      ⌊s.2.2 / B.clock.s.ζ s.1⌋₊ < settingRadix s.1 := by
  have hr : 0 < r s.1 := by unfold r; positivity
  have hW := weight_one_le B.clock.s s.1
  have hWpos := zero_lt_one.trans_le hW
  have hmax : s.2.1 / weight B.clock.s s.1 ≤ 3 * r s.1 := by
    apply (div_le_iff₀ hWpos).mpr
    have h := hs.2.1.2
    have h' := mul_le_mul_of_nonneg_left hW (show 0 ≤ 3 * r s.1 by positivity)
    linarith
  have hmax' : s.2.2 / B.clock.s.ζ s.1 ≤ 3 * r s.1 := by
    apply (div_le_iff₀ hζ).mpr
    have h := hs.2.2.1
    nlinarith only [h,hstep]
  exact ⟨Nat.lt_succ_of_le (Nat.floor_mono hmax), Nat.lt_succ_of_le (Nat.floor_mono hmax')⟩

private theorem settingRadix_sq_le_codeBase_pow_six (j : ℕ) (hj : 10 ≤ j) :
    settingRadix j ^ 2 ≤ codeBase (j,0,0) ^ 6 := by
  have hr : (1024 : ℝ) ≤ r j := by
    have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hj
    norm_num [r] at h ⊢
    exact h
  have hroot : 0 ≤ Real.sqrt (r j) := Real.sqrt_nonneg _
  have hrootSq := Real.sq_sqrt (by linarith only [hr] : 0 ≤ r j)
  have hrootLarge : 2 ≤ Real.sqrt (r j) := by
    rw [Real.le_sqrt (by norm_num) (by linarith only [hr])]
    norm_num
    linarith only [hr]
  let b : ℝ := (codeBase (j,0,0) : ℝ)
  have hb : Real.sqrt (r j) / 2 ≤ b := by
    have h := Nat.lt_floor_add_one (Real.sqrt (r j))
    change Real.sqrt (r j) < b + 1 at h
    linarith
  have hn : (settingRadix j : ℝ) ≤ 4 * r j := by
    rw [settingRadix, Nat.cast_add, Nat.cast_one]
    have h := Nat.floor_le (show 0 ≤ 3 * r j by positivity)
    linarith
  have hN : 0 ≤ (settingRadix j : ℝ) := Nat.cast_nonneg _
  have hA : (settingRadix j : ℝ) ^ 2 ≤ (4 * r j) ^ 2 := pow_le_pow_left₀ hN hn _
  have hB : (Real.sqrt (r j) / 2) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by positivity) hb _
  have hC : (4 * r j) ^ 2 ≤ (Real.sqrt (r j) / 2) ^ 6 := calc
    (4 * r j) ^ 2 = 16 * r j ^ 2 := by ring
    _ ≤ r j / 64 * r j ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hr]) (sq_nonneg _)
    _ = (Real.sqrt (r j) / 2) ^ 6 := by
      conv_lhs => rw [← hrootSq]
      ring
  have h := hA.trans (hC.trans hB)
  dsimp only [b] at h
  exact_mod_cast h

/-- Six base-\(\lfloor\sqrt{r_j}\rfloor\) digits suffice for the
actual two lattice coordinates of each active setting at large dyads. -/
theorem partnerSettingCode_lt {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s : IdleLaw.Setting} (hs : QG.Canonical.BH.IdleLaw.activeKey B s) (hj : 10 ≤ s.1)
    (hζ : 0 < B.clock.s.ζ s.1) (hstep : (1/2 : ℝ) ≤ B.clock.s.ζ s.1 * r s.1) :
    partnerSettingCode B.clock.s s < codeBase s ^ 6 := by
  obtain ⟨hn,hm⟩ := activeKey_setting_addresses_lt hs hζ hstep
  let N := settingRadix s.1
  let n := ⌊s.2.1 / weight B.clock.s s.1⌋₊
  let m := ⌊s.2.2 / B.clock.s.ζ s.1⌋₊
  change n * N + m < codeBase (s.1,0,0) ^ 6
  calc
    _ < (n + 1) * N := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hm _
    _ ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right N hn
    _ ≤ _ := settingRadix_sq_le_codeBase_pow_six _ hj

/-- The setting readback is injective on each active dyad. This statement
uses the canonical mass and subweight and holds over the full lattice. -/
theorem partnerSettingCode_injective {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {s t : IdleLaw.Setting} (hs : QG.Canonical.BH.IdleLaw.activeKey B s)
    (ht : QG.Canonical.BH.IdleLaw.activeKey B t) (hj : s.1 = t.1)
    (hζ : 0 < B.clock.s.ζ s.1) (hstep : (1/2 : ℝ) ≤ B.clock.s.ζ s.1 * r s.1)
    (h : partnerSettingCode B.clock.s s = partnerSettingCode B.clock.s t) : s = t := by
  have hζ' : 0 < B.clock.s.ζ t.1 := hj ▸ hζ
  have hstep' : (1/2 : ℝ) ≤ B.clock.s.ζ t.1 * r t.1 := hj ▸ hstep
  obtain ⟨hsn,hsm⟩ := activeKey_setting_addresses hs hζ
  obtain ⟨htn,htm⟩ := activeKey_setting_addresses ht hζ'
  obtain ⟨_,hslt⟩ := activeKey_setting_addresses_lt hs hζ hstep
  obtain ⟨_,htlt⟩ := activeKey_setting_addresses_lt ht hζ' hstep'
  let N := settingRadix s.1
  have hp := settingRadix_pos s.1
  have he : ⌊s.2.1 / weight B.clock.s s.1⌋₊ * N + ⌊s.2.2 / B.clock.s.ζ s.1⌋₊ =
      ⌊t.2.1 / weight B.clock.s t.1⌋₊ * N + ⌊t.2.2 / B.clock.s.ζ t.1⌋₊ := by
    simpa only [partnerSettingCode, N, hj] using h
  have hmt : ⌊t.2.2 / B.clock.s.ζ t.1⌋₊ < N := by simpa only [N,hj] using htlt
  have hm : ⌊s.2.2 / B.clock.s.ζ s.1⌋₊ = ⌊t.2.2 / B.clock.s.ζ t.1⌋₊ := by
    have hh := congrArg (· % N) he
    have hsnlt : ⌊s.2.2 / B.clock.s.ζ s.1⌋₊ < N := hslt
    simpa only [Nat.mul_add_mod_of_lt hsnlt, Nat.mul_add_mod_of_lt hmt] using hh
  rw [hm, Nat.add_right_cancel_iff] at he
  have hn := Nat.eq_of_mul_eq_mul_right hp he
  exact Prod.ext hj (Prod.ext (hsn.trans (by rw [hn,hj]; exact htn.symm))
    (hsm.trans (by rw [hm,hj]; exact htm.symm)))

private theorem eventually_setting_step (S : Schedule) (hS : mesh S) :
    ∀ᶠ j in atTop, (1/2 : ℝ) ≤ S.ζ j * r j := by
  have ht := hS.1.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
  filter_upwards [ht] with j hj
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hg : 1 ≤ gain S j := Real.one_le_rpow hr (by positivity)
  have hg4 : 1 ≤ gain S j ^ 4 := one_le_pow₀ hg
  have hgpos : 0 < gain S j ^ 4 := zero_lt_one.trans_le hg4
  apply le_of_lt
  calc
    (1/2 : ℝ) ≤ (1/2 : ℝ) * gain S j ^ 4 := by linarith
    _ < S.ζ j * r j := (lt_div_iff₀ hgpos).mp hj

/-- A mesh of the canonical clock gives one fixed six-pair code on
every sufficiently large dyad, uniformly over all live settings. -/
theorem eventually_partnerSettingCodes {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (hS : mesh B.clock.s) :
    ∀ᶠ j in atTop,
      (∀ s : IdleLaw.Setting, QG.Canonical.BH.IdleLaw.activeKey B s → s.1 = j →
        partnerSettingCode B.clock.s s < codeBase s ^ 6) ∧
      Set.InjOn (partnerSettingCode B.clock.s) {s : IdleLaw.Setting |
        QG.Canonical.BH.IdleLaw.activeKey B s ∧ s.1 = j} := by
  filter_upwards [eventually_ge_atTop (10 : ℕ), eventually_setting_step B.clock.s hS] with j hj hstep
  exact ⟨fun s hs he => partnerSettingCode_lt hs (he.symm ▸ hj) (hS.2.2 s.1).1 (he.symm ▸ hstep),
    fun s ⟨hs,hj'⟩ t ⟨ht,hj''⟩ h => partnerSettingCode_injective hs ht (hj'.trans hj''.symm)
      (hS.2.2 s.1).1 (hj'.symm ▸ hstep) h⟩

end QG.Scalar.Microscopic
