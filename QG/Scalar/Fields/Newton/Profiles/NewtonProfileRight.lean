import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows

/-! Summing the right profile replacement through the count-cut Newton row. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The number of dyadic shells through radius `L^32` is bounded by
any prescribed positive power of `L`, uniformly in the starting index. -/
theorem newton_profile_cardinality {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (s : Finset ℕ),
      (∀ i ∈ s, r (d+i) ≤ L^32) → (s.card : ℝ) ≤ L^η := by
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2:ℝ),
    (isLittleO_log_rpow_atTop hη).bound (div_pos hLog₂ (by norm_num : (0:ℝ) < 64))]
    with L hL hLarge hSmall d s hs
  have hL₀ := zero_lt_one.trans_le hL
  have hPower : 0 ≤ L^η := Real.rpow_nonneg hL₀.le _
  have hLog : Real.log L ≤ (Real.log 2 / 64) * L^η := by
    change ‖Real.log L‖ ≤ (Real.log 2 / 64) * ‖L^η‖ at hSmall
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hPower] at hSmall
    exact (le_abs_self _).trans hSmall
  have hSubset : s ⊆ Finset.range ⌊L^η⌋₊ := by
    intro i hi
    have hRad := Real.log_le_log (show 0 < r (d+i) by unfold r; positivity) (hs i hi)
    rw [r, Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hRad
    have hiBound : (i:ℝ) ≤ L^η / 2 := by
      apply (mul_le_mul_iff_left₀ hLog₂).mp
      calc
        (i:ℝ)*Real.log 2 ≤ ((d:ℝ)+(i:ℝ))*Real.log 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg d)) hLog₂.le
        _ ≤ 32*Real.log L := hRad
        _ ≤ 32*((Real.log 2 / 64)*L^η) := mul_le_mul_of_nonneg_left hLog (by norm_num)
        _ = (L^η / 2)*Real.log 2 := by ring
    have hFloor : ((i+1:ℕ):ℝ) ≤ L^η := by
      push_cast
      linarith
    exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor hFloor))
  exact (Nat.cast_le.mpr ((Finset.card_le_card hSubset).trans_eq (Finset.card_range _))).trans
    (Nat.floor_le hPower)

/-- Apply the unmasked single-shell count bound after projecting the
right input error. The estimate is uniform in the energy ceiling, the
masks and the finite set of retained shells. -/
theorem newton_profile_right {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
      ∀ᶠ L : ℝ in atTop, ∀ D ≥ (0:ℝ),
        ∀ (B : ℕ → Op completedHilbert), (∀ i, NewtonColourMask c (B i)) →
        ∀ s : Finset ℕ, (∀ i ∈ s, r (w.d+i) ≤ L^32) →
        ∀ (u : completedHilbert.E) (z : ℕ → completedHilbert.E), ∀ M ≥ (0:ℝ),
          (∀ i ∈ s, ‖B i u-z i‖ ≤ 5*(L^8)⁻¹*M) →
          let n := ⌈L^4⌉₊
          let Q : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
          ‖(∑ i ∈ s, B i * w.datedShell completedSectors (U D) i * B i * Q) u -
            ∑ i ∈ s, B i (w.datedShell completedSectors (U D) i (Q (z i)))‖ ≤ (L^3)⁻¹*M := by
  filter_upwards [newton_colour_count_price C c R hρ hρ₀ hρ₁] with j₀ hPrices
  intro W w hW hd U hU
  filter_upwards [eventually_ge_atTop (1:ℝ),
    newton_profile_cardinality (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (15:ℝ)]
    with L hL hCard hLarge
  intro D hD B hB s hs u z M hM hClose n Q
  let T := w.datedShell completedSectors (U D)
  have hL₀ := zero_lt_one.trans_le hL
  have hFinite (v : completedHilbert.E) : finiteCount (base c) n (Q v) := by
    let E : Spectrum completedHilbert := (base c).F.number
    change (E.P (Iic (n : ℝ)) * E.P (Iic (n : ℝ))) v = E.P (Iic (n : ℝ)) v
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hShell (i : ℕ) (v : completedHilbert.E) : ‖T i (Q v)‖ ≤ ((n:ℝ)+1)*‖v‖ := by
    have h := hPrices hW hd ({i} : Finset ℕ) D hD (U D) (hU D hD)
      (fun _ => 1) (fun _ => NewtonColourMask.one c) n (Q v) (hFinite v)
    simp only [Finset.sum_singleton, one_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((fromSpectral (base c).F.number).contract measurableSet_Iic v) (by positivity))
  have hComm (i : ℕ) : B i (Q u) = Q (B i u) :=
    DFunLike.congr_fun ((hB i).number (measurableSet_Iic (a := (n:ℝ)))).eq u
  have hCount : (n:ℝ)+1 ≤ 3*L^4 := by
    have hCeil := (Nat.ceil_lt_add_one (pow_nonneg hL₀.le 4)).le
    change (n:ℝ) ≤ L^4+1 at hCeil
    linarith [one_le_pow₀ (n := 4) hL]
  have hSize : 15*(s.card:ℝ) ≤ L := by
    calc
      _ ≤ 15*L^(1/2:ℝ) := mul_le_mul_of_nonneg_left (hCard w.d s hs) (by norm_num)
      _ ≤ L^(1/2:ℝ)*L^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀.le _)
      _ = L := by rw [← Real.rpow_add hL₀]; norm_num
  change ‖(∑ i ∈ s, B i * T i * B i * Q) u - ∑ i ∈ s, B i (T i (Q (z i)))‖ ≤ _
  simp only [_root_.sum_apply, mul_apply_eq_comp, hComm, ← Finset.sum_sub_distrib, ← map_sub]
  calc
    _ ≤ ∑ _ ∈ s, ((n:ℝ)+1)*(5*(L^8)⁻¹*M) := by
      apply norm_sum_le_of_le
      intro i hi
      exact ((hB i).contract _).trans ((hShell i _).trans
        (mul_le_mul_of_nonneg_left (hClose i hi) (by positivity)))
    _ = (s.card:ℝ)*(((n:ℝ)+1)*(5*(L^8)⁻¹*M)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s.card:ℝ)*((3*L^4)*(5*(L^8)⁻¹*M)) := by gcongr
    _ = (15*(s.card:ℝ))*((L^4)⁻¹*M) := by field_simp [hL₀.ne']; ring
    _ ≤ L*((L^4)⁻¹*M) := mul_le_mul_of_nonneg_right hSize (by positivity)
    _ = (L^3)⁻¹*M := by field_simp [hL₀.ne']

end QG.Scalar.Fields
