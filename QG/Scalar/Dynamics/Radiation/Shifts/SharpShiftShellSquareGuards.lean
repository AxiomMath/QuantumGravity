import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuter
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardSupport
import QG.Scalar.Fields.Occupation.OccupiedSoft

/-! The physical guards of the installed outer word on small-square columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical QG.Recognition QG.Spectral
open QG.Canonical.BodyPlacement
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

open private outerDyadic outerVisibleCut outerVisibleBand outerVisibleSquare outerVisible_le_total
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private softGuard_frequency from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardSupport
open private delay_stage_linear_bound from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
open private occupied_soft_carrier_impossible from QG.Scalar.Fields.Occupation.OccupiedSoft

abbrev OuterShellSupport (c : Constants) (P : ∀ n, Shell n → Prop)
    (v : completedHilbert.E) := Supported (base c) v (fun n k _ => P n k)

def outerSquarePrice (W : Windows) (L : ℝ) : ℝ := 1 / (1 + (W.stage (L^5) : ℝ))

def OuterSquareShell (c : Constants) (W : Windows) (L : ℝ) (n : ℕ) (k : Shell n) : Prop :=
  Body.energy c k ≤ L^3 ∧ ∑ i, frequency c (k i)^2 < outerSquarePrice W L

def OuterSoftShell (c : Constants) (a : ℝ) (n : ℕ) (k : Shell n) : Prop :=
  Body.energy c k ≤ a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹

theorem outerSquare_supported {c : Constants} (W : Windows) {L : ℝ} {v : completedHilbert.E}
    (hE : boundedEnergy (base c) (c.mass*L^3) v)
    (hSq : SquareCap (base c) (Real.sqrt (outerSquarePrice W L)) v) :
    OuterShellSupport c (OuterSquareShell c W L) v := by
  intro n
  filter_upwards [(boundedEnergy_iff _ _).mp hE n, hSq n] with k hk hs σ hn
  have he := not_lt.mp (fun h => hn (congrFun (hk h) σ))
  rw [shell_impulse_physical_energy] at he
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hp : 0 ≤ outerSquarePrice W L := by unfold outerSquarePrice; positivity
  exact ⟨(mul_le_mul_iff_of_pos_left hm).mp he, by simpa only [Real.sq_sqrt hp] using hs σ hn⟩

theorem outerSoft_supported {c : Constants} {a : ℝ} {v : completedHilbert.E}
    (hv : OccupiedSoftColumn (x := base c) c completedSectors a v) :
    OuterShellSupport c (OuterSoftShell c a) v := by
  intro n
  filter_upwards [hv n] with k hk σ hn
  obtain ⟨he, hLeg⟩ := hk (fun hz => hn (congrFun hz σ))
  rw [shell_impulse_physical_energy] at he
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  exact ⟨(mul_le_mul_iff_of_pos_left hm).mp he, hLeg⟩

theorem outerSmallSquare_le_total (c : Constants) (B : ℝ) {n : ℕ} (k : Shell n) :
    outerSmallSquare c B k ≤ ∑ i, frequency c (k i)^2 := by
  unfold outerSmallSquare
  exact Finset.sum_le_sum fun i _ => by split <;> simp only [le_refl, sq_nonneg]

theorem outerSquare_common_miss {c : Constants} (W : Windows) {L : ℝ} (hL : 2 ≤ L)
    (visible j : ℕ) {n : ℕ} {k : Shell n} (hk : OuterSquareShell c W L n k) :
    ¬ outerVisibleCarrier c visible j (fun j => W.stage (r j)) k := by
  intro h
  have hDyad : r j ≤ L^3 := (h.1.1.2.trans (outerVisible_le_total c j k)).trans hk.1
  have hScale : r j ≤ L^5 :=
    hDyad.trans (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 3 ≤ 5))
  have hs : (W.stage (r j) : ℝ) ≤ W.stage (L^5) := by exact_mod_cast W.increasing hScale
  have hPrice : outerSquarePrice W L ≤ (1 + (W.stage (r j) : ℝ))⁻¹ := by
    rw [outerSquarePrice, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hTotal : (outerVisibleSquare c j).value n k ≤ ∑ i, frequency c (k i)^2 := by
    change (∑ i, if k i ∈ outerVisibleBand c j then frequency c (k i)^2 else 0) ≤ _
    exact Finset.sum_le_sum fun i _ => by split <;> simp only [le_refl, sq_nonneg]
  exact hk.2.not_ge (hPrice.trans (h.2.2.1.trans hTotal))

private theorem outerSquare_rpow_price (W : Windows) {L : ℝ} {j : ℕ}
    (hStage : 1 ≤ W.stage (r j)) (hScale : r j ≤ L^5) :
    outerSquarePrice W L ≤ (W.stage (r j) : ℝ)^(-(3/4) : ℝ) := by
  have hs : (1 : ℝ) ≤ W.stage (r j) := by exact_mod_cast hStage
  have hmon : (W.stage (r j) : ℝ) ≤ W.stage (L^5) := by exact_mod_cast W.increasing hScale
  calc
    outerSquarePrice W L ≤ 1 / (W.stage (r j) : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    _ = (W.stage (r j) : ℝ)^(-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)

theorem outerSquare_small_miss {c : Constants} (W : Windows) {L : ℝ} (hL : 2 ≤ L)
    {j : ℕ} (hStage : 1 ≤ W.stage (r j)) {n : ℕ} {k : Shell n}
    (hk : OuterSquareShell c W L n k) (hWindow : r j / 4 ≤ Body.energy c k) :
    outerSmallSquare c (r j) k ≤ (W.stage (r j) : ℝ)^(-(3/4) : ℝ) := by
  have hScale : r j ≤ L^5 := by
    have hL₂ : 4 ≤ L^2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hL₂ (show 0 ≤ L^3 by positivity)
    nlinarith only [hWindow, hk.1, h, show L^3 * L^2 = L^5 by ring]
  exact (outerSmallSquare_le_total c (r j) k).trans
    (hk.2.le.trans (outerSquare_rpow_price W hStage hScale))

theorem outerSquare_carrier_miss {c : Constants} (W : Windows) (start : ℝ) {L : ℝ}
    (hL : 2 ≤ L) {n : ℕ} {k : Shell n} (hk : OuterSquareShell c W L n k) :
    ¬ CellRegion.carrier c W start k := by
  intro h
  change start ≤ RadialDelay.energy c k ∧ 5 ≤ n ∧
    (n : ℝ) ≤ (RadialDelay.energy c k)^3 ∧ _ at h
  have he : RadialDelay.energy c k = Body.energy c k := by
    unfold RadialDelay.energy
    rw [shell_impulse_physical_energy]
    have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    field_simp
  have hn : (n : ℝ) ≤ L^(9 : ℕ) := by
    rw [he] at h
    have hEn : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact h.2.2.1.trans ((pow_le_pow_left₀ hEn hk.1 3).trans (by rw [← pow_mul]))
  have hs : (n : ℝ)^(1/4 : ℝ) ≤ L^5 := by
    calc
      _ ≤ (L^(20 : ℕ))^(1/4 : ℝ) := Real.rpow_le_rpow (by positivity)
        (hn.trans (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 9 ≤ 20))) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast L 20, ← Real.rpow_mul (by linarith : 0 ≤ L)]
        norm_num [Real.rpow_natCast]
  have hMon : (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ W.stage (L^5) := by
    exact_mod_cast W.increasing hs
  have hPrice : outerSquarePrice W L ≤ (1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ))⁻¹ := by
    rw [outerSquarePrice, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := h.2.1; omega)
  have hCS : (Body.energy c k)^2 ≤ (n : ℝ) * ∑ i, (frequency c (k i))^2 := by
    unfold Body.energy
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => frequency c (k i)))
  have hFloor := h.2.2.2.1
  rw [he] at hFloor
  exact hk.2.not_ge (hPrice.trans (hFloor.trans ((div_le_iff₀ hnPos).2
    (by simpa only [mul_comm] using hCS))))

theorem outerSoft_visible_miss {c : Constants} {a : ℝ}
    (first j : ℕ) {n : ℕ} {k : Shell n} (hk : OuterSoftShell c a n k) :
    ¬ outerVisibleEligible c first j k := by
  intro h
  have hDyad : r j ≤ a := (h.2.trans (outerVisible_le_total c j k)).trans hk.1
  have hCut : (a^4)⁻¹ ≤ outerVisibleCut j := by
    unfold outerVisibleCut
    apply inv_anti₀ (by unfold outerDyadic; positivity)
    exact pow_le_pow_left₀ (by unfold r; positivity) hDyad 4
  have hZero : rareReturn_outerVisibleEnergy c (outerVisibleCut j) k = 0 := by
    unfold rareReturn_outerVisibleEnergy
    exact Finset.sum_eq_zero fun i _ => ite_eq_right ((hk.2 i).trans_le hCut).not_ge
  have hPos : 0 < outerDyadic j := by unfold outerDyadic; positivity
  exact hPos.not_ge (h.2.trans_eq hZero)

theorem outerSoft_carrier_miss {c : Constants} (W : Windows) (start : ℝ)
    {a : ℝ} (ha : 1 ≤ a) {n : ℕ} {k : Shell n} (hk : OuterSoftShell c a n k) :
    ¬ CellRegion.carrier c W start k := by
  intro h
  have he : RadialDelay.energy c k = Body.energy c k := by
    unfold RadialDelay.energy
    rw [shell_impulse_physical_energy]
    have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
    field_simp
  exact occupied_soft_carrier_impossible ha hk.1 h.2.1 (he ▸ h.2.2.1) hk.2

theorem outerSquare_late_stage (W : Windows) :
    ∀ᶠ j : ℕ in atTop, 1 ≤ W.stage (r j) ∧ (W.stage (r j) : ℝ) ≤ (r j/4)^4 := by
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨D, hD, hBound⟩ := delay_stage_linear_bound W
  filter_upwards [(W.unbounded.comp hr).eventually_ge_atTop 1,
    hr.eventually_ge_atTop (max 4 (32*D))] with j hOne hj
  have h4 : 4 ≤ r j := (le_max_left ..).trans hj
  have h32 : 32*D ≤ r j := (le_max_right ..).trans hj
  refine ⟨hOne, (hBound _ (by linarith)).trans ?_⟩
  have hA : D*(1+r j) ≤ D*(2*r j) := by gcongr; linarith
  have hB : D*(2*r j) ≤ (r j/4)^2 := by
    have h := mul_le_mul_of_nonneg_right h32 (show 0 ≤ r j by linarith)
    nlinarith only [h]
  exact hA.trans (hB.trans (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)))

theorem outerSoft_small_miss {c : Constants} (W : Windows) {a : ℝ} (ha : 1 ≤ a)
    {j : ℕ} (hStage : 1 ≤ W.stage (r j))
    (hSlow : (W.stage (r j) : ℝ) ≤ (r j/4)^4) {n : ℕ} {k : Shell n}
    (hk : OuterSoftShell c a n k) (hWindow : r j / 4 ≤ Body.energy c k) :
    outerSmallSquare c (r j) k ≤ (W.stage (r j) : ℝ)^(-(3/4) : ℝ) := by
  have hp : (0 : ℝ) < W.stage (r j) := by exact_mod_cast (show 0 < W.stage (r j) by omega)
  have hPow : (W.stage (r j) : ℝ) ≤ a^4 :=
    hSlow.trans (pow_le_pow_left₀ (by unfold r; positivity) (hWindow.trans hk.1) 4)
  have hTotal : (∑ i, frequency c (k i)^2) ≤ a*(a^4)⁻¹ := by
    calc
      _ ≤ ∑ i : Fin n, frequency c (k i)*(a^4)⁻¹ := Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hk.2 i).le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = Body.energy c k * (a^4)⁻¹ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hk.1 (by positivity)
  have hPrice : a*(a^4)⁻¹ = (a^4)^(-(3/4) : ℝ) := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul (by linarith : 0 ≤ a)]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
    have hna : a ≠ 0 := by linarith
    field_simp
  exact (outerSmallSquare_le_total c (r j) k).trans (hTotal.trans
    (hPrice.le.trans (Real.rpow_le_rpow_of_nonpos hp hPow (by norm_num))))

end QG.Scalar.Dynamics.Radiation
