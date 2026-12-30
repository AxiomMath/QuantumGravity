import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulateJet
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingInnerAperture

/-! Weighted physical jets outside the inner aperture cutoff. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem pilotGrazingCutTail {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l D : ℝ}, 1 ≤ l → 0 < D → D ≤ 1 → 1 ≤ l*D →
    ∀ y p z : Space3, ‖y‖ ≤ R → ‖p‖ ≤ 2 → ‖y-z‖ ≤ D/16 → ∀ f ∈ U,
    let g := fun x => (1 - (pilotGrazingInnerCut (D⁻¹ • (x-z)) : ℂ)) * pilotGrazingModulate l y p f x
    ∀ n : ℕ, n ≤ 4 → ∀ x, (1+‖x‖)^6 * ‖iteratedFDeriv ℝ n g x‖ ≤ C*l^8*((l*D)⁻¹)^k := by
  let b (u : Space3) : ℂ := (pilotGrazingInnerCut u : ℂ)
  let a (u : Space3) : ℂ := 1 - b u
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp pilotGrazingInnerCut.contDiff
  have ha : ContDiff ℝ ∞ a := contDiff_const.sub hb
  have hbC : HasCompactSupport b := pilotGrazingInnerCut.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  obtain ⟨J, hJ₀, hBump⟩ := hbC.exists_bound_iteratedFDeriv hb 4
  have hComplement (j : ℕ) (hj : j ≤ 4) (u : Space3) :
      ‖iteratedFDeriv ℝ j a u‖ ≤ 1+J := by
    change ‖iteratedFDeriv ℝ j ((fun _ : Space3 => (1:ℂ)) - b) u‖ ≤ _
    rw [iteratedFDeriv_sub contDiff_const (hb.of_le (by simp))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hBump j hj u))
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  choose A hA hMod using fun j : ℕ => pilotGrazingModulateJet hU (k+6) j
  let M := 1 + ∑ j ∈ Finset.range 5, A j
  have hA₀ (j : ℕ) : 0 ≤ A j := zero_le_one.trans (hA j)
  have hM₀ : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hA₀ i)
  have hAM (j : ℕ) (hj : j ≤ 4) : A j ≤ M :=
    (Finset.single_le_sum (fun i _ => hA₀ i) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let E := (1+R)^6 * (8:ℝ)^k
  let B := (1+J)*E*M
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  let C := 1 + (2:ℝ)^4 * B
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro l D hl hD hD₁ hLD y p z hy hp hyz f hf g n hn x
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hInv₀ : 0 ≤ D⁻¹ := inv_nonneg.mpr hD.le
  have hInv : D⁻¹ ≤ l := by
    rw [← one_div, div_le_iff₀ hD]
    exact hLD
  let V := pilotGrazingModulate l y p f
  let T := 1 + ‖l • (x-y)‖
  let w := (1 + ‖x‖)^6
  let gain := ((l*D)⁻¹)^k
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have hGain₀ : 0 ≤ gain := by dsimp only [gain]; positivity
  by_cases hClose : ‖x-z‖ < D/5
  · have hZero : g =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      have hOpen : IsOpen {u : Space3 | ‖u-z‖ < D/5} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hOpen.mem_nhds hClose] with u hu
      have hInner : ‖D⁻¹ • (u-z)‖ ≤ (1:ℝ)/5 := by
        rw [norm_smul, Real.norm_of_nonneg hInv₀, ← div_eq_inv_mul, div_le_iff₀ hD]
        change ‖u-z‖ < D/5 at hu
        linarith only [hu]
      have hOne := pilotGrazingInnerCut.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hInner)
      simp [g, hOne]
    rw [(hZero.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hl₀ _)) hGain₀
  have hDist : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  have hAway : D/8 ≤ ‖x-y‖ := by linarith only [le_of_not_gt hClose, hDist, hyz, hD]
  have hLT : l*D ≤ 8*T := by
    have h := mul_le_mul_of_nonneg_left hAway hl₀
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg hl₀]
    linarith only [h, mul_nonneg hl₀ (norm_nonneg (x-y))]
  have hT : 1 ≤ 8*(l*D)⁻¹*T := by
    calc
      _ = (l*D)⁻¹ * (l*D) := (inv_mul_cancel₀ (zero_lt_one.trans_le hLD).ne').symm
      _ ≤ (l*D)⁻¹ * (8*T) := mul_le_mul_of_nonneg_left hLT (by positivity)
      _ = _ := by ring
  have hPhysical : 1+‖x‖ ≤ (1+R)*T := by
    have hx : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x-y) y
    have hScale : ‖x-y‖ ≤ ‖l • (x-y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hl₀]
      exact le_mul_of_one_le_left (norm_nonneg _) hl
    dsimp only [T]
    nlinarith only [hx, hScale, hy, mul_nonneg hR₀ (norm_nonneg (l • (x-y)))]
  have hWeight : w ≤ E*gain*T^(k+6) := by
    calc
      _ ≤ ((1+R)*T)^6 := pow_le_pow_left₀ (by positivity) hPhysical 6
      _ ≤ ((1+R)*T)^6 * (8*(l*D)⁻¹*T)^k :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)
      _ = _ := by dsimp only [E, gain]; simp only [pow_add, mul_pow]; ring
  let aD (u : Space3) := a (D⁻¹ • (u-z))
  have haD : ContDiff ℝ ∞ aD := ha.comp ((contDiff_id.sub contDiff_const).const_smul D⁻¹)
  have hCut (j : ℕ) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j aD x‖ ≤ (1+J)*l^j := by
    have hScale : iteratedFDeriv ℝ j aD x = D⁻¹^j • iteratedFDeriv ℝ j a (D⁻¹ • (x-z)) := by
      dsimp only [aD]
      rw [iteratedFDeriv_comp_sub (f := fun u : Space3 => a (D⁻¹ • u)),
        iteratedFDeriv_comp_const_smul D⁻¹ (ha.of_le (by simp))]
    rw [hScale, norm_smul, Real.norm_of_nonneg (pow_nonneg hInv₀ _), mul_comm]
    exact mul_le_mul (hComplement j hj _) (pow_le_pow_left₀ hInv₀ hInv _) (by positivity)
      (by positivity)
  have hWeighted (i : ℕ) (hi : i ≤ 4) :
      w * ‖iteratedFDeriv ℝ i V x‖ ≤ E*M*l^(2*i)*gain := by
    have hJet : T^(k+6) * ‖iteratedFDeriv ℝ i V x‖ ≤ M*l^(2*i) :=
      (hMod i hl y p hp f hf i le_rfl x).trans
        (mul_le_mul_of_nonneg_right (hAM i hi) (pow_nonneg hl₀ _))
    calc
      _ ≤ (E*gain*T^(k+6)) * ‖iteratedFDeriv ℝ i V x‖ :=
        mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
      _ = (E*gain)*(T^(k+6)*‖iteratedFDeriv ℝ i V x‖) := by ring
      _ ≤ (E*gain)*(M*l^(2*i)) := mul_le_mul_of_nonneg_left hJet (mul_nonneg hE₀ hGain₀)
      _ = _ := by ring
  change w * ‖iteratedFDeriv ℝ n (fun u => aD u * V u) x‖ ≤ C*l^8*gain
  calc
    _ ≤ w * ∑ j ∈ Finset.range (n+1),
        (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j aD x‖ * ‖iteratedFDeriv ℝ (n-j) V x‖ :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le haD (pilotGrazingModulate_smooth l y p f) x (by simp)) hw₀
    _ = ∑ j ∈ Finset.range (n+1),
        (n.choose j : ℝ) * (‖iteratedFDeriv ℝ j aD x‖ * (w * ‖iteratedFDeriv ℝ (n-j) V x‖)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (B*l^8*gain) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hjn := Finset.mem_range_succ_iff.mp hj
      calc
        _ ≤ ((1+J)*l^j) * (E*M*l^(2*(n-j))*gain) :=
          mul_le_mul (hCut j (hjn.trans hn)) (hWeighted (n-j) ((Nat.sub_le n j).trans hn))
            (by positivity) (by positivity)
        _ = B*l^(j+2*(n-j))*gain := by dsimp only [B]; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hB₀) hGain₀
    _ = (2:ℝ)^n * (B*l^8*gain) := by
      have hChoose : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [← Finset.sum_mul, hChoose]
    _ ≤ (2:ℝ)^4 * (B*l^8*gain) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = ((2:ℝ)^4 * B)*l^8*gain := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hl₀ _)) hGain₀

end QG.Scalar.Measurements.Stations
