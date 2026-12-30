import QG.Scalar.BlackHoles.Barriers.Apertures.MonopoleTail
import QG.Scalar.BlackHoles.Barriers.Apertures.DipoleTail
import QG.Scalar.BlackHoles.Barriers.Apertures.QuadrupoleTail
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHighPointwise

/-! Strict normalized entropy budgets for the three discarded low-frequency regions. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Topology Classical

namespace QG.Scalar.Barriers

private theorem gibbs_correction_le {m : ℕ} {D : ℝ} (hD : 2 ≤ D)
    (hp : D ≤ (27/10 : ℝ)^m) :
    Real.exp (-(m : ℝ))/(1-Real.exp (-(m : ℝ))) ≤ 2/D := by
  have hD₀ : 0 < D := by linarith
  have hexp : D ≤ Real.exp (m : ℝ) := calc
    _ ≤ (27/10 : ℝ)^m := hp
    _ ≤ (Real.exp 1)^m :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hq : Real.exp (-(m : ℝ)) ≤ 1/D := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hD₀ hexp
  have hq₂ : Real.exp (-(m : ℝ)) ≤ 1/2 :=
    hq.trans (one_div_le_one_div_of_le (by norm_num) hD)
  calc
    _ ≤ Real.exp (-(m : ℝ))/(1/2) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) (by linarith)
    _ ≤ (1/D)/(1/2) := div_le_div_of_nonneg_right hq (by norm_num)
    _ = _ := by ring

private def lowEntropyBudget (a C T h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((a*C/25*(h^2/2)+T*h)/6)

private theorem lowEntropy_cell_le (F : Barrier) (i : ModeIndex) {a C T h : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hG : Real.exp (-a)/(1-Real.exp (-a)) ≤ T)
    (hΓ : ∀ z ∈ Ioc 0 h, Γ F i.type i.degree z ≤ C*z^2) :
    (∫⁻ z : ℝ in Ioc 0 h, ENNReal.ofReal (boson (occupation F i z)/(2*Real.pi))) ≤
      lowEntropyBudget a C T h := by
  let P (z : ℝ) := (1/6)*((a*C/25)*z + T)
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hi : IntegrableOn P (Ioc 0 h) := (hP.intervalIntegrable 0 h).1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] P := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
      with z hz
    have hz₀ := hz.1.le
    dsimp only [P]
    positivity
  have hIntegral : (∫ z : ℝ in Ioc 0 h, P z) = (a*C/25*(h^2/2)+T*h)/6 := by
    rw [← intervalIntegral.integral_of_le hh]
    have hlin : IntervalIntegrable (fun z : ℝ => (a*C/25)*z) volume 0 h :=
      (by fun_prop : Continuous (fun z : ℝ => (a*C/25)*z)).intervalIntegrable _ _
    dsimp only [P]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hlin intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    ring
  have hβ : (25 : ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  have hnorm : (6 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hbound (z : ℝ) (hz : z ∈ Ioc 0 h) : boson (occupation F i z)/(2*Real.pi) ≤ P z := by
    have htherm : z*thermal z ≤ (1/25 : ℝ) := calc
      _ ≤ (8*Real.pi)⁻¹ := by
        simpa [lowThermalRatio, hz.1.ne'] using
          lowThermalRatio_antitone (a := 0) (b := z) (mem_Ici.mpr le_rfl)
            (mem_Ici.mpr hz.1.le) hz.1.le
      _ ≤ _ := by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 25) hβ
    have hocc : occupation F i z ≤ (C/25)*z := calc
      _ ≤ C*z^2*thermal z := mul_le_mul_of_nonneg_right (hΓ z hz) (thermal_pos hz.1).le
      _ = (C*z)*(z*thermal z) := by ring
      _ ≤ (C*z)*(1/25) := mul_le_mul_of_nonneg_left htherm (mul_nonneg hC hz.1.le)
      _ = _ := by ring
    have hB := (boson_gibbs_le ha (occupation_pos F i hz.1)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hocc ha.le) hG)
    have hz₀ := hz.1.le
    calc
      _ ≤ (a*((C/25)*z)+T)/(2*Real.pi) := div_le_div_of_nonneg_right hB (by positivity)
      _ ≤ (a*((C/25)*z)+T)/6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnorm
      _ = _ := by dsimp only [P]; ring
  calc
    _ ≤ ∫⁻ z : ℝ in Ioc 0 h, ENNReal.ofReal (P z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := h))]
        with z hz
      exact ENNReal.ofReal_le_ofReal (hbound z hz)
    _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hi hpos, hIntegral]; rfl

private theorem lowEntropy_integrated_le (F : Barrier) (p : ModeIndex → Prop) [DecidablePred p]
    {a C T h : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hG : Real.exp (-a)/(1-Real.exp (-a)) ≤ T)
    (hΓ : ∀ i, p i → ∀ z ∈ Ioc 0 h, Γ F i.type i.degree z ≤ C*z^2) :
    integrated (fun i z => if p i ∧ z ≤ h then boson (occupation F i z) else 0) ≤
      ∑' i : ModeIndex, if p i then lowEntropyBudget a C T h else 0 := by
  unfold integrated
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : p i
  · have hind :
      (fun z : ℝ => ENNReal.ofReal ((if p i ∧ z ≤ h then boson (occupation F i z) else 0)/(2*Real.pi))) =
       (Iic h).indicator (fun z => ENNReal.ofReal (boson (occupation F i z)/(2*Real.pi))) := by
      funext z
      by_cases hz : z ≤ h <;> simp [hi, hz]
    have hs : Iic h ∩ Ioi 0 = Ioc 0 h := by
      ext z
      simp [and_comm]
    rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hs,
      ite_eq_left hi]
    exact lowEntropy_cell_le F i ha hC hT hh hG (hΓ i hi)
  · simp [hi]

private theorem lowEntropy_degree_row_le (lo hi : ℕ) (K : ℝ≥0∞) (s : Species) :
    (∑' n : ℕ, (↑(2*(n+start s)+1) : ℝ≥0∞) *
      (if lo ≤ n+start s ∧ n+start s ≤ hi then K else 0)) ≤
      (↑(∑ l ∈ Finset.Icc lo hi, (2*l+1)) : ℝ≥0∞)*K := by
  let A (l : ℕ) := if lo ≤ l ∧ l ≤ hi then (↑(2*l+1) : ℝ≥0∞)*K else 0
  have hinj : (fun n : ℕ => n+start s).Injective := fun _ _ e => Nat.add_right_cancel e
  calc
    _ = ∑' n, A (n+start s) := by
      apply tsum_congr
      intro n
      by_cases hn : lo ≤ n+start s ∧ n+start s ≤ hi <;> simp [A, hn]
    _ ≤ ∑' l, A l := ENNReal.tsum_comp_le_tsum_of_injective hinj A
    _ = ∑ l ∈ Finset.Icc lo hi, (↑(2*l+1) : ℝ≥0∞)*K := by
      rw [tsum_eq_sum (s := Finset.Icc lo hi) (fun l hl => by
        have h : ¬(lo ≤ l ∧ l ≤ hi) := fun h => hl (Finset.mem_Icc.mpr h)
        simp [A, h])]
      exact Finset.sum_congr rfl (fun l hl => by simp [A, Finset.mem_Icc.mp hl])
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum]

private theorem lowEntropy_modes_le (S : Finset Species) (lo hi : ℕ) (K : ℝ≥0∞) :
    (∑' i : ModeIndex, if i.type ∈ S ∧ lo ≤ i.degree ∧ i.degree ≤ hi then K else 0) ≤
      (S.card : ℝ≥0∞)*(↑(∑ l ∈ Finset.Icc lo hi, (2*l+1)) : ℝ≥0∞)*K := by
  rw [tsum_multiplicities (fun s l => if s ∈ S ∧ lo ≤ l ∧ l ≤ hi then K else 0)]
  let N : ℝ≥0∞ := ↑(∑ l ∈ Finset.Icc lo hi, (2*l+1))
  have hrows (s : Species) :
      (∑' n : ℕ, (↑(2*(n+start s)+1) : ℝ≥0∞)*
        (if s ∈ S ∧ lo ≤ n+start s ∧ n+start s ≤ hi then K else 0))
        ≤ if s ∈ S then N*K else 0 := by
    by_cases hs : s ∈ S
    · simpa only [hs, true_and, ite_true] using lowEntropy_degree_row_le lo hi K s
    · simp [hs]
  refine (ENNReal.tsum_le_tsum hrows).trans ?_
  rw [tsum_eq_sum (s := S) (fun s hs => ite_eq_right hs)]
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, N]

/-- The normalized monopole entropy below frequency `2⁻²¹`. -/
theorem integrated_monopole_low_entropy_lt (F : Barrier) :
    integrated (fun i z => if i = monopole ∧ z ≤ 1/2^21 then boson (occupation F i z) else 0) <
      ENNReal.ofReal (1/10^12) := by
  have hg (i : ModeIndex) (hi : i = monopole) (z : ℝ) (hz : z ∈ Ioc 0 (1/2^21)) :
      Γ F i.type i.degree z ≤ 40*z^2 := by
    subst i
    exact gamma_monopole_low_le F hz.1 (hz.2.trans (by norm_num))
  have hc : Real.exp (-(15 : ℝ))/(1-Real.exp (-(15 : ℝ))) ≤ 2/2000000 :=
    gibbs_correction_le (m := 15) (by norm_num) (by norm_num)
  refine (lowEntropy_integrated_le F (fun i => i = monopole) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hg).trans_lt ?_
  rw [tsum_eq_single monopole]
  · simp only [ite_true, eq_self]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num [lowEntropyBudget])
  · intro i hi
    simp [hi]

/-- The normalized entropy of all three scalar dipole modes below frequency `1/16000`. -/
theorem integrated_dipole_low_entropy_lt (F : Barrier) :
    integrated (fun i z => if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ 1/16000 then
      boson (occupation F i z) else 0) < ENNReal.ofReal (1/10^12) := by
  let S : Finset Species := {.scalar}
  let p (i : ModeIndex) := i.type ∈ S ∧ 1 ≤ i.degree ∧ i.degree ≤ 1
  have hg (i : ModeIndex) (hi : p i) (z : ℝ) (hz : z ∈ Ioc 0 (1/16000)) :
      Γ F i.type i.degree z ≤ (1/2000)*z^2 := by
    have hs : i.type = .scalar := Finset.mem_singleton.mp hi.1
    have hl : i.degree = 1 := le_antisymm hi.2.2 hi.2.1
    rw [hs, hl]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      gamma_dipole_low_le F hz.1 (hz.2.trans (by norm_num))
  have hc : Real.exp (-(22 : ℝ))/(1-Real.exp (-(22 : ℝ))) ≤ 2/2000000000 :=
    gibbs_correction_le (m := 22) (by norm_num) (by norm_num)
  have hI := lowEntropy_integrated_le F p (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hg
  have hsum := lowEntropy_modes_le S 1 1 (lowEntropyBudget 22 (1/2000) (2/2000000000) (1/16000))
  have hd (l : ℕ) : (1 ≤ l ∧ l ≤ 1) ↔ l = 1 := by omega
  have htotal := hI.trans (by simpa only [p] using hsum)
  have hnum : (∑ l ∈ Finset.Icc (1 : ℕ) 1, (2*l+1)) = 3 := by decide
  rw [hnum, show S.card = 1 by simp [S], Nat.cast_one, one_mul] at htotal
  have hbudget : (↑(3 : ℕ) : ℝ≥0∞)*lowEntropyBudget 22 (1/2000) (2/2000000000) (1/16000) <
      ENNReal.ofReal (1/10^12) := by
    unfold lowEntropyBudget
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  simpa only [p, S, Finset.mem_singleton, hd, and_assoc] using
    htotal.trans_lt hbudget

/-- The normalized entropy below `1/8000` for degrees two through seventeen and all species. -/
theorem integrated_quadrupole_low_entropy_lt (F : Barrier) :
    integrated (fun i z => if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ 1/8000 then
      boson (occupation F i z) else 0) < ENNReal.ofReal (1/10^12) := by
  let S : Finset Species := {.scalar, .odd, .polar}
  let p (i : ModeIndex) := i.type ∈ S ∧ 2 ≤ i.degree ∧ i.degree ≤ 17
  have hS (s : Species) : s ∈ S := by cases s <;> simp [S]
  have hg (i : ModeIndex) (hi : p i) (z : ℝ) (hz : z ∈ Ioc 0 (1/8000)) :
      Γ F i.type i.degree z ≤ (1/10^7)*z^2 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      gamma_quadrupole_low_le F i.type hi.2.1 hz.1 (hz.2.trans (by norm_num))
  have hc : Real.exp (-(28 : ℝ))/(1-Real.exp (-(28 : ℝ))) ≤ 2/1000000000000 :=
    gibbs_correction_le (m := 28) (by norm_num) (by norm_num)
  have hI := lowEntropy_integrated_le F p (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hg
  have hsum := lowEntropy_modes_le S 2 17 (lowEntropyBudget 28 (1/10^7) (2/1000000000000) (1/8000))
  have htotal := hI.trans (by simpa only [p] using hsum)
  have hnum : (∑ l ∈ Finset.Icc (2 : ℕ) 17, (2*l+1)) = 320 := by decide
  rw [hnum, show S.card = 3 by decide, ← Nat.cast_mul] at htotal
  have hbudget : (↑(3*320 : ℕ) : ℝ≥0∞)*lowEntropyBudget 28 (1/10^7) (2/1000000000000) (1/8000) <
      ENNReal.ofReal (1/10^12) := by
    unfold lowEntropyBudget
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  simpa only [p, hS, true_and, and_assoc] using htotal.trans_lt hbudget

end QG.Scalar.Barriers
