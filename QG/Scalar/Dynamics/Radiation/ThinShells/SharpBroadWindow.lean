import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierGap
import QG.Scalar.Fields.Newton.Profiles.NewtonWindowGap
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrierTests

/-! A common interval energy test for the radial window and the fitted carrier. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Canonical.RadialDelay

open private shell_carrier_log_power
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellCarrierTests

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem broad_window_leg_nonneg (c : Constants) (k : Space3) :
    0 ≤ legEnergy c k :=
  div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)

private theorem broad_window_leg_scale (c : Constants) {L : ℝ} (hL : 0 ≤ L) (k : Space3) :
    legEnergy c (L • k) = L * legEnergy c k := by
  rw [legEnergy, legEnergy, norm_smul, Real.norm_of_nonneg hL]
  ring

private theorem broad_window_sum (c : Constants) {n : ℕ} (k : Shell n) :
    (∑ i, legEnergy c (k i)) = energy c k := by
  simp only [legEnergy, energy, freeTotal_time, Finset.sum_div]

private theorem broad_window_interval_mass (c : Constants) {L : ℝ} (hL : 0 ≤ L)
    {n : ℕ} (k : Shell n) (J : Finset (Fin n)) {lo hi : ℝ}
    (hJ : ∀ i ∈ J, legEnergy c (L • k i) ∈ Icc lo hi) :
    L * (∑ i ∈ J, legEnergy c (k i)) ≤ ∑ i, (Icc lo hi).indicator id (legEnergy c (L • k i)) := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ J, (Icc lo hi).indicator id (legEnergy c (L • k i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [indicator_of_mem (hJ i hi), id_eq, broad_window_leg_scale c hL]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      intro i _ _
      by_cases hi : legEnergy c (L • k i) ∈ Icc lo hi
      · rw [indicator_of_mem hi, id_eq]
        exact broad_window_leg_nonneg c _
      · rw [indicator_of_notMem hi]

private theorem broad_window_prices :
    ∀ᶠ L : ℝ in atTop, ∀ {E : ℝ}, L^(199/200 : ℝ) ≤ E →
      let ℓ := Real.log (Real.exp 1 + E)
      1 ≤ E ∧ 1 ≤ ℓ ∧ ℓ ≤ E ∧ L*ℓ^3/E ≤ L^(9/1000 : ℝ) ∧
        2*L*ℓ*E^(-(3/2 : ℝ)) ≤ L^(-2/5 : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (shell_carrier_log_power (b := Real.exp 1) (A := 1) (ε := 1/1000)
      (Real.exp_nonneg _) zero_lt_one (by norm_num))
  have hRate := shell_impulse_eventual_rpow_le (A := 2) (B := 1)
    (p := 1 + (199/200 : ℝ) * (-(1499/1000))) (q := -2/5) (by norm_num) zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℝ), hRate,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 199/200)).eventually_ge_atTop M]
    with L hL hRate hLarge
  intro E hEL ℓ
  have hL₀ := zero_lt_one.trans_le hL
  have hE : 1 ≤ E := (Real.one_le_rpow hL (by norm_num)).trans hEL
  have hE₀ := zero_lt_one.trans_le hE
  have hℓ : 1 ≤ ℓ := calc
    _ = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hE₀.le)
  have hLog : ℓ ≤ E^(1/1000 : ℝ) := by
    have h := hM E (hLarge.trans hEL)
    simp only [one_mul] at h
    dsimp only [ℓ]
    linarith only [h]
  have hLogE : ℓ ≤ E := hLog.trans
    ((Real.rpow_le_rpow_of_exponent_le hE (by norm_num : (1/1000 : ℝ) ≤ 1)).trans
      (Real.rpow_one E).le)
  have hPower (p : ℝ) (hp : p ≤ 0) :
      L * E^p ≤ L^(1 + (199/200 : ℝ)*p) := calc
    _ ≤ L * (L^(199/200 : ℝ))^p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL₀ _) hEL hp) hL₀.le
    _ = L^(1 : ℝ) * L^((199/200 : ℝ)*p) := by rw [Real.rpow_mul hL₀.le, Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL₀]
  refine ⟨hE, hℓ, hLogE, ?_, ?_⟩
  · calc
      _ ≤ L * (E^(1/1000 : ℝ))^3 / E :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hℓ) hLog 3) hL₀.le)
          hE₀.le
      _ = L * E^(-(997/1000 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hE₀.le]
        congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one E]
        rw [← Real.rpow_sub hE₀]
        norm_num
      _ ≤ _ := (hPower _ (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  · calc
      _ ≤ 2*L*E^(1/1000 : ℝ)*E^(-(3/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by positivity)) (by positivity)
      _ = 2*(L*E^(-(1499/1000 : ℝ))) := by
        rw [mul_assoc (2*L), ← Real.rpow_add hE₀]
        have h : (1/1000 : ℝ) + -(3/2) = -(1499/1000) := by norm_num
        rw [h, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hPower _ (by norm_num)) (by norm_num)).trans
        (by simpa only [one_mul] using hRate)

private theorem broad_window_fast_decay (W : Windows) :
    ∀ᶠ n : ℕ in atTop, W.fastStart ≤ n ∧
      Real.sqrt (1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ)) *
        Real.exp (-Real.sqrt (Real.log n)) ≤ 1/2 := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hStage := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hNat).eventually W.slow
  have hRoot := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hNat
  have hDecay : Tendsto (fun n : ℕ =>
      2 * (Real.sqrt (Real.log n) * Real.exp (-Real.sqrt (Real.log n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.rpow_one, neg_mul, one_mul, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp hRoot).const_mul 2
  have hSmall := hDecay.eventually_lt_const (show 0 < (1/2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop W.fastStart, hStage, hNat.eventually_ge_atTop (Real.exp 1), hSmall]
    with n hStart hStage hn hSmall
  change (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ 1 + Real.log (1 + (n : ℝ)^(1/4 : ℝ)) at hStage
  have hn₁ : 1 ≤ (n : ℝ) := (Real.one_le_exp (by norm_num)).trans hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hLog : 1 ≤ Real.log (n : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hn)
  have hArg : 1 + (n : ℝ)^(1/4 : ℝ) ≤ 2 * (n : ℝ) := by
    have h := (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/4 : ℝ) ≤ 1)).trans
      (Real.rpow_one (n : ℝ)).le
    linarith only [h, hn₁]
  have hLog' : Real.log (1 + (n : ℝ)^(1/4 : ℝ)) ≤ 1 + Real.log (n : ℝ) := calc
    _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hArg
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) hn₀.ne']
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [h]
  have hSqrt : Real.sqrt (1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ)) ≤
      2 * Real.sqrt (Real.log (n : ℝ)) := by
    calc
      _ ≤ Real.sqrt (4 * Real.log (n : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith only [hStage, hLog', hLog])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  refine ⟨hStart, (mul_le_mul_of_nonneg_right hSqrt (Real.exp_nonneg _)).trans ?_⟩
  simpa only [mul_assoc] using hSmall.le

private theorem broad_window_fast_mass (c : Constants) (W : Windows) {n : ℕ} (k : Shell n)
    (hn : 0 < (n : ℝ)) (hStart : W.fastStart ≤ n) (hE : 0 < energy c k)
    (hOcc : 1 / (1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ)) ≤ (energy c k)^2 / n)
    (hDecay : Real.sqrt (1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ)) *
      Real.exp (-Real.sqrt (Real.log n)) ≤ 1/2) :
    energy c k / 2 ≤ ∑ i ∈ fastLegs c W k, legEnergy c (k i) := by
  classical
  let E := energy c k
  let A := 1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ)
  let S := fastLegs c W k
  let d := Real.exp (-Real.sqrt (Real.log n))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hCount : (n : ℝ) ≤ E^2 * A := by
    have h := (div_le_div_iff₀ hA hn).mp hOcc
    simpa only [one_mul] using h
  have hCount' : Real.sqrt (n : ℝ) ≤ E * Real.sqrt A := calc
    _ ≤ Real.sqrt (E^2 * A) := Real.sqrt_le_sqrt hCount
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE.le]
  have hSlow (i : Fin n) (hi : i ∉ S) : legEnergy c (k i) ≤ spacing n * d := by
    have hNot : ¬ fast W n (legEnergy c (k i)) := fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [fast, ite_eq_right (not_lt_of_ge hStart)] at hNot
    exact le_of_lt (lt_of_not_ge hNot)
  have hProduct : (n : ℝ) * spacing n = Real.sqrt (n : ℝ) := by
    rw [spacing, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (div_eq_iff (Real.sqrt_pos.2 hn).ne').mpr (Real.mul_self_sqrt hn.le).symm
  have hTail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), legEnergy c (k i)) ≤ E/2 := calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), spacing n * d :=
      Finset.sum_le_sum fun i hi => hSlow i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ _i : Fin n, spacing n * d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg (Real.rpow_nonneg hn.le _) (Real.exp_nonneg _)
    _ = Real.sqrt (n : ℝ) * d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hProduct]
    _ ≤ E * (Real.sqrt A * d) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCount' (Real.exp_nonneg _)
    _ ≤ E*(1/2) := mul_le_mul_of_nonneg_left hDecay hE.le
    _ = E/2 := by ring
  have hSplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n => i ∈ S) (fun i => legEnergy c (k i))
  have hFilter : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
    ext i
    simp
  rw [hFilter, broad_window_sum] at hSplit
  change E/2 ≤ ∑ i ∈ S, legEnergy c (k i)
  linarith only [hTail, hSplit]

/-- Either radial test supplies a short interval containing at least a
quarter of the energy after scaling each leg. -/
theorem broad_window_interval (c : Constants) (W : Windows) (start : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {n : ℕ} {k : Shell n},
      L^(199/200 : ℝ) ≤ energy c k → energy c k ≤ L^(101/100 : ℝ) →
      (k ∈ windowSet c W n ∨ Canonical.CellRegion.carrier c W start k) →
      ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ L^(9/1000 : ℝ) ∧ hi-lo ≤ L^(-2/5 : ℝ) ∧
        L*energy c k/4 ≤ ∑ i, (Icc lo hi).indicator id (legEnergy c (L • k i)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (broad_window_fast_decay W)
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_window_prices,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 199/200)).eventually_ge_atTop (N : ℝ)]
    with L hL hPrices hLarge
  intro n k hLow _ hCase
  let E := energy c k
  let ℓ := Real.log (Real.exp 1 + E)
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hE, hℓ, hℓE, hHeight, hWidth⟩ := hPrices hLow
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  rcases hCase with hWin | hCarrier
  · rcases hWin with ⟨hn, _, hOcc, hEach, ⟨b₁, b₂, _, _, hCluster⟩, _⟩
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hOcc' : E^2 ≤ ℓ * (n : ℝ) := (div_le_iff₀ hn₀).mp hOcc.2
    have hCount : E ≤ (n : ℝ) := by
      have h := hOcc'.trans (mul_le_mul_of_nonneg_right hℓE hn₀.le)
      exact (mul_le_mul_iff_right₀ hE₀).mp (by nlinarith only [h])
    have hnN : N ≤ n := Nat.cast_le.mp (hLarge.trans (hLow.trans hCount))
    obtain ⟨hStart, hDecay⟩ := hN n hnN
    have hMass := broad_window_fast_mass c W k hn₀ hStart hE₀ hOcc.1 hDecay
    let S := fastLegs c W k
    let u (i : Fin n) := legEnergy c (k i)
    let q (i : Fin n) := (n : ℝ) * u i / E
    let δ := E^(-(1/2 : ℝ))
    let J₁ := S.filter (fun i => |q i - b₁| ≤ δ)
    let J₂ := S.filter (fun i => ¬ |q i - b₁| ≤ δ)
    have hSplit : (∑ i ∈ J₁, u i) + (∑ i ∈ J₂, u i) = ∑ i ∈ S, u i :=
      Finset.sum_filter_add_sum_filter_not S (fun i => |q i - b₁| ≤ δ) u
    have hChoose : ∃ (J : Finset (Fin n)) (b : ℝ),
        E/4 ≤ ∑ i ∈ J, u i ∧ ∀ i ∈ J, |q i-b| ≤ δ := by
      by_cases hJ₁ : E/4 ≤ ∑ i ∈ J₁, u i
      · exact ⟨J₁, b₁, hJ₁, fun i hi => (Finset.mem_filter.mp hi).2⟩
      · have hJ₂ : E/4 ≤ ∑ i ∈ J₂, u i := by linarith only [hMass, hSplit, lt_of_not_ge hJ₁]
        refine ⟨J₂, b₂, hJ₂, fun i hi => ?_⟩
        obtain ⟨hiS, hiNot⟩ := Finset.mem_filter.mp hi
        exact (min_le_iff.mp (hCluster i hiS)).resolve_left hiNot
    obtain ⟨J, b, hJ, hb⟩ := hChoose
    have hJ₀ : J.Nonempty := by
      by_contra hEmpty
      have hZero := Finset.not_nonempty_iff_eq_empty.mp hEmpty
      rw [hZero, Finset.sum_empty] at hJ
      linarith only [hJ, hE₀]
    let A := L * E / (n : ℝ)
    let r (i : Fin n) := legEnergy c (L • k i)
    have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
    have hR (i : Fin n) : r i = A * q i := by
      rw [show r i = legEnergy c (L • k i) from rfl, broad_window_leg_scale c hL₀.le]
      change L * u i = (L * E / (n : ℝ)) * ((n : ℝ) * u i / E)
      field_simp [hn₀.ne', hE₀.ne']
    have hA : A ≤ L*ℓ/E := by
      apply (div_le_div_iff₀ hn₀ hE₀).mpr
      calc
        _ = L * E^2 := by ring
        _ ≤ L * (ℓ * (n : ℝ)) := mul_le_mul_of_nonneg_left hOcc' hL₀.le
        _ = _ := by ring
    let V := J.image r
    have hV : V.Nonempty := hJ₀.image r
    let lo := V.min' hV
    let hi := V.max' hV
    obtain ⟨j, hj, hjlo⟩ := Finset.mem_image.mp (V.min'_mem hV)
    obtain ⟨i, hiJ, hihi⟩ := Finset.mem_image.mp (V.max'_mem hV)
    change r j = lo at hjlo
    change r i = hi at hihi
    have hHi : hi ≤ L^(9/1000 : ℝ) := calc
      _ = A * q i := hihi.symm.trans (hR i)
      _ ≤ (L*ℓ/E)*ℓ := mul_le_mul hA (hEach i) (by dsimp only [q, u]; positivity [broad_window_leg_nonneg c (k i)]) (by positivity)
      _ ≤ L*ℓ^3/E := by
        have hℓ₀ := zero_le_one.trans hℓ
        have hp : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
        calc
          _ = L*ℓ^2/E := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL₀.le) hE₀.le
      _ ≤ _ := hHeight
    have hDiff : q i - q j ≤ 2*δ := by
      have hi' := (abs_le.mp (hb i hiJ)).2
      have hj' := (abs_le.mp (hb j hj)).1
      linarith only [hi', hj']
    have hSpan : hi - lo ≤ L^(-2/5 : ℝ) := calc
      _ = A * (q i - q j) := by rw [← hihi, ← hjlo, hR i, hR j, mul_sub]
      _ ≤ A * (2*δ) := mul_le_mul_of_nonneg_left hDiff hA₀
      _ ≤ (L*ℓ/E) * (2*δ) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 2*L*ℓ*E^(-(3/2 : ℝ)) := by
        dsimp only [δ]
        have h : E⁻¹ * E^(-(1/2 : ℝ)) = E^(-(3/2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hE₀]
          norm_num
        rw [div_eq_mul_inv, ← h]
        ring
      _ ≤ _ := hWidth
    have hIn (a : Fin n) (ha : a ∈ J) : r a ∈ Icc lo hi := by
      have hm : r a ∈ V := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      exact ⟨V.min'_le _ hm, V.le_max' _ hm⟩
    have hlo : 0 ≤ lo := hjlo ▸ broad_window_leg_nonneg c (L • k j)
    refine ⟨lo, hi, hlo, (hIn j hj).1.trans (hIn j hj).2, hHi, hSpan, ?_⟩
    calc
      _ = L*(E/4) := by ring
      _ ≤ L*(∑ i ∈ J, u i) := mul_le_mul_of_nonneg_left hJ hL₀.le
      _ ≤ _ := broad_window_interval_mass c hL₀.le k J hIn
  · rcases hCarrier with ⟨_, _, _, _, lo, hi, hlo, hle, hHi, hSpan, hMass⟩
    have hLog : 0 ≤ Real.log E := Real.log_nonneg hE
    have hLog' : Real.log E ≤ ℓ := Real.log_le_log hE₀ (le_add_of_nonneg_left (Real.exp_nonneg _))
    refine ⟨L*lo, L*hi, mul_nonneg hL₀.le hlo, mul_le_mul_of_nonneg_left hle hL₀.le, ?_, ?_, ?_⟩
    · calc
        _ ≤ L*((Real.log E)^3/E) := mul_le_mul_of_nonneg_left hHi hL₀.le
        _ ≤ L*ℓ^3/E := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog hLog' 3) hL₀.le) hE₀.le
        _ ≤ _ := hHeight
    · calc
        _ = L*(hi-lo) := by ring
        _ ≤ L*E^(-(3/2 : ℝ)) := mul_le_mul_of_nonneg_left hSpan hL₀.le
        _ ≤ 2*L*ℓ*E^(-(3/2 : ℝ)) := by
          have hℓ' : 1 ≤ 2*ℓ := by linarith only [hℓ]
          have hL' := le_mul_of_one_le_right hL₀.le hℓ'
          exact mul_le_mul_of_nonneg_right (hL'.trans_eq (by ring)) (by positivity)
        _ ≤ _ := hWidth
    · let J := Finset.univ.filter (fun i : Fin n => legEnergy c (k i) ∈ Icc lo hi)
      have hIn (i : Fin n) (hiJ : i ∈ J) : legEnergy c (L • k i) ∈ Icc (L*lo) (L*hi) := by
        have h := (Finset.mem_filter.mp hiJ).2
        rw [broad_window_leg_scale c hL₀.le]
        exact ⟨mul_le_mul_of_nonneg_left h.1 hL₀.le, mul_le_mul_of_nonneg_left h.2 hL₀.le⟩
      calc
        _ = L*(E/4) := by ring
        _ ≤ L*(∑ i ∈ J, legEnergy c (k i)) := mul_le_mul_of_nonneg_left hMass hL₀.le
        _ ≤ _ := broad_window_interval_mass c hL₀.le k J hIn

end QG.Scalar.Dynamics.Radiation
