import QG.Scalar.Measurements.Stations.Recovery.StationBandRecovery
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates
import QG.Scalar.Measurements.Stations.Recovery.StationBandTail

/-! Uniform absolute costs for the accepted records and the full mixtures. -/

noncomputable section
open Filter QG.ScalarModel
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationRecordedInv (N : ℕ) : pilotDecay N 1 = (N : ℝ)⁻¹ := by
  simp only [pilotDecay, Real.rpow_neg_one]

private theorem stationRecordedBandBound {N s : ℕ} (hN : 0 < N) {K ε d : ℝ}
    (hK : 0 ≤ K) (hLarge : 2 + 8*K ≤ (N : ℝ))
    (hε : 0 ≤ ε) (hε' : ε ≤ pilotDecay N (3/2))
    (hd : d ∈ Set.Icc (0 : ℝ) (pilotDecay N (31/8))) :
    let price := K*(pilotDecay N (3/2) + pilotDecay N (-5/2)*d)
    Real.sqrt (2*(ε+2*price)) ≤ 1 ∧
    stationBandLoss s (ε+2*price) ≤
      (2 : ℝ)^s * ((2^80 * (2+8*K)) / N)^(s/80+1) := by
  intro price
  let q := s/80+1
  let D := 2+8*K
  have hd₁ : pilotDecay N (-5/2)*d ≤ pilotDecay N 1 := by
    calc
      _ ≤ pilotDecay N (-5/2) * pilotDecay N (31/8) :=
        mul_le_mul_of_nonneg_left hd.2 (pilotDecay_pos hN _).le
      _ = pilotDecay N (11/8) := by rw [pilotDecay_mul hN]; norm_num
      _ ≤ _ := pilotDecay_antitone hN (by norm_num)
  have hMesh : pilotDecay N (3/2) ≤ pilotDecay N 1 :=
    pilotDecay_antitone hN (by norm_num)
  have hPrice : price ≤ 2*K*pilotDecay N 1 := by
    calc
      _ ≤ K * (pilotDecay N 1 + pilotDecay N 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hMesh hd₁) hK
      _ = _ := by ring
  have hPositive : 0 ≤ 2*(ε+2*price) := by
    unfold price
    exact mul_nonneg (by norm_num) (add_nonneg hε (mul_nonneg (by norm_num)
      (mul_nonneg hK (add_nonneg (pilotDecay_pos hN _).le
        (mul_nonneg (pilotDecay_pos hN _).le hd.1)))))
  have hSimple : 2*(ε+2*price) ≤ D/N := by
    calc
      _ ≤ D * pilotDecay N 1 := by dsimp only [D]; linarith only [hε'.trans hMesh, hPrice]
      _ = _ := by rw [stationRecordedInv, div_eq_mul_inv]
  refine ⟨(Real.sqrt_le_sqrt (hSimple.trans ((div_le_one (Nat.cast_pos.mpr hN)).mpr hLarge))).trans_eq
    Real.sqrt_one, ?_⟩
  have hCount : s ≤ 80*q := by dsimp only [q]; omega
  have hFactor : (2 : ℝ)^s ≤ 2^(80*q) :=
    pow_le_pow_right₀ (by norm_num) hCount
  calc
    stationBandLoss s (ε+2*price) =
        (2 : ℝ)^s * 2^s * (2*(ε+2*price))^q := by
      change ((2 : ℝ)^s * Real.sqrt (2*(ε+2*price))^q)^2 = _
      rw [mul_pow, ← pow_mul (Real.sqrt _) q 2, Nat.mul_comm q 2, pow_mul,
        Real.sq_sqrt hPositive, pow_two ((2 : ℝ)^s)]
    _ ≤ (2 : ℝ)^s * 2^(80*q) * (D/N)^q :=
      mul_le_mul (mul_le_mul_of_nonneg_left hFactor (by positivity))
        (pow_le_pow_left₀ hPositive hSimple q) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, pow_mul (2 : ℝ) 80 q, ← mul_pow, ← mul_div_assoc]

/-- The same rapid envelope bounds the coherent tail of every accepted record. -/
private theorem stationRecordedBandRates {K : ℝ} (hK : 0 ≤ K) {N s : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop atTop) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hRapid : rapid atTop (fun n => N n) ε) :
    ∃ tail : ℕ → ℝ, (∀ n, 0 ≤ tail n) ∧ rapid atTop (fun n => N n) tail ∧
    ∀ᶠ n in atTop, 0 < N n ∧ ε n ≤ pilotDecay (N n) (3/2) ∧
      ∀ d ∈ Set.Icc (0:ℝ) (pilotDecay (N n) (31/8)),
        let price := K*(pilotDecay (N n) (3/2) + pilotDecay (N n) (-5/2)*d)
        Real.sqrt (2*(ε n+2*price)) ≤ 1 ∧ stationBandLoss (s n) (ε n+2*price) ≤ tail n := by
  let D := (2:ℝ)^80 * (2+8*K)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let tail (n : ℕ) := (2:ℝ)^(s n) * (D / (N n : ℝ))^(s n/80+1)
  have hTail (n : ℕ) : 0 ≤ tail n :=
    mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (div_nonneg hD (Nat.cast_nonneg _)) _)
  refine ⟨tail, hTail, uncorrected_bands_rapid hN hs hD, ?_⟩
  obtain ⟨A,hA,hA'⟩ := hRapid (5/2) (by norm_num)
  have grow : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop 0, grow.eventually_ge_atTop A,
    grow.eventually_ge_atTop (2+8*K), hA'] with n hn hAn hLarge hAε
  have hε' : ε n ≤ pilotDecay (N n) (3/2) := by
    have hDecay := pilotDecay_pos hn (5/2 : ℝ)
    have hRatio : A*(N n : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hAn
    change |ε n| ≤ A*|pilotDecay (N n) (5/2)| at hAε
    rw [abs_of_nonneg (hε n), abs_of_pos hDecay,
      show (5/2:ℝ) = 3/2+1 by norm_num, ← pilotDecay_mul hn,
      stationRecordedInv, mul_left_comm A] at hAε
    exact hAε.trans (mul_le_of_le_one_right (pilotDecay_pos hn _).le hRatio)
  exact ⟨hn, hε', fun d hd => stationRecordedBandBound (s := s n) hn hK hLarge (hε n) hε' hd⟩

private theorem stationRecordedMean {ι : Type} [Fintype ι] (w d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hm : ∑ i, w i * (d i)^2 ≤ R*t^2) :
    ∑ i, w i*d i ≤ Real.sqrt R*t := by
  let a := fun i => Real.sqrt (w i)
  let b := fun i => a i * d i
  have hab (i : ι) : a i*b i = w i*d i := by
    change Real.sqrt (w i) * (Real.sqrt (w i) * d i) = _
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have ha (i : ι) : (a i)^2 = w i := Real.sq_sqrt (hw i)
  have hb (i : ι) : (b i)^2 = w i*(d i)^2 := by
    change (a i*d i)^2 = _
    rw [mul_pow, ha]
  calc
    _ = ∑ i, a i*b i := by simp only [hab]
    _ ≤ Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (b i)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
    _ ≤ _ := by
      rw [show (∑ i, (a i)^2) = 1 by simpa only [ha] using h₁, Real.sqrt_one, one_mul]
      simp only [hb]
      exact (Real.sqrt_le_sqrt hm).trans_eq (by rw [Real.sqrt_mul hR, Real.sqrt_sq ht])

private theorem stationRecordedSum {ι : Type} [Fintype ι] (w ℓ q : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (good : ι → Prop) {ε : ℝ}
    (hm : (∑ i, w i * (if good i then 0 else 1)) ≤ ε)
    (hq : ∀ i, 0 ≤ q i) (h : ∀ i, good i → ℓ i ≤ q i) :
    (∑ i, w i * (if good i then ℓ i else 2)) ≤ (∑ i, w i*q i) + 2*ε := by
  calc
    _ ≤ ∑ i, (w i*q i + 2*(w i*(if good i then 0 else 1))) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : good i
      · simpa only [ite_eq_left hi, mul_zero, add_zero] using mul_le_mul_of_nonneg_left (h i hi) (hw i)
      · simp only [ite_eq_right hi, mul_one]
        linarith only [mul_nonneg (hw i) (hq i)]
    _ = (∑ i, w i*q i) + 2*(∑ i, w i*(if good i then 0 else 1)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num))

/-- The full Bell mixture is rapid and the raw comparison costs order
`N⁻³ᐟ²`, with constants independent of both scale sequences. -/
theorem stationRecordedRates {K R : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R) :
    ∃ U ≥ (1:ℝ), ∀ {N s : ℕ → ℕ}, Tendsto N atTop atTop → Tendsto s atTop atTop →
    ∀ {ε : ℕ → ℝ}, (∀ n, 0 ≤ ε n) → rapid atTop (fun n => N n) ε →
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ rapid atTop (fun n => N n) δ ∧
    ∀ᶠ n in atTop,
      let price := fun d => K*(pilotDecay (N n) (3/2) + pilotDecay (N n) (-5/2)*d)
      (∀ d ∈ Set.Icc (0:ℝ) (pilotDecay (N n) (31/8)),
        Real.sqrt (2*(ε n+2*price d)) ≤ 1) ∧
      ∀ {ι : Type} [Fintype ι] (w d : ι → ℝ) (good : ι → Prop),
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, 0 ≤ d i) →
        (∀ i, good i → d i ≤ pilotDecay (N n) (31/8)) →
        (∑ i, w i * (if good i then 0 else 1)) ≤ ε n →
        (∑ i, w i * (d i)^2) ≤ R*(pilotDecay (N n) 4)^2 →
        (∑ i, w i * (if good i then stationBandLoss (s n) (ε n+2*price (d i)) else 2)) +
          3*ε n ≤ δ n ∧
        3*ε n + (∑ i, w i * (if good i then ε n+4*price (d i)+ε n else 2)) +
          3*ε n ≤ U * pilotDecay (N n) (3/2) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let U := 10 + 4*(K*(1+Real.sqrt R))
  have hU : 1 ≤ U := by
    have hFactor := mul_nonneg hK₀ (add_nonneg zero_le_one (Real.sqrt_nonneg R))
    dsimp only [U]
    linarith only [hFactor]
  refine ⟨U, hU, ?_⟩
  intro N s hN hs ε hε hRapid
  obtain ⟨tail, hTail, hTailRapid, hBands⟩ := stationRecordedBandRates hK₀ hN hs hε hRapid
  let δ (n : ℕ) := tail n + 5*ε n
  refine ⟨δ, fun n => add_nonneg (hTail n) (mul_nonneg (by norm_num) (hε n)), ?_, ?_⟩
  · intro p hp
    obtain ⟨A,hA,hA'⟩ := hTailRapid p hp
    obtain ⟨B,hB,hB'⟩ := hRapid p hp
    refine ⟨A+5*B, by positivity, ?_⟩
    filter_upwards [hA', hB'] with n ha hb
    rw [add_mul, mul_assoc]
    exact (abs_add_le _ _).trans (add_le_add ha (by
      simpa only [abs_mul, abs_of_pos (show (0:ℝ) < 5 by norm_num)] using
        mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 5 by norm_num)))
  filter_upwards [hBands] with n hn
  obtain ⟨hn, hε', hBand⟩ := hn
  let price := fun d => K*(pilotDecay (N n) (3/2) + pilotDecay (N n) (-5/2)*d)
  refine ⟨fun d hd => (hBand d hd).1, ?_⟩
  intro ι _ w d good hw h₁ hd hg hm hMoment
  have hBell := stationRecordedSum w (fun i => stationBandLoss (s n) (ε n+2*price (d i)))
    (fun _ => tail n) hw good hm (fun _ => hTail n) (fun i hi => (hBand (d i) ⟨hd i, hg i hi⟩).2)
  have hBellSum : ∑ i, w i*tail n = tail n := by rw [← Finset.sum_mul, h₁, one_mul]
  rw [hBellSum] at hBell
  have hBellTotal :
      (∑ i, w i*(if good i then stationBandLoss (s n) (ε n+2*price (d i)) else 2)) +
        3*ε n ≤ δ n := by
    change _ ≤ tail n + 5*ε n
    linarith only [hBell]
  refine ⟨hBellTotal, ?_⟩
  have hPrice₀ (i : ι) : 0 ≤ price (d i) :=
    mul_nonneg hK₀ (add_nonneg (pilotDecay_pos hn _).le
      (mul_nonneg (pilotDecay_pos hn _).le (hd i)))
  have hMean := stationRecordedMean w d hw h₁ hR (pilotDecay_pos hn 4).le hMoment
  have hPriceSum : ∑ i, w i*price (d i) ≤ K*(1+Real.sqrt R)*pilotDecay (N n) (3/2) := by
    calc
      _ = ∑ i, (K*pilotDecay (N n) (3/2)*w i +
          K*pilotDecay (N n) (-5/2)*(w i*d i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [price]
        ring
      _ = K*pilotDecay (N n) (3/2) + K*pilotDecay (N n) (-5/2)*(∑ i, w i*d i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, mul_one]
      _ ≤ K*pilotDecay (N n) (3/2) +
          K*pilotDecay (N n) (-5/2)*(Real.sqrt R*pilotDecay (N n) 4) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hMean
          (mul_nonneg hK₀ (pilotDecay_pos hn _).le))
      _ = _ := by
        rw [show pilotDecay (N n) (3/2) = pilotDecay (N n) (-5/2)*pilotDecay (N n) 4 by
          rw [pilotDecay_mul hn]; norm_num]
        ring
  have hRaw := stationRecordedSum w (fun i => ε n+4*price (d i)+ε n)
    (fun i => ε n+4*price (d i)+ε n) hw good hm
    (fun i => add_nonneg (add_nonneg (hε n) (mul_nonneg (by norm_num) (hPrice₀ i))) (hε n))
    (fun _ _ => le_rfl)
  have hRawSum : (∑ i, w i*(ε n+4*price (d i)+ε n)) =
      2*ε n + 4*(∑ i, w i*price (d i)) := by
    calc
      _ = ∑ i, (2*ε n*w i + 4*(w i*price (d i))) :=
        Finset.sum_congr rfl (by intro i _; ring)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, mul_one]
  rw [hRawSum] at hRaw
  change 3*ε n + (∑ i, w i*(if good i then ε n+4*price (d i)+ε n else 2)) +
    3*ε n ≤ U*pilotDecay (N n) (3/2)
  calc
    _ ≤ 10*ε n + 4*(∑ i, w i*price (d i)) := by linarith only [hRaw]
    _ ≤ 10*pilotDecay (N n) (3/2) + 4*(K*(1+Real.sqrt R)*pilotDecay (N n) (3/2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hε' (by norm_num))
        (mul_le_mul_of_nonneg_left hPriceSum (by norm_num))
    _ = _ := by dsimp only [U]; ring

end QG.Scalar.Measurements.Stations
