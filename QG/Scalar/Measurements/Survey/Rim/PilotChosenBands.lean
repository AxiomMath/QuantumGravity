import QG.Scalar.Measurements.Survey.Apparatus.PilotNumberCutSample

/-! Fixed carrier ratios and finite, rounded angular bands for the six arms. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency gridScale levels)

set_option autoImplicit false

def pilotChosenScale (N : ℕ) (i : Fin 6) (K : ℝ) : ℝ :=
  if i.val < 2 then K else K / Real.sqrt N

def pilotChosenRegisterPower (N : ℕ) (i : Fin 6) : ℝ :=
  if i.val < 2 then (N : ℝ) ^ (35/12 : ℝ) else (N : ℝ) ^ (7/4 : ℝ)

private def angularFactor (N : ℕ) (i : Fin 6) : ℝ :=
  (N : ℝ) ^ (if i.val < 2 then (25/24 : ℝ) else (7/4 : ℝ))

private theorem chosenScale_factor {N : ℕ} (hN : 0 < N) (i : Fin 6) (k : ℝ) :
    pilotChosenScale N i (k * frequency N i) = k * angularFactor N i := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hi : i.val < 2
  · simp [pilotChosenScale, frequency, angularFactor, hi]
  · simp only [pilotChosenScale, frequency, angularFactor, hi, ite_false, mul_div_assoc,
      Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
    norm_num

private theorem monotone_twoPowers {n r s : ℝ} (hn : 1 ≤ n) (hrs : r ≤ s) :
    Monotone (fun i : Fin 6 => n ^ (if i.val < 2 then r else s)) := by
  intro i j hij
  by_cases hi : i.val < 2
  · by_cases hj : j.val < 2
    · simp [hi, hj]
    · simpa [hi, hj] using Real.rpow_le_rpow_of_exponent_le hn hrs
  · have hj : ¬ j.val < 2 := by
      have hij' : i.val ≤ j.val := hij
      omega
    simp [hi, hj]

private theorem le_twoPowers {n r s : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (i : Fin 6) : n ≤ n ^ (if i.val < 2 then r else s) := by
  rw [← Real.rpow_one n] at ⊢
  conv_rhs => rw [Real.rpow_one]
  apply Real.rpow_le_rpow_of_exponent_le hn
  split <;> assumption

private def roundedBand (d D s : ℝ) (hd : 0 < d) (hD : d ≤ D)
    (hs : 1 ≤ s) (hmin : 2 ≤ d*s) : Annulus where
  low := ⌊d*s⌋₊
  high := ⌈D*s⌉₊
  degrees := ⟨Nat.le_floor (by exact_mod_cast hmin), by
    have h : (⌊d*s⌋₊ : ℝ) ≤ (⌈D*s⌉₊ : ℝ) := by
      exact (Nat.floor_le (mul_nonneg hd.le (by linarith))).trans
        ((mul_le_mul_of_nonneg_right hD (by linarith)).trans (Nat.le_ceil _))
    exact Nat.cast_le.mp h⟩

private theorem roundedBand_bounds {d D s C : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hs : 1 ≤ s) (hmin : 2 ≤ d*s) (hdC : 2/d ≤ C) (hDC : D+1 ≤ C) :
    let A := roundedBand d D s hd hD hs hmin
    s/C ≤ (A.low : ℝ) ∧ (A.high : ℝ) ≤ C*s := by
  have hs0 : 0 ≤ s := by linarith
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hdC
  have hdC' : 2 ≤ C*d := (div_le_iff₀ hd).mp hdC
  change s/C ≤ (⌊d*s⌋₊ : ℝ) ∧ (⌈D*s⌉₊ : ℝ) ≤ C*s
  have hf : d*s < (⌊d*s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : (⌈D*s⌉₊ : ℝ) < D*s + 1 := Nat.ceil_lt_add_one (mul_nonneg (hd.le.trans hD) hs0)
  constructor
  · have hhalf : s/C ≤ d*s/2 := (div_le_iff₀ hC).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hdC' hs0])
    exact hhalf.trans (by linarith)
  · have htop := mul_le_mul_of_nonneg_right hDC hs0
    linarith

private theorem roundedBand_contains {d D s : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hs : 1 ≤ s) (hmin : 2 ≤ d*s) {j : ℕ} (hl : d*s ≤ (j : ℝ)) (hu : (j : ℝ) ≤ D*s) :
    j ∈ (roundedBand d D s hd hD hs hmin).band := by
  apply Finset.mem_Icc.mpr
  exact ⟨Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ d*s)).trans hl),
    Nat.cast_le.mp (hu.trans (Nat.le_ceil _))⟩

private theorem roundedBand_apart {d D s t : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hmins : 2 ≤ d*s) (hmint : 2 ≤ d*t) (hgap : D*s + 2 < d*t) :
    Disjoint (roundedBand d D s hd hD hs hmins).band
      (roundedBand d D t hd hD ht hmint).band := by
  have hh := Nat.ceil_lt_add_one (mul_nonneg (hd.le.trans hD) (by linarith) : 0 ≤ D*s)
  have hl := Nat.lt_floor_add_one (d*t)
  have h : ⌈D*s⌉₊ < ⌊d*t⌋₊ := by exact_mod_cast (show (⌈D*s⌉₊ : ℝ) < (⌊d*t⌋₊ : ℝ) by linarith)
  refine Finset.disjoint_left.mpr fun j hj hk => ?_
  exact (not_lt_of_ge ((Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hj).2)) h

private theorem rimCountArgument {N : ℕ} (hN : 0 < N) (k : ℝ) :
    (N : ℝ)^4 * gridScale N / (k * (N : ℝ)^(25/24:ℝ)) =
      (N : ℝ)^(35/12:ℝ) / k := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (N : ℝ)^(35/12:ℝ) * (N : ℝ)^(25/24:ℝ) = (N : ℝ)^4 * gridScale N := by
    rw [gridScale, ← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
  rw [← hpow, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hn _).ne']

private theorem count_floor_bounds {p k M : ℝ} (hk : 1 ≤ k) (hkm : k ≤ M)
    (hp : 2*M ≤ p) :
    p/(2*M) ≤ (⌊p/k⌋₊ : ℝ) ∧ (⌊p/k⌋₊ : ℝ) ≤ p := by
  have hk0 : 0 < k := by linarith
  have hm : 0 < M := hk0.trans_le hkm
  have hp0 : 0 ≤ p := by linarith
  have h2 : 2 ≤ p/k := (le_div_iff₀ hk0).mpr (by linarith)
  have hf := Nat.lt_floor_add_one (p/k)
  have hhalf : p/k/2 ≤ (⌊p/k⌋₊ : ℝ) := by linarith
  constructor
  · apply le_trans _ hhalf
    rw [div_div, mul_comm k]
    exact div_le_div_of_nonneg_left hp0 (by positivity) (mul_le_mul_of_nonneg_left hkm (by norm_num))
  · exact (Nat.floor_le (div_nonneg hp0 hk0.le)).trans
      ((div_le_iff₀ hk0).mpr (by nlinarith))

/-- Band and register facts for the fixed six carriers at the chosen
resolution and common constant. The data annulus is the rounded band at
scale `N`. All degree bounds are on integer degrees. -/
structure PilotChosenBands (N : ℕ) (C d D separation : ℝ) (K : Fin 6 → ℝ) (M : ℝ) where
  sampleThreshold : max 2 ⌈2*M⌉₊ ≤ N
  carrierPositive : ∀ i, 0 < K i
  carrierUpper : ∀ i, K i ≤ M * frequency N i
  frequencyBounds : ∀ i, frequency N i / C ≤ K i ∧ K i ≤ C * frequency N i
  separated : ∀ i j, i < j → max 2 separation * K i < K j
  angularGap : ∀ i j, i < j →
    max 2 separation * pilotChosenScale N i (K i) < pilotChosenScale N j (K j)
  dataGap : ∀ i, max 2 separation * (N : ℝ) < pilotChosenScale N i (K i)
  bands : Fin 6 → Annulus
  dataBand : Annulus
  bandBounds : ∀ i, pilotChosenScale N i (K i)/C ≤ ((bands i).low : ℝ) ∧
    ((bands i).high : ℝ) ≤ C * pilotChosenScale N i (K i)
  bandContains : ∀ i (j : ℕ), d * pilotChosenScale N i (K i) ≤ (j : ℝ) →
    (j : ℝ) ≤ D * pilotChosenScale N i (K i) → j ∈ (bands i).band
  dataContains : ∀ j : ℕ, d * N ≤ (j : ℝ) → (j : ℝ) ≤ D * N → j ∈ dataBand.band
  angularSeparated : Pairwise fun i j => Disjoint (bands i).band (bands j).band
  dataDegrees : (N : ℝ)/C ≤ (dataBand.low : ℝ) ∧ (dataBand.high : ℝ) ≤ C*N
  pilotApart : ∀ i, Disjoint dataBand.band (bands i).band
  rimCount : ∀ i, i.val < 2 → levels N i (K i) = ⌊(N : ℝ)^4 * gridScale N / K i⌋₊
  grazingCount : ∀ i, 2 ≤ i.val → levels N i (K i) = ⌊(N : ℝ)^(7/4:ℝ)⌋₊
  countBounds : ∀ i, pilotChosenRegisterPower N i / (2*M) ≤ (levels N i (K i) : ℝ) ∧
    (levels N i (K i) : ℝ) ≤ pilotChosenRegisterPower N i
  sampled : ∀ i, ∃ j : Fin (levels N i (K i)),
    pilotRegisterSample ((j.val : ℝ) / levels N i (K i)) = 1

/-- The six carrier coefficients and the sample ceiling precede the
choice of the common constant and of the resolution. -/
theorem exists_pilotChosenBands {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (carrierFloor separation : ℝ) :
    ∃ (κ : Fin 6 → ℝ) (M C₀ : ℝ), 0 < M ∧ 0 < C₀ ∧
      (∀ i, carrierFloor < κ i ∧ 1 ≤ κ i ∧ κ i ≤ M) ∧
      (∀ i j, i < j → max 2 separation * κ i < κ j) ∧
      ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        Nonempty (PilotChosenBands N C d D separation (fun i => κ i * frequency N i) M) := by
  let Q := max 2 (max carrierFloor (max separation ((D+2)/d))) + 1
  have hQ : 2 < Q := by
    dsimp [Q]
    linarith [le_max_left (2:ℝ) (max carrierFloor (max separation ((D+2)/d)))]
  have hFloor : carrierFloor < Q := by
    dsimp [Q]
    linarith [(le_max_left carrierFloor (max separation ((D+2)/d))).trans
      (le_max_right 2 (max carrierFloor (max separation ((D+2)/d))))]
  have hSep : max 2 separation < Q := max_lt hQ (by
    dsimp [Q]
    linarith [((le_max_left separation ((D+2)/d)).trans
      (le_max_right carrierFloor (max separation ((D+2)/d)))).trans
      (le_max_right 2 (max carrierFloor (max separation ((D+2)/d))))])
  have hDegree : D+2 < d*Q := by
    rw [mul_comm]
    apply (div_lt_iff₀ hd).mp
    dsimp [Q]
    linarith [((le_max_right separation ((D+2)/d)).trans
      (le_max_right carrierFloor (max separation ((D+2)/d)))).trans
      (le_max_right 2 (max carrierFloor (max separation ((D+2)/d))))]
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  let κ : Fin 6 → ℝ := fun i => Q^(i.val+1)
  let M := Q^6
  have hlo (i : Fin 6) : Q ≤ κ i := by
    simpa [κ] using pow_le_pow_right₀ hQ1 (show 1 ≤ i.val+1 by omega)
  have hκ₁ (i : Fin 6) : 1 ≤ κ i := hQ1.trans (hlo i)
  have hκ₀ (i : Fin 6) : 0 < κ i := by linarith [hκ₁ i]
  have hhi (i : Fin 6) : κ i ≤ M := pow_le_pow_right₀ hQ1 (by omega)
  have hstep (i j : Fin 6) (hij : i < j) : Q * κ i ≤ κ j := by
    have hij' : i.val < j.val := hij
    simpa only [κ, pow_succ'] using (pow_le_pow_right₀ hQ1 (show i.val+1+1 ≤ j.val+1 by omega))
  have hκsep (i j : Fin 6) (hij : i < j) : max 2 separation * κ i < κ j :=
    (mul_lt_mul_of_pos_right hSep (hκ₀ i)).trans_le (hstep i j hij)
  have hM : 0 < M := (hκ₀ 0).trans_le (hhi 0)
  let C₀ := max M (max (2/d) (D+1))
  have hMC : M ≤ C₀ := le_max_left _ _
  refine ⟨κ, M, C₀, hM, hM.trans_le hMC,
    fun i => ⟨hFloor.trans_le (hlo i), hκ₁ i, hhi i⟩, hκsep, ?_⟩
  intro C hC
  refine ⟨max (max 2 ⌈2*M⌉₊) ⌈2/d⌉₊, fun N hN => ?_⟩
  have hSample : max 2 ⌈2*M⌉₊ ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := by omega
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hnM : 2*M ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hSample))
  have hdN : 2 ≤ d*(N : ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ hd).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hCM : M ≤ C := hMC.trans hC
  have hCd : 2/d ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hCD : D+1 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hCpos : 0 < C := hM.trans_le hCM
  let K : Fin 6 → ℝ := fun i => κ i * frequency N i
  let s : Fin 6 → ℝ := fun i => pilotChosenScale N i (K i)
  have hFrequency : frequency N = (fun i : Fin 6 =>
      (N : ℝ) ^ (if i.val < 2 then (25/24 : ℝ) else (9/4 : ℝ))) := by
    funext i
    by_cases hi : i.val < 2 <;> simp [frequency, hi]
  have hFmono : Monotone (frequency N) :=
    hFrequency ▸ monotone_twoPowers hn (show (25/24:ℝ) ≤ 9/4 by norm_num)
  have hAmono : Monotone (angularFactor N) :=
    monotone_twoPowers hn (show (25/24:ℝ) ≤ 7/4 by norm_num)
  have hFn (i : Fin 6) : (N : ℝ) ≤ frequency N i :=
    congrFun hFrequency i ▸ le_twoPowers (r := 25/24) (s := 9/4) hn (by norm_num) (by norm_num) i
  have hAn (i : Fin 6) : (N : ℝ) ≤ angularFactor N i :=
    le_twoPowers hn (by norm_num) (by norm_num) i
  have hF (i : Fin 6) : 0 < frequency N i := by linarith [hFn i]
  have hA (i : Fin 6) : 0 < angularFactor N i := by linarith [hAn i]
  have hs (i : Fin 6) : s i = κ i * angularFactor N i := chosenScale_factor hNpos i (κ i)
  have hData (i : Fin 6) : Q*(N : ℝ) ≤ s i := by
    rw [hs i]
    exact mul_le_mul (hlo i) (hAn i) (by positivity) (hκ₀ i).le
  have hNsi (i : Fin 6) : (N : ℝ) ≤ s i :=
    (le_mul_of_one_le_left (by positivity) hQ1).trans (hData i)
  have hsi (i : Fin 6) : 1 ≤ s i := hn.trans (hNsi i)
  have hsiMin (i : Fin 6) : 2 ≤ d * s i :=
    hdN.trans (mul_le_mul_of_nonneg_left (hNsi i) hd.le)
  have hStepAng (i j : Fin 6) (hij : i < j) : Q*s i ≤ s j := by
    rw [hs i, hs j, ← mul_assoc]
    exact mul_le_mul (hstep i j hij) (hAmono hij.le) (hA i).le (hκ₀ j).le
  have hGap {s t : ℝ} (hs : 1 ≤ s) (hst : Q*s ≤ t) : D*s+2 < d*t := by
    calc
      D*s+2 ≤ (D+2)*s := by linarith
      _ < (d*Q)*s := mul_lt_mul_of_pos_right hDegree (by positivity)
      _ ≤ d*t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hst hd.le
  have hK (i : Fin 6) : 0 < K i := mul_pos (hκ₀ i) (hF i)
  have hUpper (i : Fin 6) : K i ≤ M * frequency N i :=
    mul_le_mul_of_nonneg_right (hhi i) (hF i).le
  let B := fun i => roundedBand d D (s i) hd hD.le (hsi i) (hsiMin i)
  let A := roundedBand d D N hd hD.le hn hdN
  have hApart (i j : Fin 6) (hij : i < j) : Disjoint (B i).band (B j).band :=
    roundedBand_apart hd hD.le (hsi i) (hsi j) (hsiMin i) (hsiMin j) (hGap (hsi i) (hStepAng i j hij))
  refine ⟨{
    sampleThreshold := hSample
    carrierPositive := hK
    carrierUpper := hUpper
    frequencyBounds := fun i => ⟨?_, (hUpper i).trans
      (mul_le_mul_of_nonneg_right hCM (hF i).le)⟩
    separated := fun i j hij => ?_
    angularGap := fun i j hij => (mul_lt_mul_of_pos_right hSep (by linarith [hsi i])).trans_le
      (hStepAng i j hij)
    dataGap := fun i => (mul_lt_mul_of_pos_right hSep (by positivity)).trans_le (hData i)
    bands := B
    dataBand := A
    bandBounds := fun i => roundedBand_bounds hd hD.le (hsi i) (hsiMin i) hCd hCD
    bandContains := fun i _ => roundedBand_contains hd hD.le (hsi i) (hsiMin i)
    dataContains := fun _ => roundedBand_contains hd hD.le hn hdN
    angularSeparated := fun i j hij => (lt_or_gt_of_ne hij).elim (hApart i j) fun h => (hApart j i h).symm
    dataDegrees := roundedBand_bounds hd hD.le hn hdN hCd hCD
    pilotApart := fun i => roundedBand_apart hd hD.le hn (hsi i) hdN (hsiMin i) (hGap hn (hData i))
    rimCount := fun i hi => ite_eq_left hi
    grazingCount := fun i hi => ite_eq_right (not_lt.mpr hi)
    countBounds := fun i => ?_
    sampled := fun i => pilotRegisterSample_original hSample i (hK i) (hUpper i) }⟩
  · have h1C : 1 ≤ C := (hκ₁ i).trans ((hhi i).trans hCM)
    calc
      frequency N i / C ≤ frequency N i := (div_le_iff₀ hCpos).mpr
        (le_mul_of_one_le_right (hF i).le h1C)
      _ ≤ K i := le_mul_of_one_le_left (hF i).le (hκ₁ i)
  · calc
      max 2 separation * K i = (max 2 separation * κ i) * frequency N i := by
        change _ * (_ * _) = _
        rw [mul_assoc]
      _ < κ j * frequency N i := mul_lt_mul_of_pos_right (hκsep i j hij) (hF i)
      _ ≤ K j := mul_le_mul_of_nonneg_left (hFmono hij.le) (hκ₀ j).le
  · by_cases hi : i.val < 2
    · have hp : 2*M ≤ (N : ℝ)^(35/12:ℝ) := hnM.trans (le_twoPowers
        (r := 35/12) (s := 35/12) hn (by norm_num) (by norm_num) i |>.trans_eq (by simp))
      change _ ≤ (levels N i (K i) : ℝ) ∧ _
      simp only [levels, pilotChosenRegisterPower, K, frequency, hi, ite_true,
        rimCountArgument hNpos (κ i)]
      exact count_floor_bounds (hκ₁ i) (hhi i) hp
    · have hp : 2*M ≤ (N : ℝ)^(7/4:ℝ) := hnM.trans (le_twoPowers
        (r := 7/4) (s := 7/4) hn (by norm_num) (by norm_num) i |>.trans_eq (by simp))
      have h := count_floor_bounds (k := 1) le_rfl ((hκ₁ i).trans (hhi i)) hp
      simpa [levels, pilotChosenRegisterPower, hi] using h

end QG.Scalar.Measurements.Stations
