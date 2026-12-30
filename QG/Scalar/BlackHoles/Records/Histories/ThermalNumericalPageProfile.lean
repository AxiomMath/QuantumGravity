import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakCalibration
import QG.Scalar.BlackHoles.Records.Histories.ThermalPageFlow
import QG.Scalar.BlackHoles.Records.Memory.ClassicalEntropy

/-! The clipped history score on compact live cuts. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Page (z h capacity curve)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The two spectral bounds of the incoming column, stated on its nonzero spectrum. -/
def OldColumnSpectrumBounds {A : Type} [Fintype A] (p : A → ℝ)
    (center rankError eigenError : ℝ) : Prop :=
  Real.log ((Finset.univ.filter fun j => p j ≠ 0).card : ℝ) ≤ center + rankError ∧
    ∀ j, p j ≤ Real.exp (-center + eigenError)

/-- A log-rank bound and a maximum eigenvalue bound control the mean absolute
surprisal deviation, even when zero eigenvalues are included in the index type. -/
theorem oldColumn_meanAbsSurprisal_le {A : Type} [Fintype A] (p : A → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    {center rankError eigenError : ℝ} (he : 0 ≤ eigenError)
    (hs : OldColumnSpectrumBounds p center rankError eigenError) :
    (∑ j, p j * |-Real.log (p j) - center|) ≤ rankError + 2 * eigenError := by
  let S := Finset.univ.filter fun j => p j ≠ 0
  have hadd : ∑ j ∈ S, p j = 1 := by
    rw [← hp₁]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
      not_ne_iff.mp fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
  have hS : S.Nonempty := by
    by_contra h
    have h' := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h', Finset.sum_empty] at hadd
    norm_num at hadd
  let : Nonempty ↥S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hent := entropy_le_log_card (fun j : ↥S => p j) (fun j => hp j)
    ((Finset.sum_coe_sort S p).trans hadd)
  rw [Fintype.card_coe, Finset.sum_coe_sort S (fun j => entropyWeight (p j))] at hent
  have hpoint (j : A) (hj : j ∈ S) :
      p j * |-Real.log (p j) - center| ≤
        entropyWeight (p j) - p j * center + p j * (2 * eigenError) := by
    have hpj : 0 < p j :=
      lt_of_le_of_ne (hp j) (Finset.mem_filter.mp hj).2.symm
    have hlog := Real.log_le_log hpj (hs.2 j)
    rw [Real.log_exp] at hlog
    have hh : |-Real.log (p j) - center| ≤ -Real.log (p j) - center + 2 * eigenError :=
      abs_le.mpr ⟨by linarith only [hlog], by linarith only [he]⟩
    convert mul_le_mul_of_nonneg_left hh (hp j) using 1
    unfold entropyWeight
    ring
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hadd, one_mul, one_mul] at hsum
  have hsupp : (∑ j ∈ S, p j * |-Real.log (p j) - center|) =
      ∑ j, p j * |-Real.log (p j) - center| := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hzero : p j = 0 :=
      not_ne_iff.mp fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    rw [hzero, zero_mul]
  rw [hsupp] at hsum
  linarith only [hsum, hent, hs.1]

private theorem page_abs_min_sub_min (a b c e : ℝ) :
    |min a b - min c e| ≤ |a - c| + |b - e| := by
  have ha := abs_le.mp (le_of_eq (rfl : |a - c| = |a - c|))
  have hb := abs_le.mp (le_of_eq (rfl : |b - e| = |b - e|))
  rcases le_total a b with hab | hba <;> rcases le_total c e with hce | hec
  · rw [min_eq_left hab, min_eq_left hce]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [min_eq_left hab, min_eq_right hec]
    exact abs_le.mpr ⟨by linarith only [ha.1, hec, abs_nonneg (b - e)],
      by linarith only [hb.2, hab, abs_nonneg (a - c)]⟩
  · rw [min_eq_right hba, min_eq_left hce]
    exact abs_le.mpr ⟨by linarith only [hb.1, hce, abs_nonneg (a - c)],
      by linarith only [ha.2, hba, abs_nonneg (b - e)]⟩
  · rw [min_eq_right hba, min_eq_right hec]
    exact le_add_of_nonneg_left (abs_nonneg _)

private theorem page_pathLaw_le_one (hR : 0 < R) (π : Path t) (m : ℕ) :
    pathLaw t π m ≤ 1 := by
  unfold pathLaw
  apply Finset.prod_le_one₀
  · intro u _
    split_ifs
    · exact contactLaw_nonneg t hR u _ _
    · exact zero_le_one
  · intro u _
    split_ifs
    · have hsum := contactLaw_sum t hR u (s := prior t π u.val) (Nat.sub_le s₀ _)
      rw [← hsum]
      exact Finset.single_le_sum (f := fun k : Fin (s₀ + 1) =>
        contactLaw t u (prior t π u.val) k.val)
        (fun j _ => contactLaw_nonneg t hR u _ _) (Finset.mem_univ (π u))
    · rfl

private theorem page_logDimension_nonneg (s : ℕ) :
    0 ≤ Real.log (D d R s : ℝ) :=
  Real.log_nonneg (by exact_mod_cast dim_pos d R s)

private theorem page_logDimension_le (hR : 0 < R) {l s : ℕ} (hls : l ≤ s) :
    Real.log (D d R l : ℝ) ≤ d.rate * massLevel d R s ^ 2 := by
  have hmass : massLevel d R l ≤ massLevel d R s :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hls) (div_nonneg d.positive.2.1.le hR.le)
  have hm₀ : 0 ≤ massLevel d R l := mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hdim : (D d R l : ℝ) ≤ Real.exp (d.rate * massLevel d R l ^ 2) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hlog := Real.log_le_log (by exact_mod_cast dim_pos d R l) hdim
  rw [Real.log_exp] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀ hmass 2)
    d.positive.2.2.2.2.2.1.le)

private theorem page_clip_nonneg {A : Type} [Fintype A] (hR : 0 < R) (m : ℕ)
    (p : A → ℝ) (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (j : A) (π : Path t) :
    0 ≤ min (-Real.log (p j) - Real.log (pathLaw t π m))
      (Real.log (D d R (prior t π m) : ℝ)) := by
  have hp' : p j ≤ 1 := hp₁ ▸ Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)
  exact le_min (sub_nonneg.mpr ((Real.log_nonpos (pathLaw_nonneg t hR π m)
    (page_pathLaw_le_one t hR π m)).trans (neg_nonneg.mpr (Real.log_nonpos (hp j) hp'))))
    (page_logDimension_nonneg _)

/-- The weighted history test yields a finite clipped-score estimate. Its
failure term is charged only the capacity cap, uniformly in the old weights. -/
theorem thermalNumericalEntropy_retainedWindow {A : Type} [Fintype A]
    (hR : 0 < R) {m floor : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (p : A → ℝ) (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    {center radius width tail cap : ℝ} (hw : 0 ≤ width) (hr : 0 ≤ radius)
    (hcap₀ : 0 ≤ cap) (hcap : d.rate * massLevel d R s₀ ^ 2 ≤ cap)
    (href : min (center + thermalEntropyReference t m)
      (d.rate * (R * t.flow (thermalPrefixDate t m)) ^ 2) ∈ Icc 0 cap)
    (hretained : 1 - tail ≤ ∑ π ∈ thermalRetainedHistoryPaths t m floor τ radius
      (thermalEntropyReference t m - width) (thermalEntropyReference t m + width),
        pathLaw t π m) :
    |thermalPeakNumericalEntropy t m p - min (center + thermalEntropyReference t m)
      (d.rate * (R * t.flow (thermalPrefixDate t m)) ^ 2)| ≤
        (∑ j, p j * |-Real.log (p j) - center|) + width +
          (Real.log 2 + d.rate * (radius / R * (2 * |R * t.flow (thermalPrefixDate t m)| +
            radius / R))) + cap * tail := by
  let T := thermalEntropyReference t m
  let mass := R * t.flow (thermalPrefixDate t m)
  let C := d.rate * mass ^ 2
  let q := min (center + T) C
  let b := Real.log 2 + d.rate * (radius / R * (2 * |mass| + radius / R))
  let E := thermalWindowTest t m floor radius (T - width) (T + width)
  let score (j : A) (π : Path t) :=
    min (-Real.log (p j) - Real.log (pathLaw t π m))
      (Real.log (D d R (prior t π m) : ℝ))
  have hb : 0 ≤ b := by
    dsimp only [b]
    have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hrate := d.positive.2.2.2.2.2.1
    positivity
  have hbad : pathEventWeight t (fun π => ¬ E π) ≤ tail := by
    have htotal : pathEventWeight t E + pathEventWeight t (fun π => ¬ E π) = 1 := by
      unfold pathEventWeight
      rw [← Finset.sum_add_distrib, ← path_probability_sum t hR]
      exact Finset.sum_congr rfl fun π _ => by by_cases h : E π <;> simp [h]
    have hweights := thermalRetainedHistoryPaths_weight_eq t hR (floor := floor) hm τ radius
      (T - width) (T + width)
    change 1 - tail ≤ ∑ π ∈ thermalRetainedHistoryPaths t m floor τ radius
      (T - width) (T + width), pathLaw t π m at hretained
    rw [hweights] at hretained
    linarith only [htotal, hretained]
  have hpoint (j : A) (π : Path t) :
      |score j π - q| ≤ |-Real.log (p j) - center| + width + b +
        (if E π then 0 else cap) := by
    by_cases hπ : E π
    · have hπ' := hπ.2.2.2
      have hsurp : |-Real.log (pathLaw t π m) - T| ≤ width :=
        abs_le.mpr ⟨by linarith only [hπ'.1], by linarith only [hπ'.2]⟩
      have hdim : |Real.log (D d R (prior t π m) : ℝ) - C| ≤ b :=
        thermalWindowTest_logDimension t hR hπ
      have hadd : |-Real.log (p j) - Real.log (pathLaw t π m) - (center + T)| ≤
          |-Real.log (p j) - center| + width := by
        rw [show -Real.log (p j) - Real.log (pathLaw t π m) - (center + T) =
          (-Real.log (p j) - center) + (-Real.log (pathLaw t π m) - T) by ring]
        exact (abs_add_le ..).trans (add_le_add_right hsurp _)
      simpa only [ite_eq_left hπ, add_zero] using
        (page_abs_min_sub_min _ _ _ _).trans (add_le_add hadd hdim)
    · have hnonneg : 0 ≤ score j π := page_clip_nonneg t hR m p hp hp₁ j π
      have hle : score j π ≤ cap := (min_le_right _ _).trans
        ((page_logDimension_le hR (Nat.sub_le s₀ _)).trans hcap)
      have hdiff : |score j π - q| ≤ cap :=
        abs_le.mpr ⟨by linarith only [hnonneg, href.2], by linarith only [hle, href.1]⟩
      rw [ite_eq_right hπ]
      exact hdiff.trans (le_add_of_nonneg_left (by positivity))
  have hsum (j : A) :
      |(∑ π, probability t π * score j π) - q| ≤
        |-Real.log (p j) - center| + width + b + cap * tail := by
    have hs : (∑ π, probability t π * (if E π then 0 else cap)) =
        cap * pathEventWeight t (fun π => ¬ E π) := by
      rw [pathEventWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by by_cases h : E π <;> simp [h, mul_comm]
    calc
      _ = |∑ π, probability t π * (score j π - q)| := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          path_probability_sum t hR, one_mul]
      _ ≤ ∑ π, probability t π * |score j π - q| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [abs_mul, abs_of_nonneg (path_probability_nonneg t hR _)]
      _ ≤ ∑ π, probability t π * (|-Real.log (p j) - center| + width + b +
          (if E π then 0 else cap)) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpoint j π)
          (path_probability_nonneg t hR π)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          path_probability_sum t hR, one_mul, hs]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hbad hcap₀) _
  change |(∑ j, p j * ∑ π, probability t π * score j π) - q| ≤ _
  calc
    _ = |∑ j, p j * ((∑ π, probability t π * score j π) - q)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul]
    _ ≤ ∑ j, p j * |(∑ π, probability t π * score j π) - q| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp only [abs_mul, abs_of_nonneg (hp _)]
    _ ≤ ∑ j, p j * (|-Real.log (p j) - center| + width + b + cap * tail) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsum j) (hp j)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp₁, one_mul, b, mass]

private theorem page_ports_bound (hR : 1 ≤ R) {B : ℝ}
    (hround : (t.rounds : ℝ) ≤ B * R ^ 2) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (m : ℝ) + 1 ≤ ((d.list.card : ℝ) / d.δ * B + 1) * R ^ 4 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ :=
    (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2) hδ.le)
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by ring
  have hm' : (m : ℝ) ≤ (t.slots : ℝ) * t.rounds := by exact_mod_cast hm
  calc
    _ ≤ ((d.list.card : ℝ) / d.δ * R ^ 2) * (B * R ^ 2) + R ^ 4 :=
      add_le_add (hm'.trans (mul_le_mul hslots hround (Nat.cast_nonneg _) (by positivity)))
        (one_le_pow₀ hR)
    _ = _ := by ring

/-- At a fixed mesh the scaled mass and surprisal widths and the numerical
exceptional weight can all be made arbitrarily small, uniformly in live cuts. -/
theorem thermalNumericalRetainedWindow_eventually {x₀ x₁ M B δ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
        x₁ ≤ t.flow (thermalPrefixDate t m) →
        ∃ radius width : ℝ, radius ∈ Icc 0 (δ * R ^ 2) ∧ width ∈ Icc 0 (δ * R ^ 2) ∧
          ∀ τ : Path t, 1 - δ ≤
            ∑ π ∈ thermalRetainedHistoryPaths t m (thermalMassFloor d x₀ R) τ radius
              (thermalEntropyReference t m - width) (thermalEntropyReference t m + width),
              pathLaw t π m := by
  obtain ⟨c, W, K, L, Q, C, ηmax, hc, _hW, hK, hL, hQ, hC, hηmax, hwindow⟩ :=
    thermalRetainedHistory_mass_uniform (F := F) hx₀ hx₁ hM hB
  let U := Real.exp W
  let P := (d.list.card : ℝ) / d.δ * B + 1
  let η := min ηmax (min (δ / (2 * B * U)) (δ / (2 * (B + L * B * U))))
  have hU : 0 < U := Real.exp_pos _
  have hη : 0 < η := lt_min hηmax (lt_min (by positivity) (by positivity))
  have hηmax' : η ≤ ηmax := min_le_left _ _
  have hηR : η * B * U ≤ δ / 2 := by
    have hle : η ≤ δ / (2 * B * U) :=
      (min_le_right ηmax _).trans (min_le_left _ _)
    have he := (le_div_iff₀ (show 0 < 2 * B * U by positivity)).mp hle
    linarith only [he, show η * (2 * B * U) = 2 * (η * B * U) by ring]
  have hηW : η * B + L * (η * B * U) ≤ δ / 2 := by
    have hle : η ≤ δ / (2 * (B + L * B * U)) :=
      (min_le_right ηmax _).trans (min_le_right _ _)
    have he := (le_div_iff₀ (show 0 < 2 * (B + L * B * U) by positivity)).mp hle
    linarith only [he, show η * (2 * (B + L * B * U)) = 2 * (η * B + L * (η * B * U)) by ring]
  have ht₂ : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hinv : Tendsto (fun R : ℝ => (1 + Real.log R) / R ^ 2) atTop (𝓝 0) := by
    have hf : Tendsto (fun R : ℝ => (1 + Real.log R) / R) atTop (𝓝 0) := by
      simpa only [add_div, one_div, id_eq, add_zero] using
        (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
    have hg := hf.div_atTop tendsto_id
    refine hg.congr' ?_
    exact Filter.Eventually.of_forall fun R => by simp only [id_eq, div_div, pow_two]
  have hSmallR : Tendsto (fun R : ℝ => c * U / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht₂
  have hSmallW : Tendsto (fun R : ℝ => (C * (1 + Real.log R) + Q + L * (c * U)) / R ^ 2)
      atTop (𝓝 0) := by
    have h := (hinv.const_mul C).add
      (tendsto_const_nhds.div_atTop ht₂ : Tendsto (fun R : ℝ => (Q + L * (c * U)) / R ^ 2) atTop (𝓝 0))
    convert h using 1
    · ext R
      simp only [add_div, mul_div_assoc]
      ring
    · simp
  let κ := η ^ 2 * B / (4 * K)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hTail : Tendsto (fun R : ℝ => 4 * P * (R ^ 4 * Real.exp (-(κ * R ^ 2)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 κ hκ).comp ht₂
    have h' : Tendsto (fun R : ℝ => R ^ 4 * Real.exp (-(κ * R ^ 2))) atTop (𝓝 0) := by
      refine h.congr' (Filter.Eventually.of_forall fun R => ?_)
      dsimp only [Function.comp_apply]
      rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, neg_mul]
    simpa only [mul_zero] using h'.const_mul (4 * P)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hwindow,
    hSmallR.eventually (gt_mem_nhds (half_pos hδ)), hSmallW.eventually (gt_mem_nhds (half_pos hδ)),
    hTail.eventually (gt_mem_nhds hδ)] with R hR hwindowR hrad hwidth htail
  intro s₀ t hstart hround m hm hdate hx
  let radius := (η * (B * R ^ 2) + c) * U
  let width := η * (B * R ^ 2) + (C * (1 + Real.log R) + Q + L * radius)
  let tail := ((m : ℝ) + 1) * (2 * Real.exp (-(η ^ 2 * (B * R ^ 2) / (4 * K))))
  have hR₀ := zero_lt_one.trans_le hR
  have hR₂ := sq_pos_of_pos hR₀
  have hlog := Real.log_nonneg hR
  have hr₀ : 0 ≤ radius := by dsimp only [radius]; positivity
  have hr : radius ≤ δ * R ^ 2 := by
    have hqa := (div_lt_iff₀ hR₂).mp hrad
    have hqb := mul_le_mul_of_nonneg_right hηR hR₂.le
    dsimp only [radius]
    nlinarith only [hqa, hqb]
  have hw : width ≤ δ * R ^ 2 := by
    have hqa := (div_lt_iff₀ hR₂).mp hwidth
    have hqb := mul_le_mul_of_nonneg_right hηW hR₂.le
    dsimp only [width, radius]
    nlinarith only [hqa, hqb]
  have ht : 2 * tail ≤ δ := by
    refine le_trans ?_ htail.le
    have heq : η ^ 2 * (B * R ^ 2) / (4 * K) = κ * R ^ 2 := by dsimp only [κ]; ring
    dsimp only [tail]
    rw [heq]
    calc
      _ ≤ 2 * ((P * R ^ 4) * (2 * Real.exp (-(κ * R ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (page_ports_bound t hR hround hm) (by positivity)) (by norm_num)
      _ = _ := by ring
  refine ⟨radius, width, ⟨hr₀, hr⟩, ⟨by dsimp only [width]; positivity, hw⟩, fun τ => ?_⟩
  have hmod : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let z₀ : Draw t := fun _ => (fun _ _ => 0, 0)
  have h := ((hwindowR t hstart hround hm hdate hx hη.le hηmax').2 τ z₀ 0).1
  exact (sub_le_sub_left ht 1).trans h

private theorem page_production_nonneg {y : ℝ} (hy : y ∈ Icc 120 t.endDate) :
    0 ≤ thermalPageProduction t y := by
  apply intervalIntegral.integral_nonneg hy.1
  intro u hu
  exact (production_pos d F (d.positive.2.2.2.1.1.trans_le
    (t.solution.2.2.2 u ⟨hu.1, hu.2.trans hy.2⟩).1)).le

/-- At a fixed mesh, the numerical score divided by the area scale follows
the minimum of incoming entropy plus production and scheduled capacity. -/
theorem thermalNumericalEntropy_eventually_design_profile {x₀ x₁ M B ε : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
        x₁ ≤ t.flow (thermalPrefixDate t m) →
        ∀ {A : Type} [Fintype A] (p : A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
          ∀ {old rankError eigenError : ℝ}, 0 ≤ old → 0 ≤ eigenError →
            OldColumnSpectrumBounds p (R ^ 2 * old) rankError eigenError →
            rankError + 2 * eigenError ≤ ε / 2 * R ^ 2 →
            |thermalPeakNumericalEntropy t m p / R ^ 2 -
              min (old + thermalPageProduction t (thermalPrefixDate t m))
                (thermalPageCapacity t (thermalPrefixDate t m))| < ε := by
  let L := d.rate * M ^ 2
  let H := 1 + d.rate * (2 * M + 1) + L
  let δ := min 1 (ε / (4 * H))
  have hrate := d.positive.2.2.2.2.2.1
  have hM₀ := d.positive.2.2.2.1.1.trans_le hM
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδH : H * δ ≤ ε / 4 := by
    have hδ' : δ ≤ ε / (4 * H) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp hδ'
    linarith only [h, show δ * (4 * H) = 4 * (H * δ) by ring]
  have hrounding : Tendsto (fun R : ℝ => Real.log 2 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    thermalNumericalRetainedWindow_eventually (F := F) hx₀ hx₁ hM hB hδ,
    hrounding.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
    with R hR hwin hrounding
  intro s₀ t hstart hround m hm hdate hx A _ p hp hp₁ old rankError eigenError
    hold heigen hspectrum hSpectralBudget
  let y := thermalPrefixDate t m
  let mass := R * t.flow y
  have hR₂ := sq_pos_of_pos hR
  have hy : y ∈ Icc 120 t.endDate := thermalPrefixDate_mem t hR le_rfl hdate
  have hstart' : massLevel d R s₀ ≤ M * R := (div_le_iff₀ hR).mp hstart
  have hstart₀ : 0 ≤ massLevel d R s₀ :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hflow := scheduleFlow_mem_massInterval t hstart hy
  have hflow₀ : 0 ≤ t.flow y := d.positive.2.2.2.1.1.le.trans hflow.1
  have hmass : |mass| ≤ R * M := by
    rw [abs_of_nonneg (mul_nonneg hR.le hflow₀)]
    exact mul_le_mul_of_nonneg_left hflow.2 hR.le
  have hcap : d.rate * massLevel d R s₀ ^ 2 ≤ L * R ^ 2 := by
    calc
      _ ≤ d.rate * (M * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hstart₀ hstart' 2) hrate.le
      _ = _ := by dsimp only [L]; ring
  have hRefNonneg : 0 ≤ thermalEntropyReference t m :=
    mul_nonneg hR₂.le (page_production_nonneg t hy)
  have hRef :
      min (R ^ 2 * old + thermalEntropyReference t m) (d.rate * mass ^ 2) ∈ Icc 0 (L * R ^ 2) := by
    refine ⟨le_min (add_nonneg (mul_nonneg hR₂.le hold) hRefNonneg) (by positivity), ?_⟩
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hR.le hflow₀) (le_abs_self mass |>.trans hmass) 2)
        hrate.le).trans_eq ?_)
    dsimp only [L]
    ring
  obtain ⟨radius, width, hr, hw, hretained⟩ := hwin t hstart hround hm hdate hx
  let τ : Path t := fun _ => 0
  have hfinite := thermalNumericalEntropy_retainedWindow t hR hm τ p hp hp₁ hw.1 hr.1
    (mul_nonneg hL hR₂.le) hcap hRef (hretained τ)
  have holdErr := (oldColumn_meanAbsSurprisal_le p hp hp₁ heigen hspectrum).trans hSpectralBudget
  have hrad : radius / R ≤ δ * R := by
    apply (div_le_iff₀ hR).mpr
    simpa only [pow_two, mul_assoc] using hr.2
  have hr₀ : 0 ≤ radius / R := div_nonneg hr.1 hR.le
  have hdim : d.rate * (radius / R * (2 * |mass| + radius / R)) ≤
      d.rate * (2 * M + 1) * δ * R ^ 2 := by
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 2))
      (hrad.trans (mul_le_of_le_one_left hR.le hδ₁))
    calc
      _ ≤ d.rate * ((δ * R) * (2 * (R * M) + R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hrad h₁ (by positivity) (by positivity)) hrate.le
      _ = _ := by ring
  have htotal : |thermalPeakNumericalEntropy t m p -
      min (R ^ 2 * old + thermalEntropyReference t m) (d.rate * mass ^ 2)| < ε * R ^ 2 := by
    have hrounding := (div_lt_iff₀ hR₂).mp hrounding
    have hbudget := mul_le_mul_of_nonneg_right hδH hR₂.le
    have hfinite' := hfinite.trans (add_le_add (add_le_add (add_le_add holdErr hw.2)
      (add_le_add_right hdim _)) (le_refl _))
    dsimp only [H] at hbudget
    linarith only [hfinite', hrounding, hbudget,
      show (1 + d.rate * (2 * M + 1) + L) * δ * R ^ 2 =
        δ * R ^ 2 + d.rate * (2 * M + 1) * δ * R ^ 2 + L * R ^ 2 * δ by ring]
  have hNorm : min (R ^ 2 * old + thermalEntropyReference t m) (d.rate * mass ^ 2) / R ^ 2 =
      min (old + thermalPageProduction t y) (thermalPageCapacity t y) := by
    rw [← min_div_div_right hR₂.le]
    congr 1
    · change (R ^ 2 * old + R ^ 2 * thermalPageProduction t y) / R ^ 2 = _
      field_simp [hR.ne']
    · unfold thermalPageCapacity mass
      field_simp [hR.ne']
  rw [← hNorm, ← sub_div, abs_div, abs_of_pos hR₂]
  exact (div_lt_iff₀ hR₂).mpr htotal

private theorem numericalPage_mass_antitone {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (F : Barrier) (i : Bool) : Antitone (z a F i) := by
  have hα := QG.Scalar.Barriers.alpha_pos F
  intro u v huv
  unfold z
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left huv (by positivity)) _) le_rfl)
    (by norm_num)

private theorem numericalPage_mass_pos {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (F : Barrier) (i : Bool) {y : ℝ} (hy : y < QG.Canonical.BH.extinction a F i) :
    0 < z a F i y := by
  have hα : 0 < 3 * alpha F := by positivity [QG.Scalar.Barriers.alpha_pos F]
  rw [QG.Canonical.BH.extinction, lt_div_iff₀ hα] at hy
  have hrad : 0 < QG.Canonical.BH.mf a i ^ 3 - 3 * alpha F * y := by linarith
  rw [z, max_eq_left hrad.le]
  exact Real.rpow_pos_of_pos hrad _

private theorem numericalPage_h_nonneg {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (F : Barrier) (i : Bool) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ h a F i y := by
  have hmf : 0 ≤ QG.Canonical.BH.mf a i :=
    (by norm_num : (0 : ℝ) ≤ 31 / 32).trans (a.calibration i).1.1.le
  have hz₀ : z a F i 0 = QG.Canonical.BH.mf a i := by
    rw [z, mul_zero, sub_zero, max_eq_left (pow_nonneg hmf 3)]
    simpa only [Nat.cast_ofNat, one_div] using Real.pow_rpow_inv_natCast hmf (by decide : (3 : ℕ) ≠ 0)
  have hz := (numericalPage_mass_antitone a F i hy).trans_eq hz₀
  have hmass : 0 ≤ z a F i y := Real.rpow_nonneg (le_max_right _ _) _
  unfold h
  exact mul_nonneg (div_nonneg (QG.Scalar.Barriers.sigmaRate_pos F).le
    (by positivity [QG.Scalar.Barriers.alpha_pos F]))
    (sub_nonneg.mpr (pow_le_pow_left₀ hmass hz 2))

/-- Compact live-cut convergence for the actual numerical clipped entropy.
The spectrum premise consists of the incoming log rank and maximum weight
bounds. The radius threshold can depend on the fixed mesh and round budget. -/
theorem thermalNumericalEntropy_frozen_page_profile {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (F : Barrier) (i : Bool)
    {Y ε : ℝ} (hY : 120 ≤ Y) (hYref : Y < QG.Canonical.BH.extinction a F i)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ (d : Mesh) {B : ℝ}, 0 < B →
        d.list = lines → d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η → d.θ < η →
        ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
          |t.flow 120 - z a F i 120| ≤ η → (t.rounds : ℝ) ≤ B * R ^ 2 →
          ∀ {A : Type} [Fintype A] (p : A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
            OldColumnSpectrumBounds p (R ^ 2 * h a F i 120)
              (ε / 4 * R ^ 2) (ε / 4 * R ^ 2) →
            ∀ m, thermalPrefixDate t m ∈ Icc 120 Y →
              |thermalPeakNumericalEntropy t m p / R ^ 2 - curve a F i (thermalPrefixDate t m)| < 2 * ε := by
  let M := z a F i 120 + 1
  let x₁ := z a F i Y / 2
  let x₀ := x₁ / 2
  let ξ := min (ε / 4) x₁
  have hzY := numericalPage_mass_pos a F i hYref
  have hx₁ : 0 < x₁ := half_pos hzY
  have hx₀ : 0 < x₀ := half_pos hx₁
  have hxlt : x₀ < x₁ := half_lt_self hx₁
  have hξ : 0 < ξ := lt_min (by positivity) hx₁
  have hM : 1 ≤ M := le_add_of_nonneg_left (show 0 ≤ z a F i 120 from
    Real.rpow_nonneg (le_max_right _ _) _)
  obtain ⟨N, hN⟩ := thermalPageFlow_frozen_profile a F i hY hYref hξ
  refine ⟨N, fun lines hlines => ?_⟩
  obtain ⟨η, hη, hflow⟩ := hN lines hlines
  refine ⟨min η 1, lt_min hη zero_lt_one, fun d B hB hlist hδ hr hv hθ => ?_⟩
  have hη₁ : min η 1 ≤ η := min_le_left _ _
  have hθM : d.θ ≤ M := hθ.le.trans ((min_le_right _ _).trans hM)
  have hdesign := thermalNumericalEntropy_eventually_design_profile (F := F)
    hx₀ hxlt hθM hB (show 0 < 3 * ε / 2 by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdesign] with R hR hdesignR
  intro s₀ t hinit hround A _ p hp hp₁ hspec m hm
  have hstart : massLevel d R s₀ / R ≤ M := by
    rw [← t.solution.2.1]
    have h := (abs_le.mp hinit).2.trans (min_le_right η 1)
    dsimp only [M]
    linarith only [h]
  let y := thermalPrefixDate t m
  obtain ⟨hy, hmass, hprod, hcap, _⟩ := hflow t (h a F i 120) hlist
    (hδ.trans_le hη₁) (hr.trans_le hη₁) (hv.trans_le hη₁) (hθ.trans_le hη₁)
    (hinit.trans hη₁) (by simpa only [sub_self, abs_zero] using hη.le) y hm
  have hmy : x₁ ≤ t.flow y := by
    have hlo := (abs_lt.mp hmass).1
    have hξ' : ξ ≤ x₁ := min_le_right _ _
    have hz := numericalPage_mass_antitone a F i hm.2
    dsimp only [x₁] at *
    linarith only [hlo, hξ', hz]
  have hmtotal := ((thermalPrefixDate_le_endDate_iff t hR m).mp hy.2).trans
    (thermalFinalPrefix_le_total t hR)
  have hSpectralBudget : ε / 4 * R ^ 2 + 2 * (ε / 4 * R ^ 2) ≤ (3 * ε / 2) / 2 * R ^ 2 := by ring_nf; rfl
  have hs := hdesignR t hstart hround hmtotal hy.2 hmy p hp hp₁
    (numericalPage_h_nonneg a F i (by norm_num : (0 : ℝ) ≤ 120))
    (by positivity) hspec hSpectralBudget
  have hmin := page_abs_min_sub_min (h a F i 120 + thermalPageProduction t y)
    (thermalPageCapacity t y) (h a F i y) (capacity a F i y)
  calc
    _ ≤ |thermalPeakNumericalEntropy t m p / R ^ 2 -
          min (h a F i 120 + thermalPageProduction t y) (thermalPageCapacity t y)| +
        |min (h a F i 120 + thermalPageProduction t y) (thermalPageCapacity t y) -
          curve a F i y| := abs_sub_le _ _ _
    _ < _ := by
      change |thermalPeakNumericalEntropy t m p / R ^ 2 -
        min (h a F i 120 + thermalPageProduction t y) (thermalPageCapacity t y)| < _ at hs
      rw [curve]
      have hξ' : ξ ≤ ε / 4 := min_le_left _ _
      -- Each of the two deterministic errors uses half of the remaining allowance.
      change |min (h a F i 120 + thermalPageProduction t y) (thermalPageCapacity t y) -
        min (h a F i y) (capacity a F i y)| ≤ _ at hmin
      linarith only [hs, hmin, hprod, hcap, hξ']


/-- Once a cut has small remaining mass with high path probability, all later
cuts have small numerical entropy by monotonicity of the remaining level. -/
theorem thermalNumericalEntropy_tail_capacity {A : Type} [Fintype A]
    (hR : 0 < R) {k m : ℕ} (hkm : k ≤ m) (p : A → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    {mass tail cap : ℝ} (hcap₀ : 0 ≤ cap)
    (hcap : d.rate * massLevel d R s₀ ^ 2 ≤ cap)
    (htail : pathEventWeight t (fun π => mass < massLevel d R (prior t π k)) ≤ tail) :
    thermalPeakNumericalEntropy t m p ∈ Icc 0 (d.rate * mass ^ 2 + cap * tail) := by
  let E := fun π : Path t => mass < massLevel d R (prior t π k)
  let score (j : A) (π : Path t) :=
    min (-Real.log (p j) - Real.log (pathLaw t π m)) (Real.log (D d R (prior t π m) : ℝ))
  have hrate := d.positive.2.2.2.2.2.1
  have hmassgap (s : ℕ) : 0 ≤ massLevel d R s :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hpoint (j : A) (π : Path t) :
      score j π ≤ d.rate * mass ^ 2 + (if E π then cap else 0) := by
    refine (min_le_right _ _).trans ?_
    by_cases hπ : E π
    · rw [ite_eq_left hπ]
      exact ((page_logDimension_le hR (Nat.sub_le s₀ _)).trans hcap).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hπ, add_zero]
      have hm' : massLevel d R (prior t π k) ≤ mass := le_of_not_gt hπ
      exact (page_logDimension_le hR (prior_antitone t π hkm)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hmassgap _) hm' 2) hrate.le)
  have hsum (j : A) :
      (∑ π, probability t π * score j π) ≤ d.rate * mass ^ 2 + cap * tail := by
    have hweighted : (∑ π, probability t π * (if E π then cap else 0)) =
        cap * pathEventWeight t E := by
      rw [pathEventWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by by_cases h : E π <;> simp [h, mul_comm]
    calc
      _ ≤ ∑ π, probability t π * (d.rate * mass ^ 2 + (if E π then cap else 0)) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpoint j π)
          (path_probability_nonneg t hR π)
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          path_probability_sum t hR, one_mul, hweighted]
        exact add_le_add_right (mul_le_mul_of_nonneg_left htail hcap₀) _
  unfold thermalPeakNumericalEntropy
  change (∑ j, p j * ∑ π, probability t π * score j π) ∈ Icc 0 _
  refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (Finset.sum_nonneg fun π _ =>
    mul_nonneg (path_probability_nonneg t hR π) (page_clip_nonneg t hR m p hp hp₁ j π))), ?_⟩
  calc
    _ ≤ ∑ j, p j * (d.rate * mass ^ 2 + cap * tail) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsum j) (hp j)
    _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]


/-- The last compact live window controls the clipped score at all later cuts,
including the small-mass interval and terminal contacts. -/
theorem thermalNumericalEntropy_eventually_tail {x₀ x₁ M B δ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {k : ℕ}, k ≤ t.slots * t.rounds → thermalPrefixDate t k ≤ t.endDate →
        x₁ ≤ t.flow (thermalPrefixDate t k) →
        ∀ {A : Type} [Fintype A] (p : A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
          ∀ m ≥ k, thermalPeakNumericalEntropy t m p / R ^ 2 ∈
            Icc 0 (d.rate * (t.flow (thermalPrefixDate t k) + δ) ^ 2 + d.rate * M ^ 2 * δ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    thermalNumericalRetainedWindow_eventually (F := F) hx₀ hx₁ hM hB hδ] with R hR hwin
  intro s₀ t hstart hround k hk hdate hx A _ p hp hp₁ m hm
  let c := t.flow (thermalPrefixDate t k) + δ
  let C := d.rate * M ^ 2
  let E := fun π : Path t => R * c < massLevel d R (prior t π k)
  let τ : Path t := fun _ => 0
  have hR₂ := sq_pos_of_pos hR
  have hstart₀ : 0 ≤ massLevel d R s₀ :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg d.positive.2.1.le hR.le)
  have hcap : d.rate * massLevel d R s₀ ^ 2 ≤ C * R ^ 2 := by
    calc
      _ ≤ d.rate * (M * R) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hstart₀ ((div_le_iff₀ hR).mp hstart) 2) d.positive.2.2.2.2.2.1.le
      _ = _ := by dsimp only [C]; ring
  obtain ⟨radius, width, hr, _hw, hwin⟩ := hwin t hstart hround hk hdate hx
  let lo := thermalEntropyReference t k - width
  let hi := thermalEntropyReference t k + width
  let floor := thermalMassFloor d x₀ R
  let W := thermalWindowTest t k floor radius lo hi
  have hweight : 1 - δ ≤ pathEventWeight t W := by
    have h := hwin τ
    rw [thermalRetainedHistoryPaths_weight_eq t hR hk] at h
    exact h
  have hdisjoint (π : Path t) (hW : W π) : ¬ E π := by
    have h := massLevel_sub_thermalReference t hR k (prior t π k)
    have hle := ((le_abs_self _).trans hW.2.1).trans hr.2
    have hgap : (d.δ * (prior t π k : ℝ) - thermalPrefixReference t k) / R ^ 2 ≤ δ :=
      (div_le_iff₀ hR₂).mpr hle
    have hupper : massLevel d R (prior t π k) / R ≤ c := by
      change massLevel d R (prior t π k) / R ≤ t.flow (thermalPrefixDate t k) + δ
      linarith only [h, hgap]
    intro hE
    change R * c < massLevel d R (prior t π k) at hE
    exact (not_lt_of_ge ((div_le_iff₀ hR).mp hupper))
      (by simpa only [mul_comm R] using hE)
  have hbad : pathEventWeight t E ≤ δ := by
    have hsum : pathEventWeight t W + pathEventWeight t E ≤ 1 := by
      unfold pathEventWeight
      rw [← Finset.sum_add_distrib, ← path_probability_sum t hR]
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hW : W π
      · simp [hW, hdisjoint π hW]
      · by_cases hE : E π
        · simp [hW, hE]
        · simpa only [hW, hE, ite_false, zero_add] using path_probability_nonneg t hR π
    linarith only [hsum, hweight]
  have hC : 0 ≤ C := by
    have hrate := d.positive.2.2.2.2.2.1
    dsimp only [C]
    positivity
  have hp' := thermalNumericalEntropy_tail_capacity t hR hm p hp hp₁
    (mul_nonneg hC hR₂.le) hcap hbad
  refine ⟨div_nonneg hp'.1 hR₂.le, (div_le_iff₀ hR₂).mpr ?_⟩
  convert hp'.2 using 1
  dsimp only [c, C]
  ring


private theorem numericalPage_small_live_dates {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (F : Barrier) (i : Bool) (hjoin : 120 < QG.Canonical.BH.extinction a F i)
    {v : ℝ} (hv : 0 < v) :
    ∃ Y₀ Y : ℝ, 120 < Y₀ ∧ Y₀ < Y ∧ Y < QG.Canonical.BH.extinction a F i ∧
      z a F i Y₀ < v := by
  let e := QG.Canonical.BH.extinction a F i
  have hc : Continuous (z a F i) := by
    unfold z
    apply (Real.continuous_rpow_const (by norm_num)).comp
    fun_prop
  have he : z a F i e = 0 := by
    have hα : 0 < 3 * alpha F := by positivity [QG.Scalar.Barriers.alpha_pos F]
    have hid : 3 * alpha F * e = QG.Canonical.BH.mf a i ^ 3 := by
      dsimp only [e, QG.Canonical.BH.extinction]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hα.ne']
    rw [z, hid, sub_self, max_self, Real.zero_rpow (by norm_num)]
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := e)) v hv
  let c := min (ρ / 2) ((e - 120) / 2)
  have hc₀ : 0 < c := lt_min (half_pos hρ) (half_pos (sub_pos.mpr hjoin))
  have hc₁ : c ≤ ρ / 2 := min_le_left _ _
  have hc₂ : c ≤ (e - 120) / 2 := min_le_right _ _
  let Y₀ := e - c
  let Y := e - c / 2
  refine ⟨Y₀, Y, by dsimp only [Y₀]; linarith only [hc₂, hjoin],
    by dsimp only [Y₀, Y]; linarith only [hc₀], by dsimp only [Y]; linarith only [hc₀], ?_⟩
  have hy : dist Y₀ e < ρ := by
    rw [Real.dist_eq, show Y₀ - e = -c by dsimp only [Y₀]; ring,
      abs_neg, abs_of_pos hc₀]
    linarith only [hρ, hc₁]
  have hnear := hnear hy
  rw [he, Real.dist_eq, sub_zero,
    abs_of_nonneg (show 0 ≤ z a F i Y₀ from Real.rpow_nonneg (le_max_right _ _) _)] at hnear
  exact hnear

/-- The numerical Page profile holds on all thermal prefixes and terminal
padding. The last compact live window supplies the small-mass bound for the
later prefixes through monotonicity of their remaining levels. -/
theorem thermalNumericalEntropy_frozen_all_cuts {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (F : Barrier) (i : Bool)
    (hjoin : 120 < QG.Canonical.BH.extinction a F i) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ lines : Finset ModeIndex, degreeLines N ⊆ lines →
      ∃ η > (0 : ℝ), ∀ (d : Mesh) {B : ℝ}, 0 < B →
        d.list = lines → d.δ < η → |d.rate - 4 * Real.pi| < η → |d.v - 1| < η → d.θ < η →
        ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
          |t.flow 120 - z a F i 120| ≤ η → (t.rounds : ℝ) ≤ B * R ^ 2 →
          ∀ {A : Type} [Fintype A] (p : A → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
            OldColumnSpectrumBounds p (R ^ 2 * h a F i 120)
              (ε / 8 * R ^ 2) (ε / 8 * R ^ 2) →
            ∀ m ≤ t.slots * t.rounds,
              |thermalPeakNumericalEntropy t m p / R ^ 2 - curve a F i (thermalPrefixDate t m)| < ε := by
  let K := 4 * Real.pi + 1
  let v := min 1 (ε / (32 * (K + 1)))
  have hK : 0 < K := by positivity [Real.pi_pos]
  have hv : 0 < v := lt_min zero_lt_one (by positivity)
  have hv₁ : v ≤ 1 := min_le_left _ _
  have hvK : K * v ≤ ε / 32 := by
    have hv' : v ≤ ε / (32 * (K + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 32 * (K + 1) by positivity)).mp hv'
    nlinarith only [h, hv.le]
  obtain ⟨Y₀, Y, hY₀, hY₀Y, hYref, hsmall⟩ :=
    numericalPage_small_live_dates a F i hjoin hv
  have hY : 120 ≤ Y := hY₀.le.trans hY₀Y.le
  let M := z a F i 120 + 1
  let x₁ := z a F i Y / 2
  let x₀ := x₁ / 2
  let ξ := min v x₁
  have hx₁ : 0 < x₁ := half_pos (numericalPage_mass_pos a F i hYref)
  have hx₀ : 0 < x₀ := half_pos hx₁
  have hxlt : x₀ < x₁ := half_lt_self hx₁
  have hξ : 0 < ξ := lt_min hv hx₁
  have hξv : ξ ≤ v := min_le_left _ _
  have hξx : ξ ≤ x₁ := min_le_right _ _
  have hM : 1 ≤ M := le_add_of_nonneg_left (show 0 ≤ z a F i 120 from
    Real.rpow_nonneg (le_max_right _ _) _)
  obtain ⟨N₁, hN₁⟩ := thermalNumericalEntropy_frozen_page_profile a F i hY hYref (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := thermalPageFlow_frozen_profile a F i hY hYref hξ
  refine ⟨max N₁ N₂, fun lines hlines => ?_⟩
  have hsub {j : ℕ} (hj : j ≤ max N₁ N₂) : degreeLines j ⊆ lines := by
    intro u hu
    exact hlines ((mem_degreeLines _ _).mpr (((mem_degreeLines _ _).mp hu).trans hj))
  obtain ⟨η₁, hη₁, hcompact⟩ := hN₁ lines (hsub (le_max_left _ _))
  obtain ⟨η₂, hη₂, hflow⟩ := hN₂ lines (hsub (le_max_right _ _))
  let η := min η₁ (min η₂ 1)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ zero_lt_one)
  have hη₁' : η ≤ η₁ := min_le_left _ _
  have hη₂' : η ≤ η₂ := (min_le_right η₁ _).trans (min_le_left _ _)
  have hη₃ : η ≤ 1 := (min_le_right η₁ _).trans (min_le_right _ _)
  refine ⟨η, hη, fun d B hB hlist hd hr hv' hθ => ?_⟩
  have hθM : d.θ ≤ M := hθ.le.trans (hη₃.trans hM)
  have hrate := d.positive.2.2.2.2.2.1
  have hrateK : d.rate ≤ K := by
    have h := (abs_lt.mp hr).2.le.trans hη₃
    dsimp only [K]
    linarith only [h]
  let L := d.rate * M ^ 2
  let δ := min v (ε / (8 * (L + 1)))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 < δ := lt_min hv (by positivity)
  have hδv : δ ≤ v := min_le_left _ _
  have hδL : L * δ ≤ ε / 8 := by
    have hδ' : δ ≤ ε / (8 * (L + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 8 * (L + 1) by positivity)).mp hδ'
    nlinarith only [h, hδ.le]
  have hgap : Tendsto (fun R : ℝ => τ₀ d / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hcompact' := hcompact d hB hlist (hd.trans_le hη₁') (hr.trans_le hη₁')
    (hv'.trans_le hη₁') (hθ.trans_le hη₁')
  have htail := thermalNumericalEntropy_eventually_tail (F := F) hx₀ hxlt hθM hB hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcompact', htail,
    hgap.eventually (gt_mem_nhds (sub_pos.mpr hY₀Y))] with R hR hc ht hgapR
  intro s₀ t hinit hround A _ p hp hp₁ hspec m hm
  let y := thermalPrefixDate t m
  have hdate₀ : 120 ≤ y := by
    calc
      120 = thermalPrefixDate t 0 := by simp [thermalPrefixDate]
      _ ≤ y := thermalPrefixDate_monotone t hR (Nat.zero_le m)
  by_cases hmy : y ≤ Y
  · have hs : OldColumnSpectrumBounds p (R ^ 2 * h a F i 120)
        ((ε / 2) / 4 * R ^ 2) ((ε / 2) / 4 * R ^ 2) := by
      convert hspec using 2 <;> ring
    have h := hc t (hinit.trans hη₁') hround p hp hp₁ hs m ⟨hdate₀, hmy⟩
    convert h using 1
    ring
  · have hstart : massLevel d R s₀ / R ≤ M := by
      rw [← t.solution.2.1]
      have h := (abs_le.mp hinit).2.trans hη₃
      dsimp only [M]
      linarith only [h]
    have hdeter := hflow t (h a F i 120) hlist (hd.trans_le hη₂') (hr.trans_le hη₂')
      (hv'.trans_le hη₂') (hθ.trans_le hη₂') (hinit.trans hη₂')
      (by simpa only [sub_self, abs_zero] using hη₂.le)
    let k := t.slots * thermalReleasedRound d R Y
    obtain ⟨hkround, hkdate, hbefore, hdiff⟩ := thermalReleasedRound_bounds t hR
      (hdeter Y ⟨hY, le_rfl⟩).1
    change 0 ≤ Y - thermalPrefixDate t k at hbefore
    change Y - thermalPrefixDate t k < τ₀ d / R ^ 2 at hdiff
    have hY₀k : Y₀ ≤ thermalPrefixDate t k := by linarith only [hdiff, hgapR]
    have hYk : thermalPrefixDate t k ≤ Y := by linarith only [hbefore]
    have hkm : k ≤ m := by
      by_contra! hkm
      exact hmy ((thermalPrefixDate_monotone t hR hkm.le).trans hYk)
    obtain ⟨_, hmass, _, _, _⟩ := hdeter (thermalPrefixDate t k) ⟨hY₀.le.trans hY₀k, hYk⟩
    have hx : x₁ ≤ t.flow (thermalPrefixDate t k) := by
      have hz := numericalPage_mass_antitone a F i hYk
      dsimp only [x₁] at hξx ⊢
      linarith only [(abs_lt.mp hmass).1, hξx, hz]
    have hsmallFlow : t.flow (thermalPrefixDate t k) ≤ 2 * v := by
      have hz := numericalPage_mass_antitone a F i hY₀k
      linarith only [(abs_lt.mp hmass).2, hz, hsmall, hξv]
    have ht' := ht t hstart hround (Nat.mul_le_mul_left _ hkround) hkdate hx p hp hp₁ m hkm
    have hnum : thermalPeakNumericalEntropy t m p / R ^ 2 < ε := by
      have hsq : (t.flow (thermalPrefixDate t k) + δ) ^ 2 ≤ (3 * v) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (hx₁.le.trans hx) hδ.le)
          (by linarith only [hsmallFlow, hδv]) 2
      have hK₀ : 0 ≤ K := hK.le
      have hprice := mul_le_mul hrateK hsq (sq_nonneg _) hK₀
      have hprice' : K * (3 * v) ^ 2 ≤ 9 * (K * v) := by
        have h := mul_le_of_le_one_left (mul_nonneg hK₀ hv.le) hv₁
        nlinarith only [h]
      exact lt_of_le_of_lt ht'.2 (by dsimp only [L] at hδL; linarith only [hprice, hprice', hvK, hδL, hε])
    have hcanon₀ : 0 ≤ curve a F i y := le_min
      (numericalPage_h_nonneg a F i ((by norm_num : (0 : ℝ) ≤ 120).trans hdate₀))
      (by unfold capacity; positivity [Real.pi_pos])
    have hcanon : curve a F i y < ε := by
      have hz : z a F i y ≤ v := (numericalPage_mass_antitone a F i
        (hY₀Y.le.trans (le_of_not_ge hmy))).trans hsmall.le
      have hsq := pow_le_pow_left₀ (show 0 ≤ z a F i y from Real.rpow_nonneg (le_max_right _ _) _) hz 2
      have hprice := mul_le_mul (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num) :
        4 * Real.pi ≤ K) hsq (sq_nonneg _) hK.le
      have hv₂ : K * v ^ 2 ≤ K * v := by
        have h := mul_le_of_le_one_left (mul_nonneg hK.le hv.le) hv₁
        nlinarith only [h]
      exact (min_le_right _ _).trans_lt (by unfold capacity; linarith only [hprice, hv₂, hvK, hε])
    exact abs_lt.mpr ⟨by linarith only [ht'.1, hcanon], by linarith only [hnum, hcanon₀]⟩

end QG.Scalar.Records
