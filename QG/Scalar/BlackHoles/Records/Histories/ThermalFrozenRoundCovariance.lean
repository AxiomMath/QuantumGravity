import QG.Scalar.BlackHoles.Records.Histories.ThermalRoundCovariance

/-! Positive-mass bounds for the projected thermal covariance series. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

/-- Projected covariance at a frozen normalized mass for one angular line and
one positive frequency of the thermal mesh. -/
def thermalProjectedCovarianceModal (d : Mesh) (F : Barrier) (A B x : ℝ)
    (a : ModeIndex) (j : ℕ) : ℝ :=
  let ν := d.δ * ((j : ℝ) + 1)
  let n := nThermal d F x a j
  n * (1 + n) * (-A * ν + B * Real.log (1 + n⁻¹)) ^ 2

/-- At each fixed line and frequency, the thermal projected covariance varies
continuously in the positive normalized mass. -/
theorem thermalProjectedCovarianceModal_continuousOn (d : Mesh) (F : Barrier) (A B : ℝ)
    (a : ModeIndex) (j : ℕ) :
    ContinuousOn (fun x => thermalProjectedCovarianceModal d F A B x a j) (Ioi 0) := by
  let n (x : ℝ) := nThermal d F x a j
  have hn := nThermal_continuousOn d F a j
  have hnpos (x : ℝ) (hx : x ∈ Ioi 0) : 0 < n x := nThermal_pos d F hx a j
  have hsum : ContinuousOn (fun x => 1 + (n x)⁻¹) (Ioi 0) :=
    continuousOn_const.add (hn.inv₀ fun x hx => (hnpos x hx).ne')
  have hlog := hsum.log (fun x hx => (show 0 < 1 + (n x)⁻¹ by positivity [hnpos x hx]).ne')
  exact (hn.mul (continuousOn_const.add hn)).mul
    ((continuousOn_const.add (continuousOn_const.mul hlog)).pow 2)

private theorem exp_weighted_square_le (y : ℝ) (hy : 0 ≤ y) :
    y ^ 2 ≤ 16 * Real.exp (y / 2) := by
  have h : y ≤ 4 * Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
  calc
    _ ≤ (4 * Real.exp (y / 4)) ^ 2 := pow_le_pow_left₀ hy h 2
    _ = _ := by rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]; ring_nf

/-- At fixed mesh and above a positive mass floor, the thermal projected
covariance at each line is bounded by a geometric sequence in frequency.
The bound is independent of the barrier and of the angular line. -/
theorem thermalProjectedCovarianceModal_decay (d : Mesh) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (F : Barrier) (a : ModeIndex) (j : ℕ) {x : ℝ},
      x₀ ≤ x →
      0 ≤ thermalProjectedCovarianceModal d F A B x a j ∧
        thermalProjectedCovarianceModal d F A B x a j ≤ C * ρ ^ (j + 1) := by
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  let q := d.rate * x₀
  have hq : 0 < q := mul_pos hr hx₀
  let ρ := Real.exp (-q * d.δ)
  let Q := Real.exp (-(2 * q * d.δ))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hδ)
  have hQ : 0 < Q := Real.exp_pos _
  have hQ₁ : Q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  let C := (2 * A ^ 2 * (16 / (2 * q) ^ 2) + 2 * B ^ 2 * 16) / (1 - Q) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ρ, ⟨hρ, hρ₁⟩, ?_⟩
  intro F a j x hx
  let ν := d.δ * ((j : ℝ) + 1)
  let n := nThermal d F x a j
  let v := n / (1 + n)
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hδν : d.δ ≤ ν := by
    conv_lhs => rw [← mul_one d.δ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg j)) hδ.le
  have hxpos := hx₀.trans_le hx
  have hn : 0 < n := nThermal_pos d F hxpos a j
  have hv : 0 < v := div_pos hn (by positivity)
  have hv₁ : v < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hvEq : 1 - v = (1 + n)⁻¹ := by
    dsimp only [v]
    field_simp
    ring
  have hcoef : n * (1 + n) = v / (1 - v) ^ 2 := by
    rw [hvEq]
    dsimp only [v]
    field_simp
  have hlog : Real.log (1 + n⁻¹) = -Real.log v := by
    rw [show 1 + n⁻¹ = v⁻¹ by dsimp only [v]; field_simp [hn.ne']; ring, Real.log_inv]
  have hscale : 0 < 2 * d.rate * x * ν := by positivity
  have hΓ := QG.Scalar.Barriers.transmission_bounds F a.high (mul_pos hxpos hν)
  have hTx : n * (Real.exp (2 * d.rate * x * ν) - 1) ≤ 1 := by
    have hden : Real.exp (2 * d.rate * x * ν) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hscale)).ne'
    have hEq : n = Γ F a.type a.degree (x * ν) / (Real.exp (2 * d.rate * x * ν) - 1) := by
      simp only [n, nThermal, ν, mul_comm d.δ]
    rw [hEq, div_mul_cancel₀ _ hden]
    exact hΓ.2
  have hvBound : v ≤ Real.exp (-(2 * q * ν)) := by
    calc
      v ≤ Real.exp (-(2 * d.rate * x * ν)) := by
        rw [Real.exp_neg]
        apply (div_le_iff₀ (by positivity : 0 < 1 + n)).mpr
        apply (le_inv_mul_iff₀ (Real.exp_pos _)).mpr
        linarith only [hTx]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * d.rate)) hν.le
        apply Real.exp_le_exp.mpr
        dsimp only [q]
        linarith only [h]
  have hvQ : v ≤ Q := hvBound.trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hδν (by positivity))))
  let u := -Real.log v
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hv.le hv₁.le)
  have hex : Real.exp (-u) = v := by simp [u, Real.exp_log hv]
  have hlogbound : v * u ^ 2 ≤ 16 * Real.exp (-q * ν) := by
    calc
      _ ≤ v * (16 * Real.exp (u / 2)) := mul_le_mul_of_nonneg_left (exp_weighted_square_le u hu) hv.le
      _ = 16 * Real.exp (-u / 2) := by
        rw [← hex, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        have hE : Real.exp (-u) ≤ Real.exp (-(2 * q * ν)) := by rwa [hex]
        have h := Real.exp_le_exp.mp hE
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (by norm_num)
  have hνbound : v * ν ^ 2 ≤ (16 / (2 * q) ^ 2) * Real.exp (-q * ν) := by
    have hpol := exp_weighted_square_le (2 * q * ν) (by positivity)
    have hν₂ : ν ^ 2 ≤ (16 / (2 * q) ^ 2) * Real.exp (q * ν) := by
      have hscaled : ν ^ 2 * (2 * q) ^ 2 ≤ 16 * Real.exp (q * ν) := by
        convert hpol using 1 <;> ring
      calc
        _ ≤ 16 * Real.exp (q * ν) / (2 * q) ^ 2 := (le_div_iff₀ (by positivity)).mpr hscaled
        _ = _ := by ring
    calc
      _ ≤ Real.exp (-(2 * q * ν)) * ν ^ 2 := mul_le_mul_of_nonneg_right hvBound (sq_nonneg ν)
      _ ≤ Real.exp (-(2 * q * ν)) * ((16 / (2 * q) ^ 2) * Real.exp (q * ν)) :=
        mul_le_mul_of_nonneg_left hν₂ (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have hnum : v * (-A * ν + B * u) ^ 2 ≤
      (2 * A ^ 2 * (16 / (2 * q) ^ 2) + 2 * B ^ 2 * 16) * Real.exp (-q * ν) := by
    calc
      _ ≤ v * (2 * (-A * ν) ^ 2 + 2 * (B * u) ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (-A * ν - B * u)]) hv.le
      _ = 2 * A ^ 2 * (v * ν ^ 2) + 2 * B ^ 2 * (v * u ^ 2) := by ring
      _ ≤ 2 * A ^ 2 * ((16 / (2 * q) ^ 2) * Real.exp (-q * ν)) +
          2 * B ^ 2 * (16 * Real.exp (-q * ν)) :=
        add_le_add (mul_le_mul_of_nonneg_left hνbound (by positivity))
          (mul_le_mul_of_nonneg_left hlogbound (by positivity))
      _ = _ := by ring
  have hpow : Real.exp (-q * ν) = ρ ^ (j + 1) := by
    dsimp only [ρ, ν]
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  change 0 ≤ n * (1 + n) * (-A * ν + B * Real.log (1 + n⁻¹)) ^ 2 ∧
    n * (1 + n) * (-A * ν + B * Real.log (1 + n⁻¹)) ^ 2 ≤ _
  refine ⟨by positivity, ?_⟩
  rw [hcoef, hlog, ← hpow, div_mul_eq_mul_div]
  change v * (-A * ν + B * u) ^ 2 / (1 - v) ^ 2 ≤ _
  calc
    _ ≤ (2 * A ^ 2 * (16 / (2 * q) ^ 2) + 2 * B ^ 2 * 16) * Real.exp (-q * ν) / (1 - Q) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ (sub_nonneg.mpr hQ₁.le) (sub_le_sub_left hvQ _) _)
    _ = _ := by dsimp only [C]; ring


/-- The covariance per unit scaled time of the full positive frequency menu
with the mass held fixed, evaluated in direction (A,B). -/
def thermalProjectedCovarianceRate (d : Mesh) (F : Barrier) (A B x : ℝ) : ℝ :=
  (∑ a ∈ d.list, ∑' j : ℕ, thermalProjectedCovarianceModal d F A B x a j) / τ₀ d

/-- The original soft-frequency truncation omits a geometrically small part
of the full frozen thermal projected covariance, uniformly above the mass floor. -/
theorem thermalProjectedCovarianceRate_truncation (d : Mesh) {x₀ : ℝ} (hx₀ : 0 < x₀) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (F : Barrier) {x : ℝ}, x₀ ≤ x → ∀ J : ℕ,
      |τ₀ d * thermalProjectedCovarianceRate d F A B x -
        ∑ a ∈ d.list, ∑ j ∈ Finset.range J, thermalProjectedCovarianceModal d F A B x a j| ≤ C * ρ ^ J := by
  obtain ⟨D, hD, ρ, hρ, hbound⟩ := thermalProjectedCovarianceModal_decay d hx₀ A B
  have hg := hasSum_geometric_of_lt_one hρ.1.le hρ.2
  let C := (d.list.card : ℝ) * (D * ρ * (1 - ρ)⁻¹)
  refine ⟨C, by dsimp only [C]; positivity [hρ.1, hρ.2], ρ, hρ, ?_⟩
  intro F x hx J
  let V (a : ModeIndex) (j : ℕ) := thermalProjectedCovarianceModal d F A B x a j
  have hDom (j : ℕ) : D * ρ ^ j * ρ = D * ρ ^ (j + 1) := by rw [pow_succ, mul_assoc]
  have hsum (a : ModeIndex) : Summable (V a) :=
    ((hg.mul_left D).mul_right ρ).summable.of_nonneg_of_le
      (fun j => (hbound F a j hx).1) (fun j => (hDom j).symm ▸ (hbound F a j hx).2)
  have hModal (a : ModeIndex) :
      |(∑' j : ℕ, V a j) - ∑ j ∈ Finset.range J, V a j| ≤ (D * ρ * (1 - ρ)⁻¹) * ρ ^ J := by
    rw [← (hsum a).sum_add_tsum_nat_add J, add_sub_cancel_left]
    have hG := hg.mul_left (D * ρ ^ (J + 1))
    have htail (j : ℕ) : V a (j + J) ≤ (D * ρ ^ (J + 1)) * ρ ^ j := by
      refine (hbound F a (j + J) hx).2.trans_eq ?_
      rw [mul_assoc, ← pow_add, show j + J + 1 = J + 1 + j by omega]
    have hVtail := (summable_nat_add_iff J).mpr (hsum a)
    rw [abs_of_nonneg (tsum_nonneg fun j => (hbound F a (j + J) hx).1)]
    refine (hVtail.tsum_le_tsum htail hG.summable).trans_eq ?_
    rw [hG.tsum_eq, pow_succ]
    ring
  have hτ : τ₀ d ≠ 0 := by
    have hv := d.positive.2.2.2.2.1.1
    have hδ := d.positive.2.1
    unfold τ₀
    positivity
  rw [thermalProjectedCovarianceRate, mul_div_cancel₀ _ hτ, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hModal a)).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, C]
  ring

/-- Summing the frozen projected covariance over an actual round includes
exactly the schedule's finite angular and positive frequency menu. -/
theorem thermalRound_frozenCovariance_sum {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (r : Fin t.rounds) (A B x : ℝ) :
    (∑ i : Fin t.slots,
      thermalProjectedCovarianceModal d F A B x (t.lineAt (thermalRoundPort t r i))
        (t.freq (thermalRoundPort t r i) - 1)) =
      ∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R), thermalProjectedCovarianceModal d F A B x a j := by
  simpa only [Schedule.lineAt, Schedule.freq, thermalRoundPort_index] using
    thermalSlots_sum t (thermalProjectedCovarianceModal d F A B x)


/-- Uniform summation of the contact covariance comparison over the actual
round. Each thermal term uses its own incoming mass. The same predictable
selection is applied to the actual and thermal terms. -/
theorem thermalRound_actualParentCovariance_uniform (d : Mesh) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ (r : Fin t.rounds) (π : Path t) (live : t.Port → ℕ → Prop),
      (∀ u s, live u s → s ≠ 0 ∧ ¬ exception t u s ∧ x₀ ≤ massLevel d R s / R) →
      (∑ i : Fin t.slots,
        let u := thermalRoundPort t r i
        let s := prior t π u.val
        if live u s then |contactProjectedVariance t A B u s -
          thermalProjectedCovarianceModal d F A B (massLevel d R s / R) (t.lineAt u)
            (t.freq u - 1)| else 0) ≤ ε := by
  have hδ := d.positive.2.1
  have hrate := d.positive.2.2.2.2.2.1
  let q := d.rate * x₀
  have hq : 0 < q := mul_pos hrate hx₀
  obtain ⟨D, hD, hDpoint⟩ := contactProjectedVariance_decay_uniform d hq A B
  obtain ⟨T, hT, σ, hσ, hTpoint⟩ := thermalProjectedCovarianceModal_decay d hx₀ A B
  let ρ := Real.exp (-(q / 2) * d.δ)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hq)) hδ)
  let ω := max ρ σ
  have hω : 0 < ω := hρ.trans_le (le_max_left _ _)
  have hω₁ : ω < 1 := max_lt hρ₁ hσ.2
  let β := Real.sqrt ω
  have hβ : 0 < β := Real.sqrt_pos.2 hω
  have hβ₁ : β < 1 := by simpa only [β, Real.sqrt_one] using Real.sqrt_lt_sqrt hω.le hω₁
  have hβsq : β ^ 2 = ω := Real.sq_sqrt hω.le
  let K := (d.list.card : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let C := D + T
  have hC : 0 ≤ C := add_nonneg hD hT
  let P (J : ℕ) := (K * (C * β * (1 - β)⁻¹)) * β ^ J
  have ht : Tendsto P atTop (𝓝 0) := by
    simpa only [P, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ₁).const_mul (K * (C * β * (1 - β)⁻¹))
  obtain ⟨J, hJall⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  have hJ : P J < ε / 2 := hJall J le_rfl
  let η := (ε / 2) / (1 + K * J)
  have hden : 0 < 1 + K * (J : ℝ) := by positivity
  have hη : 0 < η := div_pos (half_pos hε) hden
  obtain ⟨R₀, hR₀, hUni⟩ :=
    contactProjectedVariance_thermal_uniform (δ := d.δ) (rMin := d.rate) (rMax := d.rate)
      (k₀ := d.δ) (k₁ := d.δ * ((J : ℝ) + 1)) hδ hrate le_rfl hx₀ hδ A B hη
  refine ⟨R₀, hR₀, ?_⟩
  intro F R s₀ t hR r π live hLive
  have hRpos := hR₀.trans_le hR
  let H (j : ℕ) := if j < J then η else 0
  let G (j : ℕ) := (C * β ^ J * β) * β ^ j
  have hH₀ (j : ℕ) : 0 ≤ H j := by dsimp only [H]; split_ifs <;> positivity
  have hG₀ (j : ℕ) : 0 ≤ G j := by dsimp only [G]; positivity
  have hHsupp (j : ℕ) (hj : j ∉ Finset.range J) : H j = 0 := by
    simp only [H, ite_eq_right (fun h => hj (Finset.mem_range.mpr h))]
  have hHs : Summable H := summable_of_ne_finset_zero hHsupp
  have hHsum : ∑' j, H j = (J : ℝ) * η := by
    rw [tsum_eq_sum hHsupp]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hG := (hasSum_geometric_of_lt_one hβ.le hβ₁).mul_left (C * β ^ J * β)
  have hHbudget : K * ((J : ℝ) * η) ≤ ε / 2 := by
    rw [← mul_assoc]
    calc
      _ ≤ (1 + K * J) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη.le
      _ = _ := mul_div_cancel₀ _ hden.ne'
  have hGbudget : K * (∑' j, G j) < ε / 2 := by
    rw [hG.tsum_eq]
    convert hJ using 1
    dsimp only [P]
    ring
  have hloc (i : Fin t.slots) :
      let u := thermalRoundPort t r i
      let s := prior t π u.val
      (if live u s then |contactProjectedVariance t A B u s -
          thermalProjectedCovarianceModal d F A B (massLevel d R s / R) (t.lineAt u)
            (t.freq u - 1)| else 0) ≤ H (t.j i - 1) + G (t.j i - 1) := by
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    let j := t.j i - 1
    have hFreq : t.freq u = t.j i := by simp only [u, Schedule.freq, thermalRoundPort_index]
    have hf₀ : 1 ≤ t.j i := (t.whole.mapsTo (Set.mem_univ i)).2.1
    have hj₁ : j + 1 = t.j i := Nat.sub_add_cancel hf₀
    have hν : d.δ * ((j : ℝ) + 1) = d.δ * (t.freq u : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, hj₁, hFreq]
    let x := massLevel d R s / R
    let V := thermalProjectedCovarianceModal d F A B x (t.lineAt u) j
    change (if live u s then |contactProjectedVariance t A B u s -
      thermalProjectedCovarianceModal d F A B x (t.lineAt u) (t.freq u - 1)| else 0) ≤ H j + G j
    rw [hFreq]
    change (if live u s then |contactProjectedVariance t A B u s - V| else 0) ≤ _
    by_cases hl : live u s
    · obtain ⟨hspos, he, hx⟩ := hLive u s hl
      rw [ite_eq_left hl]
      by_cases hj : j < J
      · have hνlow : d.δ ≤ d.δ * (t.freq u : ℝ) := by
          conv_lhs => rw [← mul_one d.δ]
          exact mul_le_mul_of_nonneg_left (by rw [hFreq]; exact_mod_cast hf₀) hδ.le
        have hνhigh : d.δ * (t.freq u : ℝ) ≤ d.δ * ((J : ℝ) + 1) := by
          rw [← hν]
          exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj.le) le_rfl) hδ.le
        have hf := hUni t hR rfl le_rfl le_rfl u s (Nat.sub_le _ _) hspos he hx hνlow hνhigh
        have hcontact : |contactProjectedVariance t A B u s - V| < η := by
          dsimp only [V, thermalProjectedCovarianceModal]
          rw [hν, show j = t.freq u - 1 by rw [hFreq]]
          exact hf
        rw [show H j = η from ite_eq_left hj]
        exact hcontact.le.trans (le_add_of_nonneg_right (hG₀ j))
      · have hqlevel : q ≤ d.rate * massLevel d R s / R := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hx hrate.le
        have hD' := hDpoint t hRpos u s (Nat.sub_le _ _) hspos he hqlevel
        have hT' := hTpoint F (t.lineAt u) j hx
        have hV₀ : 0 ≤ V := hT'.1
        have hActual₀ : 0 ≤ contactProjectedVariance t A B u s :=
          Finset.sum_nonneg fun k _ => mul_nonneg (contactLaw_nonneg t hRpos u s k.val) (sq_nonneg _)
        have hExp : Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) = ρ ^ (j + 1) := by
          dsimp only [ρ]
          rw [← Real.exp_nat_mul, hj₁, hFreq]
          congr 1
          ring
        have hpow : β ^ (j + 1) ≤ β ^ J :=
          pow_le_pow_of_le_one hβ.le hβ₁.le ((Nat.le_of_not_gt hj).trans (Nat.le_succ _))
        calc
          _ ≤ contactProjectedVariance t A B u s + V := by
            simpa only [abs_of_nonneg hActual₀, abs_of_nonneg hV₀] using abs_sub (contactProjectedVariance t A B u s) V
          _ ≤ D * ρ ^ (j + 1) + T * σ ^ (j + 1) := by
            rw [hExp] at hD'
            exact add_le_add hD' hT'.2
          _ ≤ D * ω ^ (j + 1) + T * ω ^ (j + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hρ.le (le_max_left _ _) _) hD)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.1.le (le_max_right _ _) _) hT)
          _ = C * ω ^ (j + 1) := by dsimp only [C]; ring
          _ = C * (β ^ (j + 1) * β ^ (j + 1)) := by
            rw [← hβsq, ← pow_mul, mul_comm 2 (j + 1), pow_mul, pow_two]
          _ ≤ C * (β ^ J * β ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hC
          _ = G j := by dsimp only [G]; rw [pow_succ']; ring
          _ ≤ _ := le_add_of_nonneg_left (hH₀ j)
    · simpa only [ite_eq_right hl] using add_nonneg (hH₀ j) (hG₀ j)
  refine (Finset.sum_le_sum fun i _ => hloc i).trans ?_
  rw [Finset.sum_add_distrib]
  have hHS := thermalSlots_sum_le t H hHs hH₀
  have hGS := thermalSlots_sum_le t G hG.summable hG₀
  rw [hHsum] at hHS
  exact (add_le_add hHS hGS).trans (by linarith only [hHbudget, hGbudget])


/-- The conditional covariance of one actual round's projected martingale
sum agrees, uniformly in radius, with the sum of the thermal covariances
evaluated at the successive incoming masses. -/
theorem thermalRoundCenteredProjection_thermal_uniform (d : Mesh) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ (r : Fin t.rounds) (live : t.Port → ℕ → Prop),
      (∀ u s, live u s → s ≠ 0 ∧ ¬ exception t u s ∧ x₀ ≤ massLevel d R s / R) →
      ∀ (w : Path t → ℝ), (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      |(∑ π : Path t, probability t π * (w π *
          thermalRoundCenteredProjection t A B live r Finset.univ π ^ 2)) -
        (∑ π : Path t, probability t π * (w π *
          ∑ i : Fin t.slots,
            let u := thermalRoundPort t r i
            let s := prior t π u.val
            if live u s then thermalProjectedCovarianceModal d F A B (massLevel d R s / R) (t.lineAt u)
              (t.freq u - 1) else 0))| ≤ ε * ∑ π : Path t, probability t π * w π := by
  obtain ⟨R₀, hR₀, hbound⟩ := thermalRound_actualParentCovariance_uniform d hx₀ A B hε
  refine ⟨R₀, hR₀, ?_⟩
  intro F R s₀ t hR r live hLive w hw₀ hw
  have hRpos := hR₀.trans_le hR
  let X (π : Path t) (i : Fin t.slots) :=
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    if live u s then contactProjectedVariance t A B u s else 0
  let Y (π : Path t) (i : Fin t.slots) :=
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    if live u s then thermalProjectedCovarianceModal d F A B (massLevel d R s / R) (t.lineAt u)
      (t.freq u - 1) else 0
  have hlocal (π : Path t) : (∑ i : Fin t.slots, |X π i - Y π i|) ≤ ε := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hbound t hR r π live hLive)
    dsimp only [X, Y]
    split_ifs <;> simp only [sub_self, abs_zero, le_rfl]
  rw [thermalRoundCenteredProjection_weighted_secondMoment t hRpos A B live r Finset.univ w hw]
  change |(∑ i : Fin t.slots, ∑ π : Path t, probability t π * (w π * X π i)) -
    (∑ π : Path t, probability t π * (w π * ∑ i : Fin t.slots, Y π i))| ≤ _
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_mul, abs_of_nonneg (path_probability_nonneg t hRpos π), abs_of_nonneg (hw₀ π)]
  have h := (Finset.abs_sum_le_sum_abs (fun i : Fin t.slots => X π i - Y π i) Finset.univ).trans (hlocal π)
  calc
    _ ≤ probability t π * (w π * ε) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (hw₀ π)) (path_probability_nonneg t hRpos π)
    _ = _ := by ring

end QG.Scalar.Records
