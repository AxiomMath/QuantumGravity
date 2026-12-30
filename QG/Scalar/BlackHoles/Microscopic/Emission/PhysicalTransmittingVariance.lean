import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance

/-! Lower variance from the literal transmitting monopole band. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalTransmittingVariance

open QG.Scalar.Evaporation
open MainMassFlight MainMassReference PhysicalScoreCovariance PhysicalThird
open AutonomousScoreLimit (Cut)
open AutonomousScoreTransport AutonomousScoreVariance
open private modeMean_pos flight_reference_mem from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
open private rowPair_abs_le from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport

variable {s : IdleLaw.Setting}

/-- Every row with strictly negative mass component and nonnegative
surprisal component detects the whole positive finite-design debit rate. -/
theorem mainCovariance_lower_of_signedRow (d : Mesh s) (F : Barrier)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {x a κ : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hlo : a ≤ d.low) (hκ : 0 ≤ κ)
    (r : Fin 2 → ℝ) (hr₀ : r 0 ≤ -κ) (hr₁ : 0 ≤ r 1) :
    κ ^ 2 * a * mainMassRate d F x ≤ covarianceForm r (mainCovariance d F x) := by
  rw [mainMassRate, mainCovariance_form]
  calc
    _ = (∑ b ∈ mainBins d, κ ^ 2 * a * mainBinRate d F b x) / length₂ s := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply Finset.sum_le_sum
      intro b hb
      let k := scaledFrequency s b.2
      let μ := modeMean d F b x
      let u := Real.log (1 + μ⁻¹)
      have hk : a ≤ k := hlo.trans ((mem_mainBins_iff d hM hL b).mp hb).2.1
      have hk₀ := ha.le.trans hk
      have hμ := modeMean_pos d F hM hL hb hx
      have hu : 0 ≤ u := Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr hμ.le))
      have hc : κ * k ≤ rowPair r (modeVector d F b x) := by
        change κ * k ≤ r 0 * -k + r 1 * u
        have hh := mul_le_mul_of_nonpos_right hr₀ (neg_nonpos.mpr hk₀)
        nlinarith only [hh, mul_nonneg hr₁ hu]
      change κ ^ 2 * a * (k * μ) ≤ μ * (1 + μ) * rowPair r (modeVector d F b x) ^ 2
      calc
        _ ≤ κ ^ 2 * k * (k * μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (sq_nonneg κ)) (by positivity)
        _ = μ * (κ * k) ^ 2 := by ring
        _ ≤ μ * rowPair r (modeVector d F b x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hκ hk₀) hc 2) hμ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hμ.le (by linarith only [hμ]))
          (sq_nonneg _)

/-- An interval of transmitting monopole bins of fixed positive width
gives a covariance floor independent of the physical mesh. -/
theorem mainCovariance_uniform_positive_of_signedRow (d : Mesh s) (F : Barrier)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) {a H w xlo xhi x κ : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hxlo : 0 < xlo) (hx : x ∈ Icc xlo xhi)
    (hlo : a ≤ d.low) (hhi : d.high ≤ H) (hwidth : w ≤ d.high - d.low)
    (hstep : 2 * (2 * Real.pi / length₂ s) ≤ w) (hκ : 0 < κ)
    (r : Fin 2 → ℝ) (hr₀ : r 0 ≤ -κ) (hr₁ : 0 ≤ r 1) :
    let p := xlo * a
    let q := xhi * H
    let c := κ ^ 2 * a * ((w / (4 * Real.pi)) *
      (a * ((16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (8 * Real.pi * q) - 1))))
    0 < c ∧ c ≤ covarianceForm r (mainCovariance d F x) := by
  obtain ⟨hpos, hlower⟩ := mainMassRate_positive_lower d F hM hL ha hw hxlo hx hlo hhi hwidth hstep
  exact ⟨mul_pos (mul_pos (sq_pos_of_pos hκ) ha) hpos,
    (mul_le_mul_of_nonneg_left hlower (mul_nonneg (sq_nonneg _) ha.le)).trans
      (mainCovariance_lower_of_signedRow d F hM hL (hxlo.trans_le hx.1) ha hlo hκ.le r hr₀ hr₁)⟩

/-- The physical backward row maintains the terminal signs over a fixed
final interval. The derivative cap governs the width of that interval. -/
theorem flight_terminal_signedRow (F : Barrier) (modes : Finset ModeIndex)
    {ρ rmax a H x K Y E margin Dcap : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hr : ρ ≤ rmax)
    (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (W : Cut F)
    (fit : FlightFit W modes ρ rmax a H x K Y E margin Dcap) {j : ℕ} (hj : j < W.steps) :
    let A := W.contactLength / W.radius ^ 2
    let r := backwardRow A W.derivative (terminalScoreRow W.mesh (W.reference W.steps 0)) W.steps (j + 1)
    let C := Real.exp (Y * Dcap) * ((4 * rmax + 1) * Dcap)
    ((W.steps - (j + 1) : ℕ) : ℝ) * A * C ≤ ρ * x →
      r 0 ≤ -(ρ * x) ∧ r 1 = 1 := by
  let A := W.contactLength / W.radius ^ 2
  let terminal := terminalScoreRow W.mesh (W.reference W.steps 0)
  let r := backwardRow A W.derivative terminal W.steps (j + 1)
  let C := Real.exp (Y * Dcap) * ((4 * rmax + 1) * Dcap)
  let n := W.steps
  let l := j + 1
  let B := 4 * rmax + 1
  have hA : 0 ≤ A := div_nonneg W.contactLength_nonneg (sq_nonneg _)
  have hB : 0 ≤ B := by unfold B; linarith only [hρ, hr]
  have hxT : W.reference W.steps 0 ∈ Icc x 2 := by
    have h := flight_reference_mem W fit W.steps le_rfl
    exact ⟨(fit.main_lower.trans (le_add_of_nonneg_right hmargin)).trans h.1, h.2⟩
  have hterm : rowNorm terminal ≤ B := by
    change |-2 * W.mesh.rate * W.reference W.steps 0| + |(1 : ℝ)| ≤ _
    rw [abs_one, show -2 * W.mesh.rate * W.reference W.steps 0 =
      -(2 * W.mesh.rate * W.reference W.steps 0) by ring, abs_neg,
      abs_of_nonneg (by
        have h := hρ.trans_le fit.rate_lower
        have h' := hx.trans_le hxT.1
        positivity)]
    have h := mul_le_mul fit.rate_upper hxT.2 (hx.le.trans hxT.1) (hρ.le.trans hr)
    unfold B
    nlinarith only [h]
  have htime : (n : ℝ) * A ≤ Y := by
    simpa only [A, n, fit.radius_eq, fit.length_eq, physicalStep] using fit.horizon
  have hcount : ((n - l : ℕ) : ℝ) * A ≤ Y :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hA).trans htime
  have hstep (k : ℕ) (hk : k < n) :
      rowNorm (pullbackRow A (W.derivative k) terminal - terminal) ≤ A * (B * Dcap) := by
    change |terminal 0 + A * rowPair terminal (W.derivative k) - terminal 0| + |terminal 1 - terminal 1| ≤ _
    rw [show terminal 0 + A * rowPair terminal (W.derivative k) - terminal 0 =
      A * rowPair terminal (W.derivative k) by ring, sub_self, abs_zero, add_zero, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left ((rowPair_abs_le terminal _
      (fit.derivative_bound k hk)).trans (mul_le_mul_of_nonneg_right hterm hDcap)) hA
  have hstab := backwardRow_error_le hA hDcap (by positivity : 0 ≤ A * (B * Dcap))
    W.derivative (fun _ => terminal) terminal (n := n) (j := l) (Nat.succ_le_of_lt hj) fit.derivative_bound hstep
  have hstab' : rowNorm (r - terminal) ≤ ((n - l : ℕ) : ℝ) * A * C := calc
    _ ≤ Real.exp (((n - l : ℕ) : ℝ) * (A * Dcap)) * (((n - l : ℕ) : ℝ) * (A * (B * Dcap))) := by
      simpa only [r, n, l, rowNorm, Pi.sub_apply, sub_self, abs_zero, add_zero, zero_add] using hstab
    _ ≤ Real.exp (Y * Dcap) * (((n - l : ℕ) : ℝ) * (A * (B * Dcap))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcount hDcap
    _ = _ := by unfold C B; ring
  change ((n - l : ℕ) : ℝ) * A * C ≤ ρ * x → r 0 ≤ -(ρ * x) ∧ r 1 = 1
  intro hsmall
  have hmass : r 0 ≤ -(ρ * x) := by
    have hdiff : |r 0 - terminal 0| ≤ ρ * x :=
      (le_add_of_nonneg_right (abs_nonneg (r 1 - terminal 1))).trans (hstab'.trans hsmall)
    have h := (abs_le.mp hdiff).2
    have hmass := mul_le_mul fit.rate_lower hxT.1 hx.le (hρ.le.trans fit.rate_lower)
    change r 0 - (-2 * W.mesh.rate * W.reference W.steps 0) ≤ ρ * x at h
    nlinarith only [hmass, h]
  have hsur {k : ℕ} (hk : k ≤ n) :
      backwardRow A W.derivative terminal n k 1 = 1 := by
    exact Nat.decreasingInduction' (n := n) (m := k)
      (P := fun i => backwardRow A W.derivative terminal n i 1 = 1)
      (fun i hi _ ih => by
        rw [backwardRow_step A W.derivative terminal hi]
        exact ih) hk (by rw [backwardRow_terminal]; rfl)
  exact ⟨hmass, hsur (Nat.succ_le_of_lt hj)⟩

/-- A sufficiently resolved terminal slice of the fitted walk contributes
a fixed positive deterministic variance. The positive band width and the
lower duration are the physical premises needed to use that slice. -/
theorem flight_varianceSum_uniform_positive (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap w T₀ : ℝ)
    (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x)
    (hmargin : 0 ≤ margin) (hDcap : 0 ≤ Dcap) (hw : 0 < w) (hT₀ : 0 < T₀) :
    ∃ T c : ℝ, 0 < T ∧ T ≤ T₀ ∧ 0 < c ∧ ∀ (W : Cut F),
      0 < length₂ W.setting → w ≤ W.mesh.high - W.mesh.low →
      2 * (2 * Real.pi / length₂ W.setting) ≤ w →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      W.covariance = mainCovariance W.mesh F →
      T ≤ (W.steps : ℝ) * physicalStep W.setting → physicalStep W.setting ≤ T / 2 →
      c ≤ ∑ j ∈ Finset.range W.steps, W.varianceStep j := by
  let κ := ρ * x
  let C := Real.exp (Y * Dcap) * ((4 * rmax + 1) * Dcap)
  let T := min T₀ (κ / (C + 1))
  let p := x * a
  let q := 2 * H
  let c₀ := κ ^ 2 * a * ((w / (4 * Real.pi)) *
    (a * ((16 * p ^ 2 / (1 + 16 * q ^ 2)) / (Real.exp (8 * Real.pi * q) - 1))))
  have hκ : 0 < κ := mul_pos hρ hx
  have hrmax := hρ.trans_le hr
  have hC : 0 ≤ C := by unfold C; positivity
  have hT : 0 < T := lt_min hT₀ (div_pos hκ (by positivity))
  have hTc : T * C ≤ κ := calc
    _ ≤ T * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hT.le
    _ ≤ κ := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  have hc₀ : 0 < c₀ := by
    have hq : 0 < q := mul_pos (by norm_num) (ha.trans_le haH)
    have hd : 0 < Real.exp (8 * Real.pi * q) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    unfold c₀ p
    positivity
  refine ⟨T, (T / 2) * c₀, hT, min_le_left _ _, by positivity, ?_⟩
  intro W hL hwidth hstep fit hcov htime hfine
  let A := physicalStep W.setting
  let n := W.steps
  let m := ⌊T / A⌋₊
  have hM : 0 < W.setting.2.1 := fit.radius_eq ▸ W.radius_pos
  have hA : 0 < A := div_pos hL (sq_pos_of_pos hM)
  have hA' : W.contactLength / W.radius ^ 2 = A := by
    rw [fit.length_eq, fit.radius_eq]
    rfl
  have hmT : (m : ℝ) * A ≤ T := (le_div_iff₀ hA).mp (Nat.floor_le (by positivity))
  have hmn : m ≤ n := by
    have h := le_of_mul_le_mul_right (hmT.trans htime) hA
    exact_mod_cast h
  have hTm : T / 2 ≤ (m : ℝ) * A := by
    have h := (div_lt_iff₀ hA).mp (Nat.lt_floor_add_one (T / A))
    change T < ((m : ℝ) + 1) * A at h
    nlinarith only [h, hfine]
  let I := Finset.Ico (n - m) n
  have hI : I ⊆ Finset.range n := fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hcount : I.card = m := by
    change (Finset.Ico (n - m) n).card = m
    rw [Nat.card_Ico]
    omega
  have hs (j : ℕ) (hj : j ∈ I) : A * c₀ ≤ W.varianceStep j := by
    have hjn := Finset.mem_range.mp (hI hj)
    have hj₀ : n - m ≤ j := (Finset.mem_Ico.mp hj).1
    have hkm : n - (j + 1) ≤ m := by omega
    have hTc' : ((n - (j + 1) : ℕ) : ℝ) * A * C ≤ κ :=
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hA.le).trans hmT) hC).trans hTc
    let r := backwardRow A W.derivative (terminalScoreRow W.mesh (W.reference n 0)) n (j + 1)
    have hsign := flight_terminal_signedRow F modes hρ hx hr hmargin hDcap W fit hjn
    rw [hA'] at hsign
    obtain ⟨hr₀, hr₁⟩ := hsign hTc'
    have href := flight_reference_mem W fit j hjn.le
    have hxj : W.reference j 0 ∈ Icc x 2 :=
      ⟨(fit.main_lower.trans (le_add_of_nonneg_right hmargin)).trans href.1, href.2⟩
    have hc := (mainCovariance_uniform_positive_of_signedRow W.mesh F hM hL ha hw hx hxj
      fit.low_lower fit.high_upper hwidth hstep hκ r hr₀ (zero_le_one.trans hr₁.ge)).2
    unfold Cut.varianceStep scoreVarianceStep
    rw [hA', hcov]
    exact mul_le_mul_of_nonneg_left hc hA.le
  have hnonneg (j : ℕ) (hj : j ∈ Finset.range n) : 0 ≤ W.varianceStep j := by
    unfold Cut.varianceStep scoreVarianceStep
    rw [hA']
    exact mul_nonneg hA.le (W.covariance_nonneg j (Finset.mem_range.mp hj) _)
  calc
    _ ≤ ((m : ℝ) * A) * c₀ := mul_le_mul_of_nonneg_right hTm hc₀.le
    _ = ∑ j ∈ I, A * c₀ := by rw [Finset.sum_const, nsmul_eq_mul, hcount, mul_assoc]
    _ ≤ ∑ j ∈ I, W.varianceStep j := Finset.sum_le_sum hs
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hI (fun j hj _ => hnonneg j hj)

/-- Vanishing variance quadrature transfers the deterministic discrete
floor to the selected continuous variance field on the same cuts. -/
theorem eventually_cutVariance_lower_of_sum {F : Barrier} {ι : Type*} {l : Filter ι}
    (W : ι → Cut F) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ i in l, c ≤ ∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j)
    (hquadrature : Tendsto (fun i =>
      |(∑ j ∈ Finset.range (W i).steps, (W i).varianceStep j) - (W i).variance|) l (𝓝 0)) :
    ∀ᶠ i in l, c / 2 ≤ (W i).variance := by
  filter_upwards [hlower, hquadrature.eventually (eventually_le_nhds (half_pos hc))] with i hi hq
  have hh := (abs_le.mp hq).2
  linarith only [hi, hh]

end QG.Scalar.Microscopic.PhysicalTransmittingVariance
