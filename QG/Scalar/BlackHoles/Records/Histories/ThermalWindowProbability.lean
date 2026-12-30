import QG.Scalar.BlackHoles.Records.Histories.FiniteEntropyRate
import QG.Scalar.BlackHoles.Records.Histories.ThermalWindowTests

/-! Simultaneous numerical and Born windows on the actual thermal schedule. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder Matrix MatrixOrder Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

/-- At a fixed mesh, both errors entering the retained-window test have
uniform Gaussian tails. The entropy radius includes the actual logarithmic
finite contact defect and the Lipschitz price of the mass displacement. -/
theorem thermalRetainedHistory_mass_uniform {F : Barrier} {d : Mesh}
    {x₀ x₁ M B : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ ε W K L Q C ηmax : ℝ, 0 ≤ ε ∧ 0 ≤ W ∧ 0 < K ∧ 0 ≤ L ∧ 0 ≤ Q ∧ 0 ≤ C ∧ 0 < ηmax ∧
      ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
          x₁ ≤ t.flow (thermalPrefixDate t m) → ∀ {η : ℝ}, 0 ≤ η → η ≤ ηmax →
          let floor := thermalMassFloor d x₀ R
          let N := B * R ^ 2
          let radius := (η * N + ε) * Real.exp W
          let width := η * N + (C * (1 + Real.log R) + Q + L * radius)
          let tail := (m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K))))
          pathEventWeight t (thermalHistoryMassBad t m floor radius) ≤ tail ∧
            ∀ (τ : Path t) (z : Draw t) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ),
              let S := thermalRetainedHistoryPaths t m floor τ radius
                (thermalEntropyReference t m - width) (thermalEntropyReference t m + width)
              1 - 2 * tail ≤ (∑ π ∈ S, pathLaw t π m) ∧
                1 - 2 * tail - matrixHistoryDiscrepancy t z ρ m floor ≤
                  ∑ π ∈ S, matrixHistoryMass t z π m ρ := by
  obtain ⟨ε, W, K₁, η₁, hε, hW, hK₁, hη₁, hmass⟩ :=
    thermalMassWindow_allPrefixes_uniform (F := F) (d := d) hx₀ hx₁ hM hB
  obtain ⟨L, Q, hL, hQ, hpredictable⟩ :=
    thermalPredictable_compare_uniform (F := F) (d := d) hx₀ hM hB.le
  obtain ⟨C, hC, hfinite⟩ := contactMeanPrefix_thermal_entropy_eventually_log (F := F) (d := d)
    hx₀ (d.positive.2.2.2.1.1.le.trans hM) hB.le
  let q := d.rate * x₀
  have hq : 0 < q := mul_pos d.positive.2.2.2.2.2.1 hx₀
  obtain ⟨K₂, hK₂, hsurprisal⟩ := pathLaw_surprisal_gaussian_uniform (d := d) hq
    (show 0 ≤ (1 / 4 : ℝ) by norm_num) le_rfl
  let K := max K₁ K₂
  let ηmax := min η₁ (2 * K₂ * (1 / 4))
  refine ⟨ε, W, K, L, Q, C, ηmax, hε, hW, hK₁.trans_le (le_max_left _ _), hL, hQ, hC,
    lt_min hη₁ (by positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmass, hpredictable, hfinite, thermalMassFloor_dimension d hx₀]
    with R hR hmass hpredictable hfinite hdim
  intro s₀ t hstart hround m hm hdate hxend η hη hηmax
  let floor := thermalMassFloor d x₀ R
  let N := B * R ^ 2
  let radius := (η * N + ε) * Real.exp W
  let tail := (m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K))))
  have htail {K' : ℝ} (hK' : 0 < K') (hle : K' ≤ K) :
      (m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K')))) ≤ tail := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      (by positivity)
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hxFloor := (thermalMassFloor_bounds d hx₀.le hR).1
  have hqFloor : q ≤ d.rate * massLevel d R floor / R := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hxFloor d.positive.2.2.2.2.2.1.le
  have hmass' : pathEventWeight t (thermalHistoryMassBad t m floor radius) ≤ tail :=
    (hmass t hstart hround hm hdate hxend hη (hηmax.trans (min_le_left _ _))).trans
      (htail hK₁ (le_max_left _ _))
  have hs : pathEventWeight t (thermalHistorySurprisalBad t m floor (η * N)) ≤ tail :=
    (hsurprisal t hR hm hdim.1 hqFloor hround hη (hηmax.trans (min_le_right _ _))).trans
      (htail hK₂ (le_max_right _ _))
  refine ⟨hmass', fun τ z ρ => ?_⟩
  have hmean (π : Path t) (_ : probability t π ≠ 0)
      (hquiet : ¬ thermalHistoryMassBad t m floor radius π) :
      |contactMeanPrefix t (contactSurprisalIncrement t) π m - thermalEntropyReference t m| ≤
        C * (1 + Real.log R) + Q + L * radius := by
    apply hpredictable t hstart hround hm hdate π hquiet
    apply hfinite t hstart hround floor π m hdim.1 hxFloor
    intro u hu
    exact le_of_not_gt fun h => hquiet ⟨⟨u.val, Nat.lt_succ_of_le hu.le⟩, Or.inl h⟩
  simpa only [← two_mul] using thermalRetainedHistoryPaths_mass_ge t hR hm τ z ρ hmass' hs hmean

/-- A common draw compares the full classical and Born laws at every prefix
up to an eligible horizon, for any finite list of mixed input densities. -/
theorem thermalMixedHistory_allPrefixes_uniform {F : Barrier} {d : Mesh}
    {x₀ x₁ M B : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁) (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ K ηmax : ℝ, 0 < K ∧ 0 < ηmax ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {n : ℕ}, n ≤ t.slots * t.rounds →
        thermalPrefixDate t n ≤ t.endDate → x₁ ≤ t.flow (thermalPrefixDate t n) →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ ηmax →
        ∀ {I : Type} [Fintype I] (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ),
          (∀ i, (ρ i).PosSemidef) → (∀ i, (ρ i).trace = 1) → ∀ {a : ℝ}, 0 < a →
          let floor := thermalMassFloor d x₀ R
          1 - (Fintype.card I : ℝ) * (n+1) * ((n : ℝ) ^ 2 *
            (2 * (s₀+1) / (D d R floor : ℝ)) / a ^ 2) ≤
            probabilityOf (fun z : Draw t => ∀ i m, m ≤ n →
              matrixHistoryDiscrepancy t z (ρ i) m 0 ≤
                2 * a + 2 * ((m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * (B * R ^ 2) / (4 * K)))))) := by
  obtain ⟨_, _, K, ηmax, _, _, hK, hηmax, hmass⟩ :=
    thermalMassWindow_allPrefixes_uniform (F := F) (d := d) hx₀ hx₁ hM hB
  refine ⟨K, ηmax, hK, hηmax, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmass] with R hR hmass
  intro s₀ t hstart hround n hn hdate hxend η hη hηmax I _ ρ hρ htrace a ha
  apply matrixHistoryDiscrepancy_full_simultaneous t hR ρ hρ htrace hn _ ha
  intro m hm
  have hmdate := (thermalPrefixDate_monotone t hR hm).trans hdate
  have hflow := scheduleFlow_antitoneOn t (thermalPrefixDate_mem t hR hm hdate)
    (thermalPrefixDate_mem t hR le_rfl hdate) (thermalPrefixDate_monotone t hR hm)
  have hbad := hmass t hstart hround (hm.trans hn) hmdate (hxend.trans hflow) hη hηmax
  refine (pathEventWeight_mono t hR ?_).trans hbad
  exact fun π _ h => ⟨⟨m, Nat.lt_succ_self m⟩, Or.inl h⟩

end QG.Scalar.Records
