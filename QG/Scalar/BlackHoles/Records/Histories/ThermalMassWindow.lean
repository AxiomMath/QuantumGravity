import QG.Scalar.BlackHoles.Records.Histories.ThermalTracking
import QG.Scalar.BlackHoles.Records.Histories.TerminalMassWindow

/-! Positive thermal floors and the actual classical mass window. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

/-- The least integer level whose fraction reaches the chosen floor. -/
def thermalMassFloor (d : Mesh) (x R : ℝ) : ℕ := ⌈x * R ^ 2 / d.δ⌉₊

theorem thermalMassFloor_bounds (d : Mesh) {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    x ≤ massLevel d R (thermalMassFloor d x R) / R ∧
    d.δ * (thermalMassFloor d x R : ℝ) ≤ x * R ^ 2 + d.δ := by
  have hδ := d.positive.2.1
  let s := thermalMassFloor d x R
  have hlo : x * R ^ 2 / d.δ ≤ (s : ℝ) := Nat.le_ceil _
  have hhi : (s : ℝ) < x * R ^ 2 / d.δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hδ.le)
  refine ⟨?_, ?_⟩
  · have he : massLevel d R s / R = (s : ℝ) * d.δ / R ^ 2 := by
      unfold massLevel gap
      field_simp [hR.ne']
    rw [he]
    exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr ((div_le_iff₀ hδ).mp hlo)
  · have h := mul_le_mul_of_nonneg_right hhi.le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
    simpa only [mul_comm d.δ] using h

theorem thermalMassFloor_dimension (d : Mesh) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ R : ℝ in atTop, 1 < D d R (thermalMassFloor d x R) ∧
      Real.exp (d.rate * x ^ 2 * R ^ 2) / 2 ≤ (D d R (thermalMassFloor d x R) : ℝ) := by
  have hr := d.positive.2.2.2.2.2.1
  have hlim : Tendsto (fun R : ℝ => Real.exp (d.rate * x ^ 2 * R ^ 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_const_mul_pow_atTop (by decide) (by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (eventually_ge_atTop (4 : ℝ))]
    with R hR hbig
  let s := thermalMassFloor d x R
  let E := massLevel d R s
  have hE : x * R ≤ E :=
    (le_div_iff₀ hR).mp (thermalMassFloor_bounds d hx.le hR).1
  have hbound : Real.exp (d.rate * x ^ 2 * R ^ 2) ≤ Real.exp (d.rate * E ^ 2) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = d.rate * (x * R) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE 2) hr.le
  have hfloor := Nat.lt_floor_add_one (Real.exp (d.rate * E ^ 2))
  change Real.exp (d.rate * E ^ 2) < (D d R s : ℝ) + 1 at hfloor
  have hd : (1 : ℝ) < D d R s := by linarith
  exact ⟨by exact_mod_cast hd, by linarith⟩

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

/-- The actual thermal mass reference is bounded above by its initial
fraction and below by its later value at every earlier prefix. -/
theorem thermalPrefixReference_ge (t : Schedule F d R s₀) (hR : 0 < R)
    {m j : ℕ} (hj : j ≤ m) (hdate : thermalPrefixDate t m ≤ t.endDate)
    {x : ℝ} (hx : x ≤ t.flow (thermalPrefixDate t m)) :
    x * R ^ 2 ≤ thermalPrefixReference t j := by
  have hd := thermalPrefixDate_monotone t hR hj
  have hflow := scheduleFlow_antitoneOn t (thermalPrefixDate_mem t hR hj hdate)
    (thermalPrefixDate_mem t hR le_rfl hdate) hd
  simpa only [thermalPrefixReference, mul_comm] using mul_le_mul_of_nonneg_right
    (hx.trans hflow) (sq_nonneg R)

/-- A single exponential tail bounds departure from the actual mass window
and passage below the specified floor. One may choose a floor just below
the terminal thermal fraction, so its dimension is usable in the early
variance test. The fluctuation parameter can depend on `R`. -/
theorem thermalMassWindow_allPrefixes_uniform
    {x₀ x₁ M B : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ < x₁)
    (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ ε W K ηmax : ℝ, 0 ≤ ε ∧ 0 ≤ W ∧ 0 < K ∧ 0 < ηmax ∧
      ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ {m : ℕ}, m ≤ t.slots * t.rounds → thermalPrefixDate t m ≤ t.endDate →
          x₁ ≤ t.flow (thermalPrefixDate t m) → ∀ {η : ℝ}, 0 ≤ η → η ≤ ηmax →
          pathEventWeight t (fun π => ∃ j : Fin (m + 1),
            prior t π j.val < thermalMassFloor d x₀ R ∨
            (η * (B * R ^ 2) + ε) * Real.exp W <
              |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val|) ≤
            (m + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * (B * R ^ 2) / (4 * K)))) := by
  have hθ := d.positive.2.2.2.1.1
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  let x := min x₀ d.θ
  have hx : 0 < x := lt_min hx₀ hθ
  obtain ⟨A, hA, ε, W, hε, hW, htracking⟩ := thermalContactTracking_uniform
    (d := d) (F := F) hx (min_le_right _ _) hM hB.le
  let q := d.rate * x₀
  have hq : 0 < q := mul_pos hr hx₀
  obtain ⟨K, hK, hgauss⟩ := stoppedContactLevel_max_le_gaussian_uniform
    (d := d) hq (show 0 ≤ q / 4 by positivity) le_rfl
  let Δ := (x₁ - x₀) / 2
  have hΔ : 0 < Δ := half_pos (sub_pos.mpr hx₁)
  let ηmax := min (2 * K * (q / 4)) (Δ / (B * Real.exp W))
  have hηmax : 0 < ηmax := lt_min (by positivity) (by positivity)
  have hscale : ∀ᶠ R : ℝ in atTop, d.δ + ε * Real.exp W ≤ Δ * R ^ 2 :=
    (tendsto_const_mul_pow_atTop (by decide) hΔ).eventually (eventually_ge_atTop _)
  refine ⟨ε, W, K, ηmax, hε, hW, hK, hηmax, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), htracking, hscale, thermalMassFloor_dimension d hx₀]
    with R hR htrack hscale hd s₀ t hstart hround m hm hdate hxEnd η hη hηcap
  let floor := thermalMassFloor d x₀ R
  let L := thermalContactLipschitzWeight t A
  have hf := thermalMassFloor_bounds d hx₀.le hR
  have hqfloor : q ≤ d.rate * massLevel d R floor / R := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hf.1 hr.le
  have hlocal (j : ℕ) (hj : j ≤ m) :=
    htrack t hstart hround (hj.trans hm) ((thermalPrefixDate_monotone t hR hj).trans hdate)
  have hcompare : terminalPrefixDriftComparison t floor m (thermalPrefixReference t) L ε := by
    intro π j hj _ hstay
    exact (hlocal j hj).2 floor π hd.1 ((min_le_left _ _).trans hf.1) hstay
  have hηsmall : η * (B * R ^ 2) * Real.exp W ≤ Δ * R ^ 2 := by
    have h := (le_div_iff₀ (show 0 < B * Real.exp W by positivity)).mp
      (hηcap.trans (min_le_right _ _))
    calc
      _ = (η * (B * Real.exp W)) * R ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg R)
  have hmult (j : ℕ) (hj : j ≤ m) :
      (η * (B * R ^ 2) + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤
        (η * (B * R ^ 2) + ε) * Real.exp W :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hlocal j hj).1) (by positivity)
  have hmargin (j : ℕ) (hj : j ≤ m) :
      d.δ * (floor : ℝ) + (η * (B * R ^ 2) + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤
        thermalPrefixReference t j := by
    calc
      _ ≤ x₀ * R ^ 2 + d.δ + (η * (B * R ^ 2) + ε) * Real.exp W :=
        add_le_add hf.2 (hmult j hj)
      _ ≤ x₁ * R ^ 2 := by dsimp only [Δ] at hηsmall hscale; linarith only [hηsmall, hscale]
      _ ≤ _ := thermalPrefixReference_ge t hR hj hdate hxEnd
  refine (pathEventWeight_mono t hR ?_).trans
    (hgauss t hR hm hd.1 hqfloor hround hη (hηcap.trans (min_le_left _ _)))
  intro π hπ hbad
  by_contra hquiet
  obtain ⟨j, hj⟩ := hbad
  have hjm : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  have habs (i : ℕ) (hi : i ≤ m) :
      |stoppedContactSum t (contactLevelIncrement t d.δ) floor π i| ≤ η * (B * R ^ 2) :=
    (lt_of_not_ge fun h => hquiet ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩).le
  have ha : 0 ≤ η * (B * R ^ 2) := by positivity
  obtain ⟨hfloor, herror⟩ := terminalLevel_window_of_quiet t (hjm.trans hm) ha hε
    (thermalPrefixReference t) L (thermalContactLipschitzWeight_nonneg t hA)
    (fun π i hi => hcompare π i (hi.trans hjm)) (fun i hi => hmargin i (hi.trans hjm))
    π hπ (fun i hi => habs i (hi.trans hjm))
  exact hj.elim (not_lt_of_ge hfloor) (not_lt_of_ge (herror.trans (hmult _ hjm)))

end QG.Scalar.Records
