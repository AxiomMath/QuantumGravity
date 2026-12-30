import QG.Scalar.BlackHoles.Records.Histories.ThermalTieWindow
import QG.Scalar.BlackHoles.Records.Histories.ThermalMassWindow
import QG.Scalar.BlackHoles.Records.Memory.PeakSlope
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The numerical prefix tie event and its incoming mass guard. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Filter

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The old shift plus the actual prefix surprisal minus the actual log dimension. -/
def thermalPeakScore (m : ℕ) (v : ℝ) (path : Path t) : ℝ :=
  v - Real.log (pathLaw t path m) - Real.log (D d R (prior t path m) : ℝ)

/-- Probability of failure of the incoming mass guard at its actual cut. -/
def thermalPeakGuardFailure (m : ℕ) (lo hi : ℝ) : ℝ :=
  pathEventWeight t (fun path => massLevel d R (prior t path m) / R ∉ Set.Icc lo hi)

private theorem pathLaw_pos_of_probability_ne_zero (hR : 0 < R) (path : Path t)
    (hp : probability t path ≠ 0) (m : ℕ) : 0 < pathLaw t path m := by
  unfold pathLaw
  apply Finset.prod_pos
  intro u _
  by_cases hu : u.val < m
  · rw [ite_eq_left hu]
    refine lt_of_le_of_ne (contactLaw_nonneg t hR u _ _) (Ne.symm ?_)
    intro hz
    exact hp (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  · rw [ite_eq_right hu]
    exact zero_lt_one

private theorem peakEvent_partition {I : Type*} [Fintype I] [DecidableEq I]
    (f : Path t → I) (E : Path t → Prop) :
    pathEventWeight t E = ∑ i, pathEventWeight t (fun π => f π = i ∧ E π) := by
  simp only [pathEventWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : E π
  · simp only [h, and_true, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  · simp [h]

private theorem peakEvent_disjoint_guard (hR : 0 < R) (E G : Path t → Prop) :
    pathEventWeight t E ≤ pathEventWeight t (fun π => E π ∧ G π) +
      pathEventWeight t (fun π => ¬ G π) := by
  simp only [pathEventWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hg : G π
  · simp [hg]
  · simp only [hg, and_false, ite_false, not_false_eq_true, ite_true, zero_add]
    split_ifs
    · rfl
    · exact path_probability_nonneg t hR _

private def peakEarlierWord {m : ℕ} (hm : m ≤ t.slots * t.rounds) (path : Path t) :
    Fin m → Fin (s₀ + 1) := fun i => path ⟨i.val, i.isLt.trans_le hm⟩

private def peakEarlierRepresentative {m : ℕ} (a : Fin m → Fin (s₀ + 1)) : Path t :=
  fun u => if h : u.val < m then a ⟨u.val, h⟩ else 0

private theorem peakEarlier_agrees {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (a : Fin m → Fin (s₀ + 1)) (path : Path t) :
    peakEarlierWord t hm path = a ↔
      ∀ u : t.Port, u.val < m → path u = peakEarlierRepresentative t a u := by
  constructor
  · intro h u hu
    have he := congrFun h (⟨u.val, hu⟩ : Fin m)
    simpa only [peakEarlierWord, peakEarlierRepresentative, dite_eq_left hu] using he
  · intro h
    funext i
    exact (h ⟨i.val, i.isLt.trans_le hm⟩ i.isLt).trans (dite_eq_left i.isLt)

private theorem peak_prefix_slice_transfer (hR : 0 < R) {m n : ℕ}
    (h : m + n ≤ t.slots * t.rounds) (v r E : ℝ) (hE : 0 ≤ E) (lo hi : ℝ)
    (hlocal : ∀ s ≤ s₀, massLevel d R s / R ∈ Set.Icc lo hi → ∀ w : ℝ,
      (∑ y, if |actualTieCapacity t (suffixPort t h) s w y -
          Real.log (suffixOccupationLaw t (suffixPort t h) s y)| ≤ r
        then suffixOccupationLaw t (suffixPort t h) s y else 0) ≤ E) :
    pathEventWeight t (fun π => |thermalPeakScore t (m + n) v π| ≤ r) ≤
      E + thermalPeakGuardFailure t m lo hi := by
  let G (π : Path t) := massLevel d R (prior t π m) / R ∈ Set.Icc lo hi
  let tie (π : Path t) := |thermalPeakScore t (m + n) v π| ≤ r
  let hm : m ≤ t.slots * t.rounds := (Nat.le_add_right _ _).trans h
  let pre := peakEarlierWord t hm
  let suf (π : Path t) (i : Fin n) := π (suffixPort t h i)
  have hsum : (∑ a, pathEventWeight t (fun π => pre π = a)) = 1 := by
    rw [← show pathEventWeight t (fun _ => True) = 1 from by
      simpa only [pathEventWeight, ite_true] using path_probability_sum t hR]
    simpa only [and_true] using (peakEvent_partition t pre (fun _ => True)).symm
  refine (peakEvent_disjoint_guard t hR tie G).trans (add_le_add_left ?_ _)
  rw [peakEvent_partition t pre]
  calc
    _ ≤ ∑ a, E * pathEventWeight t (fun π => pre π = a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      let ρ := peakEarlierRepresentative t a
      let s := prior t ρ m
      let w := v - Real.log (pathLaw t ρ m) - Real.log (D d R s : ℝ)
      let p := suffixOccupationLaw t (suffixPort t h) s
      let hit y := |actualTieCapacity t (suffixPort t h) s w y - Real.log (p y)| ≤ r
      have hpref : pathEventWeight t (fun π => pre π = a) = pathLaw t ρ m := by
        change pathEventWeight t (fun π => peakEarlierWord t hm π = a) = _
        simp_rw [peakEarlier_agrees t hm]
        exact suffix_prefix_event_eq_pathLaw t hR ρ hm
      have hnp (π : Path t) (ha : pre π = a) :
          pathLaw t π m = pathLaw t ρ m ∧ prior t π m = s := by
        have hag := (peakEarlier_agrees t hm a π).mp ha
        exact ⟨pathLaw_prefix_congr t hag, prior_eq_of_prefix_agrees t hag⟩
      by_cases hg : G ρ
      · by_cases hp : 0 < pathLaw t ρ m
        · calc
            _ ≤ pathEventWeight t (fun π => pre π = a ∧ hit (suf π)) := by
              refine pathEventWeight_mono t hR fun π hπ ⟨ha, ht, _⟩ => ⟨ha, ?_⟩
              have hpre := pathLaw_pos_of_probability_ne_zero t hR π hπ m
              have hcut := pathLaw_pos_of_probability_ne_zero t hR π hπ (m + n)
              rw [pathLaw_eq_prefix_mul_suffix t π h] at hcut
              have hp' := (mul_pos_iff.mp hcut).resolve_right (fun hn => hpre.not_gt hn.1)
              have he := actualTieCapacity_sub_log_eq_prefix t π h v hpre hp'.2
              rw [(hnp π ha).1, (hnp π ha).2] at he
              change |actualTieCapacity t (suffixPort t h) s w (suf π) - Real.log (p (suf π))| ≤ r
              rw [he]
              exact ht
            _ = ∑ y, if hit y then pathEventWeight t (fun π => pre π = a ∧ suf π = y) else 0 := by
              rw [peakEvent_partition t suf]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : hit y
              · rw [ite_eq_left hy]
                apply congrArg (pathEventWeight t)
                funext π
                apply propext
                constructor
                · rintro ⟨hsu, hpre, _⟩
                  exact ⟨hpre, hsu⟩
                · rintro ⟨hpre, hsu⟩
                  exact ⟨hsu, hpre, hsu.symm ▸ hy⟩
              · rw [ite_eq_right hy]
                simp only [pathEventWeight]
                refine Finset.sum_eq_zero fun π _ => ?_
                exact ite_eq_right (fun (hπ : suf π = y ∧ pre π = a ∧ hit (suf π)) =>
                  hy (hπ.1 ▸ hπ.2.2))
            _ = pathLaw t ρ m * (∑ y, if hit y then p y else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              have heq : pathEventWeight t (fun π => pre π = a ∧ suf π = y) =
                  pathLaw t ρ m * p y := by
                have hp' := suffixOccupationLaw_eq_conditional t hR ρ h hp y
                rw [suffix_prefix_event_eq_pathLaw t hR ρ hm] at hp'
                have hp'' := (div_eq_iff hp.ne').mp hp'
                rw [mul_comm]
                simpa only [pre, peakEarlier_agrees t hm, funext_iff, suf] using hp''
              rw [heq, mul_ite, mul_zero]
            _ ≤ E * pathEventWeight t (fun π => pre π = a) := by
              rw [hpref, mul_comm E]
              exact mul_le_mul_of_nonneg_left (hlocal s (Nat.sub_le _ _) hg w) hp.le
        · have hz : pathLaw t ρ m = 0 := le_antisymm (le_of_not_gt hp) (pathLaw_nonneg t hR _ _)
          rw [hpref, hz, mul_zero]
          exact (pathEventWeight_mono t hR (G := fun π => pre π = a) (fun _ _ h => h.1)).trans_eq
            (hpref.trans hz)
      · have hz : pathEventWeight t (fun π => pre π = a ∧ tie π ∧ G π) = 0 := by
          refine Finset.sum_eq_zero fun π _ => ?_
          exact ite_eq_right (fun (hπ : pre π = a ∧ tie π ∧ G π) =>
            hg (by
              change massLevel d R s / R ∈ Set.Icc lo hi
              rw [← (hnp π hπ.1).2]
              exact hπ.2.2))
        rw [hz]
        exact mul_nonneg hE (Finset.sum_nonneg fun π _ => by split_ifs; exacts [path_probability_nonneg t hR _, le_rfl])
    _ = E := by rw [← Finset.mul_sum, hsum, mul_one]


open scoped Topology

/-- Sum the conditional suffix estimates over the actual preceding history.
The complement of the incoming mass interval is charged at its exact weight. -/
theorem thermalPeakScore_eventually_tie_with_guard (d : Mesh) (F : Barrier) {x₀ X ε : ℝ}
    (hx₀ : 0 < x₀) (hX : 2 * x₀ ≤ X) (hε : 0 < ε) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀) (cut : ℕ), cut ≤ t.slots * t.rounds →
        ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut → ∀ v r : ℝ, 0 ≤ r →
        pathEventWeight t (fun π => |thermalPeakScore t cut v π| ≤ r) ≤
          C * (r + 1) * R ^ (-2 / 5 : ℝ) + B * R ^ (-2 / 5 + ε) +
            thermalPeakGuardFailure t (cut - ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots) (2 * x₀) X := by
  obtain ⟨C, B, hC, hB, hwin⟩ := actualThermalTie_eventually_window_le d F hx₀ hX hε
  refine ⟨C, B, hC, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hwin] with R hR hwinR
  intro s₀ t cut hcut hfit v r hr
  let n := ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots
  let m := cut - n
  have hcut' : m + n = cut := Nat.sub_add_cancel hfit
  have hh : m + n ≤ t.slots * t.rounds := hcut'.trans_le hcut
  have h₀ : 0 ≤ C * (r + 1) * R ^ (-2 / 5 : ℝ) + B * R ^ (-2 / 5 + ε) := by positivity
  have h := peak_prefix_slice_transfer t hR hh v r _ h₀ (2 * x₀) X
    (fun s hs hx w => hwinR t cut hcut hfit hs hx w r hr)
  rw [hcut'] at h
  exact h

private theorem massFraction_mono (d : Mesh) (hR : 0 < R) :
    Monotone (fun s => massLevel d R s / R) := by
  intro s l h
  unfold massLevel gap
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg d.positive.2.1.le hR.le)) hR.le

/-- At any live cut the start of its suffix is an earlier chronological
prefix. Falling below the incoming compact interval implies a floor exit
by the later cut. The upper bound follows from the initial fraction. -/
theorem thermalPeakGuard_live_exponential {d : Mesh} {F : Barrier} {lo live M B : ℝ}
    (hlo : 0 < lo) (hlive : lo < live) (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {m cut : ℕ}, m ≤ cut → cut ≤ t.slots * t.rounds →
          thermalPrefixDate t cut ≤ t.endDate → live ≤ t.flow (thermalPrefixDate t cut) →
          thermalPeakGuardFailure t m lo M ≤ (cut + 1 : ℝ) * (2 * Real.exp (-(c * R ^ 2))) := by
  obtain ⟨ε, W, K, η, _, _, hK, hη, hmass⟩ :=
    thermalMassWindow_allPrefixes_uniform (d := d) (F := F) hlo hlive hM hB
  refine ⟨η ^ 2 * B / (4 * K), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmass] with R hR hmassR
  intro s₀ t hstart hround m cut hm hcut hdate hl
  have htail := hmassR t hstart hround hcut hdate hl hη.le le_rfl
  have hguard : ∀ (π : Path t), (massLevel d R (prior t π m) / R ∉ Set.Icc lo M) →
      prior t π m < thermalMassFloor d lo R := by
    intro π hπ
    by_contra hn
    exact hπ ⟨(thermalMassFloor_bounds d hlo.le hR).1.trans (massFraction_mono d hR (Nat.le_of_not_gt hn)),
      (massFraction_mono d hR (Nat.sub_le _ _)).trans hstart⟩
  refine (pathEventWeight_mono t hR (G := fun π => ∃ j : Fin (cut + 1),
      prior t π j.val < thermalMassFloor d lo R ∨
      (η * (B * R ^ 2) + ε) * Real.exp W <
        |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val|)
    (fun π _ hπ => ⟨⟨m, Nat.lt_succ_of_le hm⟩, Or.inl (hguard π hπ)⟩)).trans ?_
  rw [show η ^ 2 * B / (4 * K) * R ^ 2 = η ^ 2 * (B * R ^ 2) / (4 * K) by ring]
  exact htail


private theorem thermalCut_count_le {B : ℝ} (hR : 1 ≤ R)
    (hround : (t.rounds : ℝ) ≤ B * R ^ 2) {cut : ℕ} (hcut : cut ≤ t.slots * t.rounds) :
    (cut : ℝ) + 1 ≤ ((d.list.card : ℝ) / d.δ * B + 1) * R ^ 4 := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := calc
    _ ≤ Real.log R ^ 2 / d.δ := Nat.floor_le (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2) hδ.le
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ (t.slots : ℝ) * t.rounds + 1 := by exact_mod_cast Nat.add_le_add_right hcut 1
    _ ≤ ((d.list.card : ℝ) / d.δ * R ^ 2) * (B * R ^ 2) + R ^ 4 :=
      add_le_add (mul_le_mul hslots hround (Nat.cast_nonneg _) (by positivity))
        (one_le_pow₀ hR)
    _ = _ := by ring

/-- The incoming guard fails with probability at most a constant times
`R⁻²`, uniformly over chronological prefixes of any live cut. -/
theorem thermalPeakGuard_live_le_inv_sq {d : Mesh} {F : Barrier} {lo M B : ℝ}
    (hlo : 0 < lo) (hlive : lo < d.θ) (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {m cut : ℕ}, m ≤ cut → cut ≤ t.slots * t.rounds →
          thermalPrefixDate t cut ≤ t.endDate →
          thermalPeakGuardFailure t m lo M ≤ G / R ^ 2 := by
  obtain ⟨c, hc, hguard⟩ :=
    thermalPeakGuard_live_exponential (d := d) (F := F) hlo hlive hM hB
  let H := (d.list.card : ℝ) / d.δ * B + 1
  have hδ := d.positive.2.1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨12 * H / c ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hguard] with R hR hguardR
  intro s₀ t hstart hround m cut hm hcut hdate
  have hR₀ := zero_lt_one.trans_le hR
  have hflow := t.solution.2.2.2 _ (thermalPrefixDate_mem t hR₀ le_rfl hdate)
  have hexp := Real.pow_div_factorial_le_exp (c * R ^ 2) (by positivity) 3
  norm_num at hexp
  have htail : Real.exp (-(c * R ^ 2)) ≤ 6 / (c ^ 3 * R ^ 6) := by
    have h := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(c * R ^ 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    apply (le_div_iff₀ (show 0 < c ^ 3 * R ^ 6 by positivity)).mpr
    calc
      _ = 6 * ((c * R ^ 2) ^ 3 / 6 * Real.exp (-(c * R ^ 2))) := by ring
      _ ≤ 6 := by linarith only [h]
  calc
    _ ≤ ((cut : ℝ) + 1) * (2 * Real.exp (-(c * R ^ 2))) :=
      hguardR t hstart hround hm hcut hdate hflow.1
    _ ≤ H * R ^ 4 * (2 * (6 / (c ^ 3 * R ^ 6))) :=
      mul_le_mul (thermalCut_count_le t hR hround hcut)
        (mul_le_mul_of_nonneg_left htail (by norm_num)) (by positivity) (by positivity)
    _ = 12 * H / c ^ 3 / R ^ 2 := by field_simp; ring

/-- An unconditional tie bound for the true prefix score at any live cut
with enough periods, uniform in the old shift and the radius. -/
theorem thermalPeakScore_eventually_tie_live {d : Mesh} {F : Barrier} {x₀ M B ε : ℝ}
    (hx₀ : 0 < x₀) (hlive : 2 * x₀ < d.θ) (hM : d.θ ≤ M) (hB : 0 < B)
    (hε : 0 < ε) :
    ∃ C A G : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ G ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ cut : ℕ,
          cut ≤ t.slots * t.rounds → ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut →
          thermalPrefixDate t cut ≤ t.endDate → ∀ v r : ℝ, 0 ≤ r →
          pathEventWeight t (fun π => |thermalPeakScore t cut v π| ≤ r) ≤
            C * (r + 1) * R ^ (-2 / 5 : ℝ) + A * R ^ (-2 / 5 + ε) + G / R ^ 2 := by
  obtain ⟨C, A, hC, hA, htie⟩ :=
    thermalPeakScore_eventually_tie_with_guard d F hx₀ (hlive.le.trans hM) hε
  obtain ⟨G, hG, hguard⟩ :=
    thermalPeakGuard_live_le_inv_sq (d := d) (F := F) (by positivity) hlive hM hB
  refine ⟨C, A, G, hC, hA, hG, ?_⟩
  filter_upwards [htie, hguard] with R htieR hguardR
  intro s₀ t hstart hround cut hcut hfit hdate v r hr
  exact (htieR t cut hcut hfit v r hr).trans
    (add_le_add_right (hguardR t hstart hround (Nat.sub_le _ _) hcut hdate) _)



/-- The narrow unconditional window preserves the conditional
`R^(-3/10)` rate and adds the live guard bound. -/
theorem thermalPeakScore_narrow_eventually_live {d : Mesh} {F : Barrier} {x₀ M B : ℝ}
    (hx₀ : 0 < x₀) (hlive : 2 * x₀ < d.θ) (hM : d.θ ≤ M) (hB : 0 < B) :
    ∃ C G : ℝ, 0 ≤ C ∧ 0 ≤ G ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ cut : ℕ,
          cut ≤ t.slots * t.rounds → ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut →
          thermalPrefixDate t cut ≤ t.endDate → ∀ v : ℝ,
          pathEventWeight t (fun π => |thermalPeakScore t cut v π| ≤
            2 * R ^ (1 / 10 : ℝ) + 10) ≤ C * R ^ (-3 / 10 : ℝ) + G / R ^ 2 := by
  obtain ⟨C, hC, htie⟩ := actualThermalTie_narrow_eventually d F hx₀ (hlive.le.trans hM)
  obtain ⟨G, hG, hguard⟩ :=
    thermalPeakGuard_live_le_inv_sq (d := d) (F := F) (by positivity) hlive hM hB
  refine ⟨C, G, hC, hG, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), htie, hguard] with R hR htieR hguardR
  intro s₀ t hstart hround cut hcut hfit hdate v
  let n := ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots
  let m := cut - n
  have hcut' : m + n = cut := Nat.sub_add_cancel hfit
  have hh : m + n ≤ t.slots * t.rounds := hcut'.trans_le hcut
  have h := peak_prefix_slice_transfer t hR hh v (2 * R ^ (1 / 10 : ℝ) + 10)
    (C * R ^ (-3 / 10 : ℝ)) (by positivity) (2 * x₀) M
    (fun s hs hx w => htieR t cut hcut hfit hs hx w)
  rw [hcut'] at h
  exact h.trans (add_le_add_right (hguardR t hstart hround (Nat.sub_le _ _) hcut hdate) _)

/-- A uniform tie bound can be averaged against any independent
normalized finite law for the old-record shift. -/
theorem thermalPeakScore_weighted_tie_le {ι : Type*} [Fintype ι] (cut : ℕ)
    (weight shift : ι → ℝ) (hnonneg : ∀ i, 0 ≤ weight i) (hnorm : ∑ i, weight i = 1)
    {r bound : ℝ} (htie : ∀ v : ℝ,
      pathEventWeight t (fun π => |thermalPeakScore t cut v π| ≤ r) ≤ bound) :
    (∑ i, weight i * pathEventWeight t (fun π => |thermalPeakScore t cut (shift i) π| ≤ r)) ≤
      bound := by
  calc
    _ ≤ ∑ i, weight i * bound := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (htie (shift i)) (hnonneg i)
    _ = bound := by rw [← Finset.sum_mul, hnorm, one_mul]

open MeasureTheory

private theorem finiteNearPeak_probability_error {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1)
    {a b u loss tieBound : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (htie : (∑ ω, if |X ω| ≤ (a + b) * u then w ω else 0) ≤ tieBound)
    (hplus : -a * u + (∑ ω, w ω * min (X ω + (a + b) * u) 0) -
      (∑ ω, w ω * min (X ω) 0) ≤ loss)
    (hminus : a * u + (∑ ω, w ω * min (X ω + (a + b) * (-u)) 0) -
      (∑ ω, w ω * min (X ω) 0) ≤ loss) :
    |(∑ ω, if 0 ≤ X ω then w ω else 0) - b / (a + b)| ≤
      loss / (u * (a + b)) + tieBound := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ : Measure Ω := Measure.sum (fun ω => ENNReal.ofReal (w ω) • Measure.dirac ω)
  have hmeasure (s : Set Ω) : μ s = ENNReal.ofReal (∑ ω, if ω ∈ s then w ω else 0) := by
    have hs : MeasurableSet s := trivial
    dsimp only [μ]
    rw [Measure.sum_apply _ hs, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' ω hs]
      by_cases hω : ω ∈ s <;> simp [hω, Set.indicator]
    · intro ω _
      split_ifs
      · exact hw ω
      · exact le_rfl
  have : IsProbabilityMeasure μ := ⟨by rw [hmeasure]; simpa using hnorm⟩
  have hreal (s : Set Ω) : μ.real s = ∑ ω, if ω ∈ s then w ω else 0 := by
    rw [Measure.real, hmeasure, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun ω _ => by split_ifs; exacts [hw ω, le_rfl]
  have hint (f : Ω → ℝ) : ∫ ω, f ω ∂μ = ∑ ω, w ω * f ω := by
    dsimp only [μ]
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  have hXi : Integrable X μ := integrable_sum_dirac
    (fun _ => ENNReal.ofReal_ne_top) (Summable.of_finite)
  let z := (a + b) * u
  have hz : 0 < z := mul_pos hab hu
  have hdensity : μ.real {ω | |X ω| ≤ z} ≤ (tieBound / z) * z := by
    rw [div_mul_cancel₀ _ hz.ne', hreal]
    exact htie
  have he := nearPeak_probability_error μ X measurable_from_top hXi hu hab hdensity
    (by simp only [hint]; exact hplus) (by simp only [hint]; exact hminus)
  have hcompl : 1 - μ.real {ω | X ω < 0} = ∑ ω, if 0 ≤ X ω then w ω else 0 := by
    rw [hreal, ← hnorm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : X ω < 0 <;> simp [h, not_le.mpr, le_of_not_gt]
  rw [hcompl] at he
  refine he.trans_eq ?_
  dsimp [z]
  field_simp

/-- The finite path average of the clipped prefix score at scale `scale`
after a signed displacement `shift` in the normalized score. -/
def thermalPeakClippedMean (cut : ℕ) (v scale shift : ℝ) : ℝ :=
  ∑ π : Path t, probability t π * min (thermalPeakScore t cut v π / scale + shift) 0

/-- The two tests compare actual entropy increments, each divided by the
score scale, with the frozen clipped score. The raw tie radius is
`scale * ((a + b) * u)` because the clipped mean uses the normalized score. -/
theorem thermalPeakScore_nearPeak_probability_error (hR : 0 < R) (cut : ℕ) (v : ℝ)
    {x scale u loss proxyError entropyCut entropyPlus entropyMinus tieBound : ℝ}
    (hx : 0 < x) (hscale : 0 < scale) (hu : 0 < u) :
    let a := 2 * d.rate * x * drift d F x
    let b := production d F x
    let M := thermalPeakClippedMean t cut v scale
    pathEventWeight t (fun π => |thermalPeakScore t cut v π| ≤ scale * ((a + b) * u)) ≤
      tieBound →
    entropyPlus - entropyCut ≤ loss → entropyMinus - entropyCut ≤ loss →
    |(entropyPlus - entropyCut) / scale - (-a * u + M ((a + b) * u) - M 0)| ≤ proxyError →
    |(entropyMinus - entropyCut) / scale - (a * u + M ((a + b) * (-u)) - M 0)| ≤ proxyError →
    |pathEventWeight t (fun π => 0 ≤ thermalPeakScore t cut v π) - b / (a + b)| ≤
      (loss / scale + proxyError) / (u * (a + b)) + tieBound := by
  dsimp only
  intro htie hnearPlus hnearMinus hproxyPlus hproxyMinus
  let a := 2 * d.rate * x * drift d F x
  let b := production d F x
  let M := thermalPeakClippedMean t cut v scale
  have hrate := d.positive.2.2.2.2.2.1
  have hfa := drift_pos (d := d) (F := F) hx
  have hfb := production_pos (d := d) (F := F) hx
  have hab : 0 < a + b := by dsimp only [a, b]; positivity
  have hwindow (π : Path t) : |thermalPeakScore t cut v π / scale| ≤ (a + b) * u ↔
      |thermalPeakScore t cut v π| ≤ scale * ((a + b) * u) := by
    rw [abs_div, abs_of_pos hscale, div_le_iff₀ hscale, mul_comm scale]
  have hplus : -a * u + M ((a + b) * u) - M 0 ≤ loss / scale + proxyError := by
    have h := div_le_div_of_nonneg_right hnearPlus hscale.le
    linarith only [h, (abs_le.mp hproxyPlus).1]
  have hminus : a * u + M ((a + b) * (-u)) - M 0 ≤ loss / scale + proxyError := by
    have h := div_le_div_of_nonneg_right hnearMinus hscale.le
    linarith only [h, (abs_le.mp hproxyMinus).1]
  have he := finiteNearPeak_probability_error (probability t)
    (fun π => thermalPeakScore t cut v π / scale) (path_probability_nonneg t hR)
    (path_probability_sum t hR) hu hab
    (by simpa only [hwindow, pathEventWeight] using htie)
    (by simpa only [M, thermalPeakClippedMean, add_zero] using hplus)
    (by simpa only [M, thermalPeakClippedMean, add_zero] using hminus)
  simpa only [pathEventWeight, show ∀ y : ℝ, 0 ≤ y / scale ↔ 0 ≤ y by
    intro y
    rw [le_div_iff₀ hscale, zero_mul]] using he


/-- At live cuts the unconditional raw tie bound contributes an explicit
error to the two-neighbor test. Both entropy proxy discrepancies are
measured after division by `R`, and the window is in raw score units. -/
theorem thermalPeakScore_eventually_nearPeak_live {d : Mesh} {F : Barrier} {x₀ M B ε : ℝ}
    (hx₀ : 0 < x₀) (hlive : 2 * x₀ < d.θ) (hM : d.θ ≤ M) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C A G : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ G ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ cut : ℕ,
          cut ≤ t.slots * t.rounds → ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut →
          thermalPrefixDate t cut ≤ t.endDate → ∀ v : ℝ,
          ∀ {u loss proxyError entropyCut entropyPlus entropyMinus : ℝ}, 0 < u →
          let x := t.flow (thermalPrefixDate t cut)
          let a := 2 * d.rate * x * drift d F x
          let b := production d F x
          let clip := thermalPeakClippedMean t cut v R
          entropyPlus - entropyCut ≤ loss → entropyMinus - entropyCut ≤ loss →
          |(entropyPlus - entropyCut) / R - (-a * u + clip ((a + b) * u) - clip 0)| ≤ proxyError →
          |(entropyMinus - entropyCut) / R - (a * u + clip ((a + b) * (-u)) - clip 0)| ≤ proxyError →
          |pathEventWeight t (fun π => 0 ≤ thermalPeakScore t cut v π) - b / (a + b)| ≤
            (loss / R + proxyError) / (u * (a + b)) +
              (C * (R * ((a + b) * u) + 1) * R ^ (-2 / 5 : ℝ) +
                A * R ^ (-2 / 5 + ε) + G / R ^ 2) := by
  obtain ⟨C, A, G, hC, hA, hG, htie⟩ := thermalPeakScore_eventually_tie_live hx₀ hlive hM hB hε
  refine ⟨C, A, G, hC, hA, hG, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), htie] with R hR htieR
  intro s₀ t hstart hround cut hcut hfit hdate v u loss proxyError entropyCut entropyPlus
    entropyMinus hu
  dsimp only
  intro hnearPlus hnearMinus hproxyPlus hproxyMinus
  let x := t.flow (thermalPrefixDate t cut)
  let a := 2 * d.rate * x * drift d F x
  let b := production d F x
  have hx : 0 < x := d.positive.2.2.2.1.1.trans_le
    (t.solution.2.2.2 _ (thermalPrefixDate_mem t hR le_rfl hdate)).1
  have hrate := d.positive.2.2.2.2.2.1
  have hfa := drift_pos (d := d) (F := F) hx
  have hfb := production_pos (d := d) (F := F) hx
  have hwindow : 0 ≤ R * ((a + b) * u) := by dsimp only [a, b]; positivity
  exact thermalPeakScore_nearPeak_probability_error t hR cut v hx hR hu
    (htieR t hstart hround cut hcut hfit hdate v _ hwindow)
    hnearPlus hnearMinus hproxyPlus hproxyMinus

end QG.Scalar.Records
