import QG.Scalar.BlackHoles.Records.Histories.RetainedWindowProbability
import QG.Scalar.BlackHoles.Records.Histories.ThermalQuadrature

/-! Terminal mass concentration for the full finite path law. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Two-sided error control up to a candidate first exit, using the stopped
increment at that date and survival only at the earlier dates. -/
theorem contactLevel_referenceAbs_le_of_prefixEstimate {scale a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (floor : ℕ) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (hπ : probability t π ≠ 0)
    (habove : ∀ j < m, floor ≤ prior t π j)
    (hquiet : ∀ j ≤ m, |stoppedContactSum t (contactLevelIncrement t scale) floor π j| ≤ a)
    (reference L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hcompare : ∀ j ≤ m,
      |scale * s₀ + contactMeanPrefix t (contactLevelIncrement t scale) π j - reference j| ≤
        ε + ∑ i ∈ Finset.range j, L i * |scale * (prior t π i : ℝ) - reference i|) :
    |scale * (prior t π m : ℝ) - reference m| ≤
      (a + ε) * Real.exp (∑ j ∈ Finset.range m, L j) := by
  let Z := contactLevelIncrement t scale
  let dist (j : ℕ) := |scale * (prior t π j : ℝ) - reference j|
  let v (j : ℕ) := a + ε + ∑ i ∈ Finset.range (min j m), L i * dist i
  have hv (j : ℕ) : 0 ≤ v j := add_nonneg (add_nonneg ha hε)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hL i) (abs_nonneg _))
  have hd (j : ℕ) (hj : j ≤ m) : dist j ≤ v j := by
    let S := stoppedContactSum t Z floor π j
    let M := scale * s₀ + contactMeanPrefix t Z π j - reference j
    have he := stoppedContactSum_level_eq t scale floor π hπ (hj.trans hm)
      (fun i hi => habove i (hi.trans_le hj))
    have heq : scale * (prior t π j : ℝ) - reference j = S + M := by
      rw [he]
      unfold S M Z
      ring
    change |scale * (prior t π j : ℝ) - reference j| ≤ v j
    rw [heq]
    calc
      _ ≤ |S| + |M| := abs_add_le ..
      _ ≤ a + (ε + ∑ i ∈ Finset.range j, L i * dist i) :=
        add_le_add (hquiet j hj) (hcompare j hj)
      _ = _ := by rw [show v j = a + ε + ∑ i ∈ Finset.range j, L i * dist i by
          simp only [v, Nat.min_eq_left hj]]; ring
  have hstep (j : ℕ) (_ : 0 ≤ j) : v (j + 1) ≤ (1 + L j) * v j + 0 := by
    rw [add_zero, add_mul, one_mul]
    by_cases hj : j < m
    · have heq : v (j + 1) = v j + L j * dist j := by
        simp only [v, Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_of_lt hj),
          Finset.sum_range_succ, add_assoc]
      rw [heq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hd j hj.le) (hL j)) _
    · have heq : v (j + 1) = v j := by
        simp only [v, Nat.min_eq_right (by omega : m ≤ j + 1),
          Nat.min_eq_right (by omega : m ≤ j)]
      rw [heq]
      exact le_add_of_nonneg_right (mul_nonneg (hL j) (hv j))
  have hG := discrete_gronwall (b := fun _ => 0) (hv 0) hstep
    (fun j _ => hL j) (fun _ _ => le_rfl) (Nat.zero_le m)
  exact (hd m le_rfl).trans (by
    simpa only [v, Nat.zero_min, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero, add_zero, Nat.Ico_zero_eq_range] using hG)

/-- The thermal prefix comparison is needed only on supported paths and up
to the candidate first exit. Its scale is the energy coordinate `δ * prior`. -/
def terminalPrefixDriftComparison (floor horizon : ℕ) (reference L : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ (π : Path t) (j : ℕ), j ≤ horizon → probability t π ≠ 0 →
    (∀ i < j, floor ≤ prior t π i) →
    |d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π j - reference j| ≤
      ε + ∑ i ∈ Finset.range j, L i * |d.δ * (prior t π i : ℝ) - reference i|

/-- On the event that the stopped fluctuations remain bounded through the
terminal date, a reference margin forbids a first exit and the final
two-sided bound holds. -/
theorem terminalLevel_window_of_quiet {floor horizon : ℕ}
    (hh : horizon ≤ t.slots * t.rounds) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (reference L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hcompare : terminalPrefixDriftComparison t floor horizon reference L ε)
    (hmargin : ∀ j ≤ horizon,
      d.δ * floor + (a + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤ reference j)
    (π : Path t) (hπ : probability t π ≠ 0)
    (hquiet : ∀ j ≤ horizon,
      |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j| ≤ a) :
    floor ≤ prior t π horizon ∧
      |d.δ * (prior t π horizon : ℝ) - reference horizon| ≤
        (a + ε) * Real.exp (∑ i ∈ Finset.range horizon, L i) := by
  have hlocal (j : ℕ) (hj : j ≤ horizon) (habove : ∀ i < j, floor ≤ prior t π i) :=
    contactLevel_referenceAbs_le_of_prefixEstimate t ha hε floor π (hj.trans hh) hπ habove
      (fun i hi => hquiet i (hi.trans hj)) reference L hL
      (fun k hk => hcompare π k (hk.trans hj) hπ (fun i hi => habove i (hi.trans_le hk)))
  have hstay : floor ≤ prior t π horizon := by
    by_contra! hbelow
    have hex : ∃ j, prior t π j < floor := ⟨horizon, hbelow⟩
    let j := Nat.find hex
    have hj : j ≤ horizon := Nat.find_min' hex hbelow
    have habove (i : ℕ) (hi : i < j) : floor ≤ prior t π i :=
      le_of_not_gt (Nat.find_min hex hi)
    have hcross : prior t π j < floor := Nat.find_spec hex
    have hcross' : d.δ * (prior t π j : ℝ) < d.δ * floor :=
      mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hcross) d.positive.2.1
    linarith only [hcross', hmargin j hj, (abs_le.mp (hlocal j hj habove)).1]
  exact ⟨hstay, hlocal horizon le_rfl
    (fun i hi => hstay.trans (prior_antitone t π hi.le))⟩

/-- Either a floor failure or a terminal mass-window failure forces a
large stopped fluctuation under the full finite path law. -/
theorem pathEventWeight_terminalMassWindow_le_stopped (hR : 0 < R) {floor horizon : ℕ}
    (hh : horizon ≤ t.slots * t.rounds) {a ε massRef massTolerance : ℝ}
    (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (reference L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hcompare : terminalPrefixDriftComparison t floor horizon reference L ε)
    (hmargin : ∀ j ≤ horizon,
      d.δ * floor + (a + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤ reference j)
    (hwindow : (a + ε) * Real.exp (∑ i ∈ Finset.range horizon, L i) / R +
      |reference horizon / R - massRef| ≤ massTolerance) :
    pathEventWeight t (fun π => prior t π horizon < floor ∨
      massTolerance < |massLevel d R (prior t π horizon) - massRef|) ≤
      pathEventWeight t (fun π => ∃ j : Fin (horizon + 1),
        a ≤ |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j.val|) := by
  refine pathEventWeight_mono t hR fun π hπ hbad => ?_
  by_contra hsmall
  have hquiet (j : ℕ) (hj : j ≤ horizon) :
      |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j| ≤ a :=
    (lt_of_not_ge fun h => hsmall ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩).le
  obtain ⟨hfloor, hterminal⟩ :=
    terminalLevel_window_of_quiet t hh ha hε reference L hL hcompare hmargin π hπ hquiet
  have hscale :
      massLevel d R (prior t π horizon) - massRef =
        (d.δ * (prior t π horizon : ℝ) - reference horizon) / R +
          (reference horizon / R - massRef) := by
    simp only [massLevel, gap]
    ring
  have herr : |massLevel d R (prior t π horizon) - massRef| ≤ massTolerance := by
    rw [hscale]
    refine (abs_add_le ..).trans ((add_le_add ?_ (le_refl _)).trans hwindow)
    rw [abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right hterminal hR.le
  exact hbad.elim (not_lt_of_ge hfloor) (not_lt_of_ge herr)

/-- Gaussian stopped maximum for the actual energy increments on the
full finite history law. The exponential contact moments are used only
above the specified positive mass floor. -/
theorem stoppedContactLevel_max_le_gaussian_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      pathEventWeight t (fun π => ∃ j : Fin (horizon + 1),
        η * N ≤ |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j.val|) ≤
        (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨B, hB, hbound⟩ := contactLevelCentered_secondExp_decay_uniform (d := d) hq hc₀ hc
  let r := q / 2
  let C := (d.list.card : ℝ) * (Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ)))
  have hr : 0 < r := half_pos hq
  have hδ : 0 < d.δ := d.positive.2.1
  have hden : 0 < 1 - Real.exp (-r * d.δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hr hδ)))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_nonneg _) hden.le)
  refine ⟨1 + B * C, by positivity, ?_⟩
  intro F R s₀ t hR floor horizon hh hd hqfloor N η hN hη hηc
  let b (u : t.Port) := B * Real.exp (-r * (d.δ * (t.freq u : ℝ)))
  apply stoppedContactSum_max_le_gaussian t hR _ floor horizon hh b
    (fun _ => mul_nonneg hB (Real.exp_nonneg _)) (by positivity) hη hηc
  · have hsum := contactFrequency_exp_sum_le t hr
    have hsum' : (∑ u : t.Port, Real.exp (-r * (d.δ * (t.freq u : ℝ)))) ≤ (t.rounds : ℝ) * C := by
      simpa only [C, ← mul_assoc] using hsum
    calc
      _ = B * ∑ u : t.Port, Real.exp (-r * (d.δ * (t.freq u : ℝ))) := by
        rw [Finset.mul_sum]
      _ ≤ B * ((t.rounds : ℝ) * C) := mul_le_mul_of_nonneg_left hsum' hB
      _ = (B * C) * t.rounds := by ring
      _ ≤ (B * C) * N := mul_le_mul_of_nonneg_left hN (mul_nonneg hB hC)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ ((Nat.cast_nonneg t.rounds).trans hN)
        linarith
  · intro u s hfs hs
    have hdim := hd.trans_le (dimension_mono d hR hfs)
    have hs₀ : s ≠ 0 := by
      intro hz
      rw [hz, zeroLevel] at hdim
      exact (Nat.lt_irrefl _) hdim
    have he : ¬ exception t u s := by
      intro he
      rw [he.2.2.2] at hdim
      exact (Nat.lt_irrefl _) hdim
    have hmass : q ≤ d.rate * massLevel d R s / R := by
      exact hqfloor.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfs) (div_pos hδ hR).le)
          d.positive.2.2.2.2.2.1.le) hR.le)
    exact hbound t hR u s hs hs₀ he hmass

/-- Gaussian stopped maximum for the actual energy increments on the
full finite history law. The exponential contact moments are used only
above the specified positive mass floor. -/
theorem stoppedContactLevel_max_le_gaussian (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      pathEventWeight t (fun π => ∃ j : Fin (horizon + 1),
        η * N ≤ |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j.val|) ≤
        (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨K, hK, hmax⟩ := stoppedContactLevel_max_le_gaussian_uniform (d := d) hq hc₀ hc
  exact ⟨K, hK, hmax t hR⟩

/-- One Gaussian budget controls the union of floor failure and departure
from the terminal mass window. A full-prefix thermal drift comparison and
a deterministic reference margin are the only drift inputs. -/
theorem pathEventWeight_terminalMassWindow_gaussian_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η ε massRef massTolerance : ℝ}, (t.rounds : ℝ) ≤ N →
        0 ≤ η → η ≤ 2 * K * c → 0 ≤ ε →
      ∀ (reference L : ℕ → ℝ), (∀ j, 0 ≤ L j) →
        terminalPrefixDriftComparison t floor horizon reference L ε →
        (∀ j ≤ horizon, d.δ * floor +
          (η * N + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤ reference j) →
        (η * N + ε) * Real.exp (∑ i ∈ Finset.range horizon, L i) / R +
          |reference horizon / R - massRef| ≤ massTolerance →
        pathEventWeight t (fun π => prior t π horizon < floor ∨
          massTolerance < |massLevel d R (prior t π horizon) - massRef|) ≤
          (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨K, hK, hmax⟩ := stoppedContactLevel_max_le_gaussian_uniform (d := d) hq hc₀ hc
  refine ⟨K, hK, ?_⟩
  intro F R s₀ t hR floor horizon hh hd hqfloor N η ε massRef massTolerance hN hη hηc hε
    reference L hL hcompare hmargin hwindow
  have ha : 0 ≤ η * N := mul_nonneg hη ((Nat.cast_nonneg t.rounds).trans hN)
  exact (pathEventWeight_terminalMassWindow_le_stopped t hR hh ha hε reference L hL
    hcompare hmargin hwindow).trans (hmax t hR hh hd hqfloor hN hη hηc)

/-- One Gaussian budget controls the union of floor failure and departure
from the terminal mass window. A full-prefix thermal drift comparison and
a deterministic reference margin are the only drift inputs. -/
theorem pathEventWeight_terminalMassWindow_gaussian (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η ε massRef massTolerance : ℝ}, (t.rounds : ℝ) ≤ N →
        0 ≤ η → η ≤ 2 * K * c → 0 ≤ ε →
      ∀ (reference L : ℕ → ℝ), (∀ j, 0 ≤ L j) →
        terminalPrefixDriftComparison t floor horizon reference L ε →
        (∀ j ≤ horizon, d.δ * floor +
          (η * N + ε) * Real.exp (∑ i ∈ Finset.range j, L i) ≤ reference j) →
        (η * N + ε) * Real.exp (∑ i ∈ Finset.range horizon, L i) / R +
          |reference horizon / R - massRef| ≤ massTolerance →
        pathEventWeight t (fun π => prior t π horizon < floor ∨
          massTolerance < |massLevel d R (prior t π horizon) - massRef|) ≤
          (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨K, hK, hmass⟩ := pathEventWeight_terminalMassWindow_gaussian_uniform (d := d) hq hc₀ hc
  exact ⟨K, hK, hmass t hR⟩

/-- The finite drift and quadrature estimates on physical prefixes supply the
first-exit comparison with the actual thermal reference and slot weights. -/
theorem terminalPrefixDriftComparison_of_thermal (hR : 0 < R)
    {x₀ : ℝ} (hx₀ : x₀ ≤ d.θ) {floor horizon : ℕ} (hh : horizon ≤ t.slots * t.rounds)
    (A : ℕ → ℝ)
    (hA : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ A j * |x - y|)
    (hdate : ∀ j ≤ horizon, thermalPrefixDate t j ≤ t.endDate)
    (hfloor : x₀ ≤ massLevel d R floor / R) {εfinite εquad : ℝ}
    (hfinite : ∀ (π : Path t) (j : ℕ), j ≤ horizon → probability t π ≠ 0 →
      (∀ i < j, floor ≤ prior t π i) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π j -
        ∑ u : t.Port, if u.val < j then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤
        εfinite)
    (hquad : ∀ j ≤ horizon,
      |d.δ * s₀ + (∑ u : t.Port, if u.val < j then
        thermalReferenceContactIncrement t u (thermalPrefixReference t u.val) else 0) -
        thermalPrefixReference t j| ≤ εquad) :
    terminalPrefixDriftComparison t floor horizon (thermalPrefixReference t)
      (thermalContactLipschitzWeight t A) (εfinite + εquad) := by
  intro π j hj hπ halive
  exact contactMeanPrefix_compare_thermalReference_on_positiveFloor t hR hx₀ A hA π (hj.trans hh) (hdate j hj)
    hfloor halive (hfinite π j hj hπ halive) (hquad j hj)

/-- The rounding of the body dimension changes its logarithm by at most
`log 2` at any energy level. -/
theorem log_dimension_mass_rounding (d : Mesh) (R : ℝ) (s : ℕ) :
    |Real.log (D d R s : ℝ) - d.rate * massLevel d R s ^ 2| ≤ Real.log 2 := by
  let x := d.rate * massLevel d R s ^ 2
  have hx : 0 ≤ x := mul_nonneg d.positive.2.2.2.2.2.1.le (sq_nonneg _)
  have hdim : (D d R s : ℝ) = (⌊Real.exp x⌋₊ : ℝ) := rfl
  have hlo : Real.exp x / 2 ≤ (D d R s : ℝ) := by
    rw [hdim]
    have h1 : (1 : ℝ) ≤ ⌊Real.exp x⌋₊ := by
      exact_mod_cast (Nat.le_floor (n := 1)
        (by simpa only [Nat.cast_one] using Real.one_le_exp hx))
    linarith [Nat.lt_floor_add_one (Real.exp x)]
  have hhi : (D d R s : ℝ) ≤ Real.exp x := by
    rw [hdim]
    exact Nat.floor_le (Real.exp_nonneg _)
  have hloglo := Real.log_le_log (show 0 < Real.exp x / 2 by positivity) hlo
  have hloghi := Real.log_le_log ((show 0 < Real.exp x / 2 by positivity).trans_le hlo) hhi
  rw [Real.log_div (Real.exp_pos x).ne' (by norm_num), Real.log_exp] at hloglo
  rw [Real.log_exp] at hloghi
  change |Real.log (D d R s : ℝ) - x| ≤ Real.log 2
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Converting a mass window to a log-dimension window loses only the
quadratic mass variation and the explicit rounding error. -/
theorem log_dimension_window_of_mass (d : Mesh) (R : ℝ) (s : ℕ)
    {massRef massTolerance : ℝ}
    (hmass : |massLevel d R s - massRef| ≤ massTolerance) :
    |Real.log (D d R s : ℝ) - d.rate * massRef ^ 2| ≤
      Real.log 2 + d.rate * (massTolerance * (2 * |massRef| + massTolerance)) := by
  let E := massLevel d R s
  have hT : 0 ≤ massTolerance := (abs_nonneg _).trans hmass
  have hsum : |E + massRef| ≤ 2 * |massRef| + massTolerance := by
    calc
      _ = |(E - massRef) + (2 * massRef)| := by congr 1; ring
      _ ≤ |E - massRef| + |2 * massRef| := abs_add_le ..
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hsq : |E ^ 2 - massRef ^ 2| ≤ massTolerance * (2 * |massRef| + massTolerance) := by
    rw [show E ^ 2 - massRef ^ 2 = (E - massRef) * (E + massRef) by ring, abs_mul]
    exact mul_le_mul hmass hsum (abs_nonneg _) hT
  calc
    _ = |(Real.log (D d R s : ℝ) - d.rate * E ^ 2) +
        d.rate * (E ^ 2 - massRef ^ 2)| := by congr 1; ring
    _ ≤ |Real.log (D d R s : ℝ) - d.rate * E ^ 2| + |d.rate * (E ^ 2 - massRef ^ 2)| :=
      abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg d.positive.2.2.2.2.2.1.le]
      exact add_le_add (log_dimension_mass_rounding d R s)
        (mul_le_mul_of_nonneg_left hsq d.positive.2.2.2.2.2.1.le)

/-- Any full-law mass-window estimate transfers to the corresponding
log-dimension window, with the same floor failure event. -/
theorem pathEventWeight_logDimensionWindow_le_massWindow (hR : 0 < R)
    (floor horizon : ℕ) (massRef massTolerance : ℝ) :
    pathEventWeight t (fun π => prior t π horizon < floor ∨
      Real.log 2 + d.rate * (massTolerance * (2 * |massRef| + massTolerance)) <
        |Real.log (D d R (prior t π horizon) : ℝ) - d.rate * massRef ^ 2|) ≤
      pathEventWeight t (fun π => prior t π horizon < floor ∨
        massTolerance < |massLevel d R (prior t π horizon) - massRef|) := by
  refine pathEventWeight_mono t hR fun π _ h => ?_
  rcases h with hfloor | hdim
  · exact Or.inl hfloor
  · exact Or.inr (lt_of_not_ge fun hmass =>
      not_lt_of_ge (log_dimension_window_of_mass d R (prior t π horizon) hmass) hdim)

/-- A joint floor-or-mass estimate is charged once in the numerical
and Born lower bounds for the same retained surprisal window. -/
theorem retainedHistoryPaths_mass_ge_of_jointErrors (hR : 0 < R) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    {entropyRef massRef massTolerance β ε energyError surprisalError : ℝ}
    (henergy : pathEventWeight t (fun π => prior t π m < floor ∨
      massTolerance < |massLevel d R (prior t π m) - massRef|) ≤ energyError)
    (hsurprisal : pathEventWeight t (fun π => probability t π ≠ 0 ∧
      ∃ j : Fin (m + 1), (∀ i < j.val, floor ≤ prior t π i) ∧
        β ≤ |-Real.log (pathLaw t π j.val) -
          contactMeanPrefix t (contactSurprisalIncrement t) π j.val|) ≤ surprisalError)
    (hentropy : ∀ π, probability t π ≠ 0 → floor ≤ prior t π m →
      |massLevel d R (prior t π m) - massRef| ≤ massTolerance →
      |contactMeanPrefix t (contactSurprisalIncrement t) π m - entropyRef| ≤ ε) :
    let a := entropyRef - (β + ε)
    let b := entropyRef + (β + ε)
    let S := retainedHistoryPaths t m floor τ a b
    1 - (energyError + surprisalError) ≤ (∑ π ∈ S, pathLaw t π m) ∧
      1 - (energyError + surprisalError) - matrixHistoryDiscrepancy t z ρ m floor ≤
        ∑ π ∈ S, matrixHistoryMass t z π m ρ := by
  let a := entropyRef - (β + ε)
  let b := entropyRef + (β + ε)
  let select (π : Path t) := floor ≤ prior t π m ∧
    0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b
  let badEnergy (π : Path t) := prior t π m < floor ∨
    massTolerance < |massLevel d R (prior t π m) - massRef|
  let badSurprisal (π : Path t) := probability t π ≠ 0 ∧
    ∃ j : Fin (m + 1), (∀ i < j.val, floor ≤ prior t π i) ∧
      β ≤ |-Real.log (pathLaw t π j.val) - contactMeanPrefix t (contactSurprisalIncrement t) π j.val|
  have hselect (π : Path t) (hπ : probability t π ≠ 0)
      (he : ¬ badEnergy π) (hs : ¬ badSurprisal π) : select π := by
    have hfloor : floor ≤ prior t π m := le_of_not_gt fun h => he (Or.inl h)
    have hmass : |massLevel d R (prior t π m) - massRef| ≤ massTolerance :=
      le_of_not_gt fun h => he (Or.inr h)
    have hpath : 0 < pathLaw t π m := by
      unfold pathLaw
      refine Finset.prod_pos fun u _ => ?_
      by_cases hu : u.val < m
      · rw [ite_eq_left hu]
        exact lt_of_le_of_ne (contactLaw_nonneg t hR u _ _)
          (fun h => hπ (Finset.prod_eq_zero (Finset.mem_univ u) h.symm))
      · rw [ite_eq_right hu]
        exact zero_lt_one
    have hfluct : |-Real.log (pathLaw t π m) -
        contactMeanPrefix t (contactSurprisalIncrement t) π m| ≤ β := by
      refine (lt_of_not_ge fun h => hs ⟨hπ, ⟨m, Nat.lt_succ_self m⟩, ?_, h⟩).le
      exact fun i hi => hfloor.trans (prior_antitone t π hi.le)
    have hmean := hentropy π hπ hfloor hmass
    have habs : |-Real.log (pathLaw t π m) - entropyRef| ≤ β + ε := by
      rw [show -Real.log (pathLaw t π m) - entropyRef =
        (-Real.log (pathLaw t π m) - contactMeanPrefix t (contactSurprisalIncrement t) π m) +
          (contactMeanPrefix t (contactSurprisalIncrement t) π m - entropyRef) by ring]
      exact (abs_add_le ..).trans (add_le_add hfluct hmean)
    have ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨hfloor, hpath, by constructor <;> dsimp only [a, b] <;> linarith⟩
  let w (P : Path t → Prop) (π : Path t) := if P π then probability t π else 0
  have hw (P : Path t → Prop) (π : Path t) : 0 ≤ w P π := by
    unfold w
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl
  have hpoint (π : Path t) : probability t π ≤
      w select π + w badEnergy π + w badSurprisal π := by
    by_cases hπ : probability t π = 0
    · rw [hπ]
      exact add_nonneg (add_nonneg (hw _ _) (hw _ _)) (hw _ _)
    have h1 := hw select π
    have h2 := hw badEnergy π
    have h3 := hw badSurprisal π
    by_cases he : badEnergy π
    · simp only [w, ite_eq_left he] at h1 h3 ⊢
      linarith only [h1, h3]
    by_cases hs : badSurprisal π
    · simp only [w, ite_eq_left hs] at h1 h2 ⊢
      linarith only [h1, h2]
    have h := hselect π hπ he hs
    simp only [w, ite_eq_left h] at h2 h3 ⊢
    linarith only [h2, h3]
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpoint π)
  simp only [path_probability_sum t hR, Finset.sum_add_distrib] at htotal
  change 1 ≤ pathEventWeight t select + pathEventWeight t badEnergy +
    pathEventWeight t badSurprisal at htotal
  change pathEventWeight t badEnergy ≤ energyError at henergy
  change pathEventWeight t badSurprisal ≤ surprisalError at hsurprisal
  have hweight : 1 - (energyError + surprisalError) ≤ pathEventWeight t select := by
    linarith only [htotal, henergy, hsurprisal]
  have hweights := retainedHistoryPaths_weight_eq t hR m floor hm τ a b
  have hborn := retainedHistoryPaths_mass_error t hR z m floor hm τ a b ρ
  change |(∑ π ∈ retainedHistoryPaths t m floor τ a b, matrixHistoryMass t z π m ρ) -
    pathEventWeight t select| ≤ matrixHistoryDiscrepancy t z ρ m floor at hborn
  exact ⟨hweight.trans_eq hweights.symm, by linarith only [hweight, (abs_le.mp hborn).1]⟩

end QG.Scalar.Records
