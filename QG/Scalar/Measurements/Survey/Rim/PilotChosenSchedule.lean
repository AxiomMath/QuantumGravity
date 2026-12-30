import QG.Scalar.Measurements.Survey.Rim.PilotChosenWindowRim
import QG.Scalar.Measurements.Survey.Rim.PilotChosenDesignSlack

/-! Common dates for the two short rim switches and four fixed grazing flights. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.PilotSettings Canonical.StationSources
open ScalarModel.Stations (frequency gridScale)

set_option autoImplicit false

/-- The short time unit at index `i`, with its fixed carrier coefficient. -/
def pilotChosenShortUnit (κ : Fin 6 → ℝ) (N : ℕ) (i : Fin 6) : ℝ :=
  gridScale N / (κ i * frequency N i)

/-- Both rim start factors are independent of the resolution. -/
def pilotChosenRimStartFactor (D : Design) (κ : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then 2 else (3 + D.rimX false) * κ 1 / κ 0

/-- Each grazing interval lies in its own fixed early portion of the time budget. -/
def pilotChosenGrazingStart (t₀ : ℝ) (i : Fin 6) : ℝ :=
  (4 * (i.val : ℝ)-7) * (t₀/32)

def pilotChosenGrazingStop (t₀ : ℝ) (i : Fin 6) : ℝ :=
  pilotChosenGrazingStart t₀ i + 3*(t₀/32)

def pilotChosenGrazingDate (t₀ : ℝ) (i : Fin 6) (side : Bool) : ℝ :=
  pilotChosenGrazingStart t₀ i + (if side then 2 else 1)*(t₀/32)

/-- Date and scalar design inputs of the two registered window constructors.
The structure has no prediction, grid, disk or background member parameter. -/
structure PilotChosenSchedule (D : Design) (κ : Fin 6 → ℝ) (N : ℕ) (t₀ C : ℝ) where
  ready : ℝ
  finish : ℝ
  start : Fin 6 → ℝ
  stop : Fin 6 → ℝ
  ready_eq : ready = pilotChosenShortUnit κ N 0
  ready_pos : 0 < ready
  finish_pos : 0 < finish
  finish_lt : finish < t₀
  ready_lt_start : ∀ i, ready < start i
  stop_lt_finish : ∀ i, stop i < finish
  forward : ∀ i, start i < stop i
  ordered : ∀ i j, i < j → stop i < start j
  rimStartFactor_pos : ∀ i : Fin 6, i.val < 2 → 0 < pilotChosenRimStartFactor D κ i
  rimStart : ∀ i : Fin 6, i.val < 2 →
    start i = pilotChosenRimStartFactor D κ i * pilotChosenShortUnit κ N i
  rimStop : ∀ i : Fin 6, i.val < 2 →
    stop i = start i + pilotChosenRimDuration D N i (κ i * frequency N i)
  grazingStart : ∀ i : Fin 6, 2 ≤ i.val → start i = pilotChosenGrazingStart t₀ i
  grazingStop : ∀ i : Fin 6, 2 ≤ i.val → stop i = pilotChosenGrazingStop t₀ i
  dateGap : ∀ i : Fin 6, 2 ≤ i.val →
    1/C ≤ pilotChosenGrazingDate t₀ i true - pilotChosenGrazingDate t₀ i false
  dateInside : ∀ i : Fin 6, 2 ≤ i.val → ∀ side,
    pilotChosenGrazingDate t₀ i side ∈ Icc (start i) (stop i)
  bumpInside : ∀ i : Fin 6, 2 ≤ i.val → ∀ side,
    bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i side) ⊆ Icc (start i) (stop i)
  bumpApart : ∀ i : Fin 6, 2 ≤ i.val →
    Disjoint (bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i false))
      (bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i true))
  constant_pos : 0 < C
  rimFactor : ∀ side, 1/C ≤ D.rimX side ∧ D.rimX side ≤ C
  width : ∀ i, D.width i < C
  depth : 1/C ≤ D.depth ∧ D.depth ≤ C
  sine : 1/C ≤ D.grazingSine^2 ∧ D.grazingSine^2 ≤ C

private theorem bumpDates_radius (D : Design) {N : ℕ} (hN : 0 < N) (i : Fin 6)
    (date : ℝ) {t : ℝ} (ht : t ∈ bumpDates (D.endBump N i) date) :
    |t-date| ≤ D.width i/N := by
  let w := D.width i / N
  have hw : 0 < w := div_pos (D.widthPositive i) (Nat.cast_pos.mpr hN)
  let A := fun t : ℝ => (t-date)/w
  have hc : Continuous A := (continuous_id.sub continuous_const).div_const _
  have hSub : bumpDates (D.endBump N i) date ⊆ A ⁻¹' Icc (-1) 1 := by
    apply closure_minimal _ (isClosed_Icc.preimage hc)
    intro t ht
    have hne : D.bump i (A t) ≠ 0 := fun h =>
      ht (by simp [Design.endBump, A, w] at h ⊢; simp [h])
    exact D.bumpSupport i (subset_closure (s := Function.support (D.bump i)) hne)
  have ha : |(t-date)/w| ≤ 1 := abs_le.mpr (hSub ht)
  rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul] at ha

private theorem chosenShortUnit_pos {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i)
    {N : ℕ} (hN : 0 < N) (i : Fin 6) : 0 < pilotChosenShortUnit κ N i := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hFreq : 0 < frequency N i := by unfold frequency; split <;> positivity
  exact div_pos (Real.rpow_pos_of_pos hn _) (mul_pos (hκ i) hFreq)

private theorem rim_unit_relation {κ : Fin 6 → ℝ} (hκ : ∀ i, 0 < κ i)
    {N : ℕ} (hN : 0 < N) :
    pilotChosenShortUnit κ N 1 = (κ 0 / κ 1) * pilotChosenShortUnit κ N 0 := by
  have hFreq : 0 < (N : ℝ)^(25/24:ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  simp only [pilotChosenShortUnit, frequency]
  norm_num
  field_simp [(hκ 0).ne', (hκ 1).ne', hFreq.ne']

/-- A uniform early schedule for all sufficiently large common constants
and resolutions, with the end of the write before the ready date. -/
theorem exists_pilotChosenSchedule (D : Design) (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (σ : ℕ → ℝ)
    (hσ : σ =o[atTop] (fun N => pilotChosenShortUnit κ N 0)) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ A : PilotChosenSchedule D κ N t₀ C, 3*σ N ≤ A.ready := by
  obtain ⟨C₁, hC₁, hD⟩ := exists_pilotChosenDesignSlack D
  let δ := t₀/32
  have hδ : 0 < δ := by positivity
  let C₀ := max C₁ (1/δ)
  refine ⟨C₀, hC₁.trans_le (le_max_left _ _), fun C hC => ?_⟩
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans hC
  have hCpos := hC₁.trans_le hC1
  have hCδ : 1/C ≤ δ := by
    apply (div_le_iff₀ hCpos).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hC)
  let B := 3 + D.rimX false + D.rimX true * (κ 0 / κ 1)
  have hB : 0 < B := by
    dsimp [B]
    linarith [D.rimXPositive false, mul_pos (D.rimXPositive true) (div_pos (hκ 0) (hκ 1))]
  let W := ∑ i, D.width i
  have hW (i : Fin 6) : D.width i ≤ W :=
    Finset.single_le_sum (fun j _ => (D.widthPositive j).le) (Finset.mem_univ i)
  obtain ⟨Nσ, hNσ⟩ := eventually_atTop.mp (hσ.bound (show (0 : ℝ) < 1/3 by norm_num))
  let nB := ⌈(B+1)/(κ 0*δ)⌉₊
  let nW := ⌈4*W/δ⌉₊
  refine ⟨max (max 1 Nσ) (max nB nW), fun N hN => ?_⟩
  have hN' : 1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNp : 0 < N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN'
  have hn' : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
  have hNσ' : Nσ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNB : nB ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNW : nW ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hWN : 4*W ≤ (N : ℝ)*δ := (div_le_iff₀ hδ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNW))
  have hSmallWidth (i : Fin 6) : D.width i/N ≤ δ/4 := by
    apply (div_le_iff₀ hn').mpr
    linarith [hW i]
  let u := pilotChosenShortUnit κ N 0
  have hu : 0 < u := chosenShortUnit_pos hκ hNp _
  have hf : (N : ℝ) ≤ frequency N 0 := by
    simp only [frequency]
    have h := Real.rpow_le_rpow_of_exponent_le hn (show (1 : ℝ) ≤ 25/24 by norm_num)
    simpa using h
  have hz : gridScale N ≤ 1 := by
    unfold gridScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have huN : u ≤ 1 / (κ 0 * N) := by
    unfold u pilotChosenShortUnit
    exact (div_le_div_of_nonneg_right hz (mul_nonneg (hκ 0).le (hn'.le.trans hf))).trans
      (div_le_div_of_nonneg_left zero_le_one (mul_pos (hκ 0) hn')
        (mul_le_mul_of_nonneg_left hf (hκ 0).le))
  have hBN : B+1 ≤ (κ 0*δ)*(N : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos (hκ 0) hδ)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNB))
  have hBδ : B*u < δ := by
    refine (mul_le_mul_of_nonneg_left huN hB.le).trans_lt ?_
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (mul_pos (hκ 0) hn')).mpr
    linarith only [hBN, show δ*(κ 0*(N : ℝ)) = (κ 0*δ)*(N : ℝ) by ring]
  have huδ : u < δ := by
    have hB1 : 1 ≤ B := by
      dsimp [B]
      linarith [D.rimXPositive false, mul_nonneg (D.rimXPositive true).le
        (div_nonneg (hκ 0).le (hκ 1).le)]
    exact (le_mul_of_one_le_left hu.le hB1).trans_lt hBδ
  have hWrite : 3*σ N ≤ u := by
    have h := hNσ N hNσ'
    change ‖σ N‖ ≤ (1/3 : ℝ)*‖u‖ at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu] at h
    linarith [le_abs_self (σ N)]
  let start (i : Fin 6) :=
    if i.val < 2 then pilotChosenRimStartFactor D κ i * pilotChosenShortUnit κ N i
    else pilotChosenGrazingStart t₀ i
  let stop (i : Fin 6) :=
    if i.val < 2 then start i + pilotChosenRimDuration D N i (κ i * frequency N i)
    else pilotChosenGrazingStop t₀ i
  have hRimCases (i : Fin 6) (hi : i.val < 2) : i = 0 ∨ i = 1 := by
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hStart0 : start 0 = 2*u := by norm_num [start, pilotChosenRimStartFactor, u]
  have hStart1 : start 1 = (3+D.rimX false)*u := by
    simp only [start, pilotChosenRimStartFactor]
    norm_num
    rw [rim_unit_relation hκ hNp]
    field_simp [(hκ 0).ne', (hκ 1).ne']
    ring
  have hDuration (i : Fin 6) : pilotChosenRimDuration D N i (κ i * frequency N i) =
      D.rimX (decide (i ≠ 0)) * pilotChosenShortUnit κ N i := by
    simp [pilotChosenRimDuration, pilotChosenShortUnit, mul_div_assoc]
  have hStop0 : stop 0 = (2+D.rimX false)*u := by
    simp only [stop, hDuration, hStart0]
    norm_num [u]
    ring
  have hStop1 : stop 1 = B*u := by
    simp only [stop, hDuration, hStart1]
    norm_num
    rw [rim_unit_relation hκ hNp]
    dsimp [B]
    ring
  have hRimOrder : stop 0 < start 1 := by
    rw [hStop0, hStart1]
    apply mul_lt_mul_of_pos_right _ hu
    linarith
  have hRimFine (i : Fin 6) (hi : i.val < 2) : start i < stop i := by
    have hd : 0 < pilotChosenRimDuration D N i (κ i * frequency N i) := by
      rw [hDuration]
      exact mul_pos (D.rimXPositive _) (chosenShortUnit_pos hκ hNp _)
    simpa only [stop, ite_eq_left hi] using lt_add_of_pos_right (start i) hd
  have hRimStop (i : Fin 6) (hi : i.val < 2) : stop i < δ := by
    rcases hRimCases i hi with rfl | rfl
    · exact (hRimOrder.trans (hRimFine 1 (by decide))).trans (hStop1.symm ▸ hBδ)
    · rwa [hStop1]
  have hGStart (i : Fin 6) (hi : 2 ≤ i.val) : start i = pilotChosenGrazingStart t₀ i :=
    ite_eq_right (not_lt.mpr hi)
  have hGStop (i : Fin 6) (hi : 2 ≤ i.val) : stop i = pilotChosenGrazingStop t₀ i :=
    ite_eq_right (not_lt.mpr hi)
  have hGStartMin (i : Fin 6) (hi : 2 ≤ i.val) : δ ≤ start i := by
    have hi' : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
    rw [hGStart i hi, pilotChosenGrazingStart]
    exact le_mul_of_one_le_left hδ.le (by linarith)
  have hGStopMax (i : Fin 6) (hi : 2 ≤ i.val) : stop i < 18*δ := by
    have hi' : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
    rw [hGStop i hi, pilotChosenGrazingStop, pilotChosenGrazingStart]
    change (4 * (i.val : ℝ)-7) * δ + 3*δ < 18*δ
    nlinarith [mul_le_mul_of_nonneg_right hi' hδ.le]
  have hGOrder (i j : Fin 6) (hi : 2 ≤ i.val) (hij : i < j) : stop i < start j := by
    have hij' : i.val < j.val := hij
    have hj : 2 ≤ j.val := by omega
    have hj' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    rw [hGStop i hi, hGStart j hj, pilotChosenGrazingStop, pilotChosenGrazingStart,
      pilotChosenGrazingStart]
    nlinarith [mul_le_mul_of_nonneg_right hj' hδ.le]
  have hDateDiff (i : Fin 6) :
      pilotChosenGrazingDate t₀ i true - pilotChosenGrazingDate t₀ i false = δ := by
    simp [pilotChosenGrazingDate, δ]
    ring
  obtain ⟨hx, hw, hDepth, hSine⟩ := hD C hC1
  refine ⟨{
    ready := u
    finish := 18*δ
    start := start
    stop := stop
    ready_eq := rfl
    ready_pos := hu
    finish_pos := by positivity
    finish_lt := by dsimp [δ]; linarith
    ready_lt_start := ?_
    stop_lt_finish := ?_
    forward := ?_
    ordered := ?_
    rimStartFactor_pos := ?_
    rimStart := fun i hi => ite_eq_left hi
    rimStop := fun i hi => ite_eq_left hi
    grazingStart := hGStart
    grazingStop := hGStop
    dateGap := fun i _ => (hDateDiff i).symm ▸ hCδ
    dateInside := ?_
    bumpInside := ?_
    bumpApart := ?_
    constant_pos := hCpos
    rimFactor := hx
    width := hw
    depth := hDepth
    sine := hSine }, hWrite⟩
  · intro i
    by_cases hi : i.val < 2
    · rcases hRimCases i hi with rfl | rfl
      · rw [hStart0]
        linarith
      · rw [hStart1]
        exact lt_mul_of_one_lt_left hu (by linarith [D.rimXPositive false])
    · exact huδ.trans_le (hGStartMin i (by omega))
  · intro i
    by_cases hi : i.val < 2
    · exact (hRimStop i hi).trans (by linarith)
    · exact hGStopMax i (by omega)
  · intro i
    by_cases hi : i.val < 2
    · exact hRimFine i hi
    · rw [hGStart i (by omega), hGStop i (by omega), pilotChosenGrazingStop]
      exact lt_add_of_pos_right _ (by positivity)
  · intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2
      · have hi0 : i = 0 := Fin.ext (by omega)
        have hj1 : j = 1 := Fin.ext (by omega)
        simpa only [hi0, hj1] using hRimOrder
      · exact (hRimStop i hi).trans_le (hGStartMin j (by omega))
    · exact hGOrder i j (by omega) hij
  · intro i hi
    unfold pilotChosenRimStartFactor
    split
    · norm_num
    · exact div_pos (mul_pos (by linarith [D.rimXPositive false]) (hκ 1)) (hκ 0)
  · intro i hi side
    rw [hGStart i hi, hGStop i hi]
    change _ ≤ _ ∧ _ ≤ _
    unfold pilotChosenGrazingDate pilotChosenGrazingStop
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith
  · intro i hi side t ht
    obtain ⟨hl, hu'⟩ := abs_le.mp (bumpDates_radius D hNp i _ ht)
    have hw' : D.width i / N ≤ (t₀/32)/4 := hSmallWidth i
    rw [hGStart i hi, hGStop i hi]
    change _ ≤ t ∧ t ≤ _
    unfold pilotChosenGrazingDate pilotChosenGrazingStop at *
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hu' <;>
      constructor <;> linarith
  · intro i hi
    refine disjoint_left.mpr fun t hl hr => ?_
    have hl' := (abs_le.mp (bumpDates_radius D hNp i _ hl)).2
    have hr' := (abs_le.mp (bumpDates_radius D hNp i _ hr)).1
    linarith [hSmallWidth i, hDateDiff i]

end QG.Scalar.Measurements.Stations
