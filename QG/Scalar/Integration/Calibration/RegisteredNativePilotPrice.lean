import QG.Scalar.Measurements.Survey.Apparatus.NativePilotMoments

/-! Conditional physical energy and switch bounds from the aggregate pilot price. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.NativePilotGrant (sectorStock sector_reduced)
open private pullOp_eq_oneKraus oneKraus_comp_mul from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

namespace QG.Scalar.Integration

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C} {i : Fin 6} {r : Record}
  {ρ stock : State x.H}

private theorem pilot_projection_nonneg (s : Record) (j : Fin (T.arms i s).P) (t : ℝ)
    {D : Set ℝ} (hD : MeasurableSet D) :
    0 ≤ (ρ.read (pilotPowerPrefix T i s j t (x.D.energy.P D))).re := by
  unfold pilotPowerPrefix
  rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
  refine (Complex.hasSum_re (sandwichSum ρ _ _)).nonneg fun n => ?_
  have h (v : x.H.E) : 0 ≤ (⟪v, x.D.energy.P D v⟫_ℂ).re := by
    change 0 ≤ (⟪v, (fromSpectral x.D.energy).P D v⟫_ℂ).re
    rw [← (fromSpectral x.D.energy).self hD]
    exact inner_self_nonneg (𝕜 := ℂ) (x := (fromSpectral x.D.energy).P D v)
  exact h _

/-- The positive measure of one conditional phase mixture is dominated
by the aggregate price measure after restoring its prefix probability. -/
private theorem pilot_weighted_mean_at_fraction {base : ℝ} (price : PilotPrice T ρ base)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let t := L * ((1 - u) * (T.arms i r).start + u * (T.arms i r).stop)
    ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r) *
      (∑ j, ENNReal.ofReal ((T.arms i r).weights j ^ 2) *
        (sectorStock T i r stock j t).mean x.D.energy) ≤
      ENNReal.ofReal (base + C * c.hbar * (N : ℝ) ^ 4 / (L * b)) := by
  let t (s : Record) := L * ((1 - u) * (T.arms i s).start + u * (T.arms i s).stop)
  let p := PilotAdmission.prefixWeight T ρ i r
  let weight (s : Record) (j : Fin (T.arms i s).P) := (T.arms i s).weights j ^ 2
  let y (j : Fin (T.arms i r).P) := sectorStock T i r stock j (t r)
  let ν : Measure ℝ := ∑ j, ENNReal.ofReal (weight r j) • stateLaw (y j) x.D.energy
  obtain ⟨σ, hσ, hread⟩ := (price.2.2 i u hu).2
  have hMeasure : ENNReal.ofReal p • ν ≤ stateLaw σ x.D.energy := by
    refine Measure.le_iff.mpr fun D hD => ?_
    let B := x.D.energy.P D
    let raw (s : Record) (j : Fin (T.arms i s).P) := (ρ.read (pilotPowerPrefix T i s j (t s) B)).re
    have hRaw (s j) : 0 ≤ raw s j := pilot_projection_nonneg s j (t s) hD
    have hSingle : (∑ j, weight r j * raw r j) ≤ (stateLaw σ x.D.energy).real D := by
      have h := congrArg Complex.re (hread B)
      rw [show σ.read B = ((stateLaw σ x.D.energy).real D : ℂ) from readProjection σ x.D.energy hD] at h
      simp only [Complex.ofReal_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h
      rw [h]
      change (∑ j, weight r j * raw r j) ≤
        ∑ s ∈ T.records.image (fun s => prefixRecord s i), ∑ j, weight s j * raw s j
      refine Finset.single_le_sum (f := fun s => ∑ j, weight s j * raw s j) (fun s _ => ?_) hr
      exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hRaw s j)
    have hRow (j : Fin (T.arms i r).P) :
        raw r j = p * (stateLaw (y j) x.D.energy).real D := by
      change (ρ.read (oneKraus (T.prior r i) (PilotAdmission.sectorPrefix T i r j (t r) B))).re = _
      rw [reached.2, ← sector_reduced (T := T) (i := i) (r := r) stock j (t r) B]
      change (p • (y j).read B).re = _
      rw [show (y j).read B =
        ((stateLaw (y j) x.D.energy).real D : ℂ) from readProjection (y j) x.D.energy hD]
      simp [p, Complex.real_smul, Complex.mul_re]
    have hWeighted : p * (∑ j, weight r j * (stateLaw (y j) x.D.energy).real D) ≤
        (stateLaw σ x.D.energy).real D := by
      rw [Finset.mul_sum]
      refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans hSingle
      rw [hRow]
      ring
    have hWeightNonneg (j : Fin (T.arms i r).P) : 0 ≤ weight r j := sq_nonneg _
    calc
      (ENNReal.ofReal p • ν) D =
          ENNReal.ofReal (p * ∑ j, weight r j * (stateLaw (y j) x.D.energy).real D) := by
        have hProduct (j : Fin (T.arms i r).P) :
            0 ≤ weight r j * (stateLaw (y j) x.D.energy).real D :=
          mul_nonneg (hWeightNonneg j) ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_mul reached.1.le,
          ENNReal.ofReal_sum_of_nonneg (fun j _ => hProduct j)]
        simp only [ν, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ENNReal.ofReal_mul (hWeightNonneg j), ofReal_measureReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((stateLaw σ x.D.energy).real D) := ENNReal.ofReal_le_ofReal hWeighted
      _ = stateLaw σ x.D.energy D := ofReal_measureReal (measure_ne_top _ _)
  have hIntegral := lintegral_mono' hMeasure (le_rfl : (fun z : ℝ => ENNReal.ofReal z) ≤ _)
  simp only [ν, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, ← trueMean] at hIntegral
  exact hIntegral.trans hσ.1

private theorem pilot_fraction_of_stop (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, t = L * ((1 - u) * (T.arms i r).start + u * (T.arms i r).stop) := by
  let a := T.arms i r
  let u := (t - L * a.start) / (L * (a.stop - a.start))
  have hd : 0 < L * (a.stop - a.start) := mul_pos hL (sub_pos.mpr a.forward)
  have hu₁ : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have hu₂ : u ≤ 1 := (div_le_one hd).mpr (by rw [mul_sub]; exact sub_le_sub_right ht.2 _)
  refine ⟨u, ⟨hu₁, hu₂⟩, ?_⟩
  calc
    t = L * a.start + u * (L * (a.stop - a.start)) := by
      rw [show u * (L * (a.stop - a.start)) = t - L * a.start from div_mul_cancel₀ _ hd.ne']
      ring
    _ = _ := by ring

/-- At every physical stop, the full weighted conditional free mean
costs the aggregate price divided only by the reached prefix probability. -/
theorem pilot_weighted_mean_at_stop {base : ℝ} (price : PilotPrice T ρ base) (hL : 0 < L)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {t : ℝ}
    (ht : t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    (∑ j, (T.arms i r).weights j ^ 2 * stateMean (sectorStock T i r stock j t) x.D.energy) ≤
      (base + C * c.hbar * (N : ℝ) ^ 4 / (L * b)) / PilotAdmission.prefixWeight T ρ i r := by
  let a := T.arms i r
  obtain ⟨u, hu, hDate⟩ := pilot_fraction_of_stop hL ht
  have hMass := pilot_weighted_mean_at_fraction price hr reached hu
  dsimp only at hMass
  rw [← hDate] at hMass
  have hFinite (j : Fin a.P) :
      ENNReal.ofReal (a.weights j ^ 2) * (sectorStock T i r stock j t).mean x.D.energy ≠ ⊤ := by
    by_cases hj : a.weights j = 0
    · simp [hj]
    · have h := sector_mean_bound_at_stop price hL hr reached hj ht
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.1)
  have hNonneg := ((price.2.2 i u hu).2.choose_spec.1).2
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal reached.1.le,
    ENNReal.toReal_sum (fun j _ => hFinite j), ENNReal.toReal_ofReal hNonneg] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (le_div_iff₀ reached.1).mpr (by rw [mul_comm]; exact h)

/-- Positivity of every actual arm drive lets the aggregate price
control the weighted conditional drive on one reached prefix. -/
theorem pilot_weighted_drive_at_stop {base : ℝ} (price : PilotPrice T ρ base) (hL : 0 < L)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {t : ℝ}
    (ht : t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    (∑ j, (T.arms i r).weights j ^ 2 *
      ((sectorStock T i r stock j t).read (pilotDrive T i r j t)).re) ≤
        (C * c.hbar * (N : ℝ) ^ 4 / (L * b)) / PilotAdmission.prefixWeight T ρ i r := by
  obtain ⟨u, hu, hDate⟩ := pilot_fraction_of_stop hL ht
  let τ (s : Record) := L * ((1 - u) * (T.arms i s).start + u * (T.arms i s).stop)
  let p := PilotAdmission.prefixWeight T ρ i r
  let raw (s : Record) (j : Fin (T.arms i s).P) :=
    (ρ.read (pilotPowerPrefix T i s j (τ s) (pilotDrive T i s j (τ s)))).re
  have hRaw (s j) : 0 ≤ raw s j := by
    have hDiagonal (v : x.H.E) : 0 ≤ (⟪v, pilotDrive T i s j (τ s) v⟫_ℂ).re := by
      by_cases hAuth : T.authorized i s
      · rw [pilotDrive, ite_eq_left hAuth]
        exact ((T.arms i s).force j (τ s)).2 v
      · simp only [pilotDrive, ite_eq_right hAuth, Pi.zero_apply,
          zero_apply, inner_zero_right, Complex.zero_re, le_refl]
    unfold raw pilotPowerPrefix
    rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
    exact (Complex.hasSum_re (sandwichSum ρ _ _)).nonneg fun n => hDiagonal _
  have hAggregate := (price.2.2 i u hu).1
  change (∑ s ∈ T.records.image (fun s => prefixRecord s i),
    ∑ j, (T.arms i s).weights j ^ 2 * raw s j) ≤ _ at hAggregate
  have hBound := (Finset.single_le_sum
    (f := fun s => ∑ j, (T.arms i s).weights j ^ 2 * raw s j)
    (fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hRaw s j)) hr).trans hAggregate
  have hRow (j : Fin (T.arms i r).P) :
      raw r j = p * ((sectorStock T i r stock j t).read (pilotDrive T i r j t)).re := by
    change (ρ.read (oneKraus (T.prior r i)
      (PilotAdmission.sectorPrefix T i r j (τ r) (pilotDrive T i r j (τ r))))).re = _
    change t = τ r at hDate
    rw [← hDate, reached.2, ← sector_reduced (T := T) (i := i) (r := r) stock j t]
    simp [p, Complex.real_smul, Complex.mul_re]
  apply (le_div_iff₀ reached.1).mpr
  rw [mul_comm, Finset.mul_sum]
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans hBound
  rw [hRow]
  ring

/-- The aggregate energy and drive prices give a single conditional
peak bound on the original reached arm at every physical stop. -/
theorem pilot_weighted_charge_at_stop {base : ℝ} (price : PilotPrice T ρ base) (hL : 0 < L)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {t : ℝ}
    (ht : t ∈ Set.Icc (L * (T.arms i r).start) (L * (T.arms i r).stop)) :
    let B := C * c.hbar * (N : ℝ) ^ 4 / (L * b)
    (∑ j, (T.arms i r).weights j ^ 2 *
        (stateMean (sectorStock T i r stock j t) x.D.energy +
          ((sectorStock T i r stock j t).read (pilotDrive T i r j t)).re)) ≤
      (base + B + B) / PilotAdmission.prefixWeight T ρ i r := by
  simpa only [mul_add, Finset.sum_add_distrib, add_div] using
    add_le_add (pilot_weighted_mean_at_stop price hL hr reached ht)
      (pilot_weighted_drive_at_stop price hL hr reached ht)

end QG.Scalar.Integration
