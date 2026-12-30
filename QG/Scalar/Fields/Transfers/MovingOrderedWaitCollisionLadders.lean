import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

/-! The collision energy shell pays the original divided soft ladders
on both orientations of every annular count row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich
open private trialSoftRegion_energy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

variable {c : Constants} {M : UpperMesh}
variable (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)

/-- Any list of legs at dimensionless energy at least `L/r` on the
physical upper dyad has at most `(2a/L)r²` entries. -/
theorem movingOrderedWait_collision_activeCount {L : ℝ} (hL : 0 < L)
    {n : ℕ} {k : Shell n} (hk : k ∈ movingOrderedWait_collisionRegion d F a start i n)
    (I : Finset (Fin n)) (hI : ∀ j ∈ I, L / scale i ≤ c.hbar / c.mass * ‖k j‖) :
    (I.card : ℝ) ≤ (2*a/L) * (scale i)^2 := by
  let r := scale i
  let E := fun j : Fin n => c.hbar / c.mass * ‖k j‖
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hr : 0 < r := by dsimp [r, scale]; positivity
  have hF := (trialSoftRegion_energy hk.1).2
  have hF' : (freeTotal c.hbar k).1 ≤ 2 * (c.mass*a) * r := by
    change (freeTotal c.hbar k).1 ≤ _ at hF
    exact hF
  have he : (freeTotal c.hbar k).1 = c.mass * ∑ j, E j := by
    rw [freeTotal_time, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change c.hbar * ‖k j‖ = c.mass * (c.hbar/c.mass * ‖k j‖)
    field_simp
  have hsum : ∑ j, E j ≤ 4*(a/2)*r := by
    rw [he] at hF'
    exact (mul_le_mul_iff_of_pos_left hm).mp (hF'.trans_eq (by ring))
  refine (trialActiveCount_le I E (fun j => mul_nonneg (div_nonneg c.quantum.le hm.le) (norm_nonneg _)) hr hL hI hsum).trans_eq ?_
  dsimp [r]
  ring

variable {V : Set Space3} (hV : MeasurableSet V)

/-- An annular count slice above the energy-derived cap is absent after
the actual exterior collision restriction, regardless of its complement
occupation. -/
theorem movingOrderedWait_collision_annularProjection_zero {L : ℝ} (hL : 0 < L)
    (hAnn : ∀ k ∈ V, L / scale i ≤ c.hbar / c.mass * ‖k‖)
    {p : ℕ} (hp : (2*a/L) * (scale i)^2 < p) (q : ℕ) :
    (trialAnnularProjection x.F hV p q).comp
      (movingOrderedWait_collisionProjection x d F a start i) = 0 := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  apply ContinuousLinearMap.ext
  intro v
  change trialAnnularProjection x.F hV p q (P v) = 0
  apply wave_extensionality x.F
  intro n
  have hz : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa only [fockCoordinates, zero_smul] using (fockCoordinates x.F).wave_smul n (0 : ℂ) v
  filter_upwards [trialAnnularProjection_wave x.F hV p q n (P v),
    movingOrderedWait_collisionProjection_wave x d F a start i n v, hz] with k h₁ h₂ h₃
  rw [h₁, h₃]
  by_cases hq : k ∈ trialAnnularSectorEvent V p q n
  · rw [indicator_of_mem hq, h₂]
    by_contra! h
    have hk : k ∈ movingOrderedWait_collisionRegion d F a start i n := by
      by_contra hnot
      exact h (ite_eq_right hnot)
    have hCount := movingOrderedWait_collision_activeCount d F a start i hL hk
      (trialActiveLegs V k) (fun j hj => hAnn (k j) (Finset.mem_filter.mp hj).2)
    have he : (trialActiveLegs V k).card = p := hq.2
    exact (not_le_of_gt hp) (he ▸ hCount)
  · exact indicator_of_notMem hq _

/-- A normalized labelled soft row discarded by the count cap is already
zero on either physical exterior column. Thus the active cap used in
the bounded annular sum changes no row of the two-sided collision. -/
theorem movingOrderedWait_collision_annularCutSlice {L : ℝ} (hL : 0 < L)
    (hAnn : ∀ k ∈ V, L / scale i ≤ c.hbar / c.mass * ‖k‖)
    (o e : ℕ) (T : TrialAnnularRowFamily V o e) (z : ℕ × ℕ) :
    (trialAnnularCutSlice x.F hV o e (2*a/L) (scale i) T z).comp
        (movingOrderedWait_collisionProjection x d F a start i) =
      (trialAnnularFockSlice x.F hV o e z.1 z.2 (scale i) (T z.1 z.2)).comp
        (movingOrderedWait_collisionProjection x d F a start i) := by
  let P := movingOrderedWait_collisionProjection x d F a start i
  let I := trialAnnularFockLabelledInput x.F hV (z.1+e) z.2
  by_cases hz : (z.1 : ℝ) ≤ (2*a/L)*(scale i)^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
  have hp : (2*a/L)*(scale i)^2 < ((z.1+e : ℕ) : ℝ) :=
    (lt_of_not_ge hz).trans_le (by exact_mod_cast Nat.le_add_right z.1 e)
  have hP := movingOrderedWait_collision_annularProjection_zero x d F a start i hV hL hAnn hp z.2
  have hI (v : x.H.E) : I (P v) = 0 := by
    have he := trialAnnularFockLabelledInput_activeCount x.F hV (z.1+e) z.2 (P v)
    change I ((trialActiveCountSpectrum x.F hV).P {z.1+e} (P v)) = I (P v) at he
    have hn := trialAnnularFockLabelledInput_number x.F hV (z.1+e) z.2
      ((trialActiveCountSpectrum x.F hV).P {z.1+e} (P v))
    change I (x.F.number.P {((z.1+e+z.2 : ℕ) : ℝ)}
      ((trialActiveCountSpectrum x.F hV).P {z.1+e} (P v))) = _ at hn
    rw [← he, ← hn]
    change I ((trialAnnularProjection x.F hV (z.1+e) z.2).comp P v) = 0
    rw [hP, zero_apply, map_zero]
  apply ContinuousLinearMap.ext
  intro v
  simp only [trialAnnularCutSlice, ite_eq_right hz, ContinuousLinearMap.comp_apply,
    zero_apply, trialAnnularFockSlice, smul_apply]
  change 0 = (trialDividedLadderFactor (scale i) o e z.1 : ℂ) •
    (trialAnnularFockLabelledInput x.F hV (z.1+o) z.2).adjoint (T z.1 z.2 (I (P v)))
  rw [hI, map_zero, map_zero, smul_zero]

/-- The energy-derived soft-count cap leaves the literal row series
unchanged inside the exterior taper and gives a common norm bound. -/
theorem movingOrderedWait_collision_annularSeries {L D C : ℝ} (hL : 0 < L)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hAnn : ∀ k ∈ V, L / scale i ≤ c.hbar / c.mass * ‖k‖)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχC : ∀ k, |χ k| ≤ C)
    (o e : ℕ) (T : TrialAnnularRowFamily V o e) (hT : ∀ s q, ‖T s q‖ ≤ D) :
    let hR : 1 ≤ scale i := by unfold scale; exact one_le_pow₀ (by norm_num)
    let hB : 0 ≤ 2*a/L := div_nonneg (mul_nonneg (by norm_num) ha) hL.le
    let U := trialAnnularSeries x.F hV o e hR hB hD T hT
    let B := movingOrderedWait_collisionSandwich x d F a start i χ U
    ‖B‖ ≤ C^2 * trialAnnularRowPrice (2*a/L) o e D ∧
      ∀ v, HasSum (fun z : ℕ × ℕ =>
        movingOrderedWait_collisionSandwich x d F a start i χ
          (trialAnnularFockSlice x.F hV o e z.1 z.2 (scale i) (T z.1 z.2)) v) (B v) := by
  intro hR hB U B
  refine ⟨(movingOrderedWait_collisionSandwich_norm x d F a start i hχ hC hχC U).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (trialAnnularSeries_norm_le x.F hV o e hR hB hD T hT) (sq_nonneg C)
  intro v
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun k => (χ (k / scale i) : ℂ))
  have hComm : Commute P W := movingOrderedWait_collisionProjection_commutes x d F a start i
    (collisionTaper_borel i hχ hχC)
  have hs := (P*W).hasSum (trialAnnularSeries_hasSum x.F hV o e hR hB hD T hT ((W*P) v))
  refine hs.congr_fun fun z => ?_
  have he := DFunLike.congr_fun
    (movingOrderedWait_collision_annularCutSlice x d F a start i hV hL hAnn o e T z) (W v)
  have he' : P (W v) = (W*P) v := DFunLike.congr_fun hComm.eq v
  change trialAnnularCutSlice x.F hV o e (2*a/L) (scale i) T z (P (W v)) =
    trialAnnularFockSlice x.F hV o e z.1 z.2 (scale i) (T z.1 z.2) (P (W v)) at he
  rw [he'] at he
  exact congrArg (P*W : Op x.H) he.symm

end QG.Scalar.Fields
