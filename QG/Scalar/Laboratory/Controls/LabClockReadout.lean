import QG.Scalar.Laboratory.Controls.Stamp
import QG.Canonical.Timing
import QG.Witness.SpectralStock

/-! Joint printed confidence on the original individual clock readings
and the two adjacent bins at the physical date. -/

noncomputable section

open MeasureTheory Set
open scoped Int

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L : Pilot ι}

/-- Any coordinate event containing the joint pass has at least its
probability on the actual reached state. -/
theorem labDials_coordinate_probability (D : Dials A L) (ρ : State x.H)
    (n : ℕ) (z : Values) (δ : ℝ) (i : Fin 10) {U : Set ℝ} (hU : MeasurableSet U)
    (hPass : ∀ y, passes n y z 1 → y i ∈ U) (hCover : covers D ρ n z δ) :
    1 - (δ / ((n : ℝ) + 1)^8)^2 ≤ probability ρ ((w.Φ (A.q (L i))).P U) := by
  have hU' : MeasurableSet {y : Values | y i ∈ U} := hU.preimage (measurable_pi_apply i)
  have hGood := measurableSet_passes n z 1
  have hSub : {y | passes n y z 1} ⊆ {y : Values | y i ∈ U} := fun y hy => hPass y hy
  unfold covers probability at hCover
  rw [readProjection _ _ hGood, Complex.ofReal_re] at hCover
  unfold probability
  rw [← D.read i U hU, readProjection _ _ hU', Complex.ofReal_re]
  exact (by linarith : 1 - (δ / ((n : ℝ) + 1)^8)^2 ≤
    (stateLaw ρ D.joint).real {y | passes n y z 1}).trans (measureReal_mono hSub)

private theorem labClock_floor_sub_le_one {u v : ℝ} (h : |u - v| ≤ 1) :
    |⌊u⌋ - ⌊v⌋| ≤ (1 : ℤ) := by
  have h₁ : u ≤ v + 1 := by linarith [(abs_le.mp h).2]
  have h₂ : v ≤ u + 1 := by linarith [(abs_le.mp h).1]
  have h₁' := Int.floor_mono h₁
  have h₂' := Int.floor_mono h₂
  rw [Int.floor_add_one] at h₁' h₂'
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The joint clock row controls the exact integer-bin read on the
installed time axis, at the original normalized observation date. -/
theorem labDials_bins_probability (D : Dials A L) (ρ : State x.H)
    {n : ℕ} (hn : 0 < n) (S t δ : ℝ) (tag : ℤ) (s : ℝ → ℝ)
    (hCover : covers D ρ n (targetRow S tag s t) δ) :
    let b := fun u : ℝ => ⌊(n : ℝ)^4 * u⌋
    1 - (δ / ((n : ℝ) + 1)^8)^2 ≤ probability ρ
      ((w.Φ (A.q (L 7))).P {q | |b (q / gain n - 1/2) - b (t/S)| ≤ 1}) := by
  let b := fun u : ℝ => ⌊(n : ℝ)^4 * u⌋
  let U := {q : ℝ | |b (q / gain n - 1/2) - b (t/S)| ≤ 1}
  have hU : MeasurableSet U := by
    have hMap : Measurable (fun q : ℝ => b (q / gain n - 1/2)) := by
      exact Int.measurable_floor.comp (by fun_prop)
    exact (Set.to_countable {k : ℤ | |k - b (t/S)| ≤ 1}).measurableSet.preimage hMap
  refine labDials_coordinate_probability D ρ n _ δ 7 hU (fun y hy => ?_) hCover
  change |b (y 7 / gain n - 1/2) - b (t/S)| ≤ 1
  apply labClock_floor_sub_le_one
  have nh : (0 : ℝ) < n := by exact_mod_cast hn
  have nh1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb := hy 7
  norm_num [targetRow, resolution] at hb
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg nh.le _),
    show y 7 / gain n - 1/2 - t/S = y 7 / gain n - (t/S + 1/2) by ring]
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg nh.le _)).trans
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos nh _), one_mul]
  exact pow_le_pow_right₀ nh1 (by norm_num)

variable [Fintype ι]

/-- The ten required marginal reads in the laboratory cost clause follow
from the joint pass on the same source dials and physical stock. -/
theorem labClockRead_of_covers (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ)
    (t δ : ℝ) (ρ : State x.H) (D : Dials T.modes (T.pilot s))
    (hCover : covers D ρ n (targetRow S (T.label s) (T.switch s) t) δ)
    (hδ : (δ / ((n : ℝ) + 1)^8)^2 ≤ (n : ℝ)⁻¹) :
    clockRead T s S n t ρ := by
  intro i
  let z := targetRow S (T.label s) (T.switch s) t
  let U := {q : ℝ | |q / gain n - z i| ≤ resolution n i}
  have hU : MeasurableSet U := measurableSet_le
    (((measurable_id.div_const _).sub_const _).abs) measurable_const
  have h := labDials_coordinate_probability D ρ n z δ i hU (fun y hy => by
    simpa only [U, Set.mem_ofPred_eq, one_mul] using hy i) hCover
  exact (by linarith : 1 - (n : ℝ)⁻¹ ≤ 1 - (δ / ((n : ℝ) + 1)^8)^2).trans h

end QG.Scalar.Laboratory
