import QG.Scalar.Laboratory.Controls.Stamp
import QG.Witness.SpectralStock

/-! The terminal print uses the complete physical dial instrument. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.Timing QG.Witness

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {P : Pilot ι}

/-- Measurable relabelling retains the whole operation of each dial event,
including its posterior and every outcome that fails the stamp test. -/
def stampInstrument (I : Instrument x.H x.H Unit Values)
    (s : Program) (S : ℝ) (n : ℕ) (tag : ℤ) : Instrument x.H x.H Stamp Stamp where
  event _ U := I.event () (stamp s S n tag (commands s S n) ⁻¹' U)
  total _ := by simpa only [preimage_univ] using I.total ()
  countable _ U hU hd ρ B := by
    let read := stamp s S n tag (commands s S n)
    have hr := stamp_measurable s S n tag (commands s S n)
    rw [preimage_iUnion]
    exact I.countable () (fun i => read ⁻¹' U i) (fun i => (hU i).preimage hr)
      (fun i j hij => Set.disjoint_left.mpr fun a ha hb => Set.disjoint_left.mp (hd hij) ha hb) ρ B
  settings _ _ _ _ := measurable_const

theorem stampInstrument_printedTimes (D : Dials A P) (I : Instrument x.H x.H Unit Values)
    (hI : ∀ U, MeasurableSet U → (I.event () U).pull 1 = D.joint.P U)
    (s : Program) (S : ℝ) (n : ℕ) (tag : ℤ) :
    printedTimes D s S n tag (commands s S n) (stampInstrument I s S n tag) :=
  ⟨stamp_measurable s S n tag _, fun _ hU => hI _ (hU.preimage (stamp_measurable s S n tag _))⟩

theorem measurableSet_onTime_stamp (s : Program) (S δ : ℝ) (n : ℕ) :
    MeasurableSet {r : Stamp | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} := by
  let good (i : Fin (due s S n).length) : Set Stamp :=
    {r | |r.2 i.val - ((due s S n).get i).1| ≤ δ * window S n}
  have hEq :
      {r : Stamp | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} =
        {r : Stamp | r.1 = (due s S n).length} ∩ ⋂ i, good i := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    unfold onTime
    rw [List.forall₂_iff_get]
    simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn]
    constructor
    · rintro ⟨hLen, h⟩
      exact ⟨hLen, fun i => h i (by rw [hLen]; exact i.isLt) i.isLt⟩
    · rintro ⟨hLen, h⟩
      exact ⟨hLen, fun i _ hi => h ⟨i, hi⟩⟩
  rw [hEq]
  refine (measurableSet_singleton _ |>.preimage measurable_fst).inter (MeasurableSet.iInter fun i => ?_)
  exact measurableSet_le (((measurable_pi_apply i.val).comp measurable_snd).sub_const _).abs measurable_const

private theorem terminalClock_offset {s : Program} {S δ : ℝ} {n : ℕ} {tag : ℤ} {y : Values}
    (hS : 0 < S) (hRes : S * resolution n 7 ≤ δ * window S n)
    (hy : passes n y (targetRow S tag (fun _ => 1) (terminal s S n .second)) 1) :
    |S * (y 7 / gain n - 1 / 2) - terminal s S n .second| ≤ δ * window S n := by
  have ht := hy 7
  norm_num [targetRow] at ht
  have hEq : S * (y 7 / gain n - 1 / 2) - terminal s S n .second =
      S * (y 7 / gain n - (terminal s S n .second / S + 1/2)) := by
    field_simp [hS.ne']
    ring
  rw [hEq, abs_mul, abs_of_pos hS]
  exact (mul_le_mul_of_nonneg_left ht hS.le).trans hRes

/-- The terminal confidence set pushes to the complete chronological stamp
law. The result uses the actual input state and all measurable print events. -/
theorem stampInstrument_onTime (D : Dials A P) (I : Instrument x.H x.H Unit Values)
    (hI : ∀ U, MeasurableSet U → (I.event () U).pull 1 = D.joint.P U)
    (s : Program) {S δ : ℝ} {n : ℕ} (tag : ℤ) (ρ : State x.H)
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hCover : covers D ρ n (targetRow S tag (fun _ => 1) (terminal s S n .second)) δ) :
    ∃ ν, Prints (stampInstrument I s S n tag) 0 ρ ν ∧
      ν.real {r | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1 - δ := by
  let read := stamp s S n tag (commands s S n)
  let μ := stateLaw ρ D.joint
  let ν := μ.map read
  let ok := {r : Stamp | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)}
  let pass := {y : Values | passes n y (targetRow S tag (fun _ => 1) (terminal s S n .second)) 1}
  have hr : Measurable read := stamp_measurable s S n tag _
  have hPass : MeasurableSet pass := measurableSet_passes n _ 1
  have hOk : MeasurableSet ok := measurableSet_onTime_stamp s S δ n
  have hMap (U : Set Stamp) (hU : MeasurableSet U) : ν.real U = μ.real (read ⁻¹' U) := by
    rw [measureReal_def, Measure.map_apply hr hU, measureReal_def]
  refine ⟨ν, ⟨⟨by rw [show ν = μ.map read by rfl, Measure.map_apply hr .univ, preimage_univ, measure_univ]⟩,
    fun U hU => ?_⟩, ?_⟩
  · rw [hMap U hU]
    change μ.real (read ⁻¹' U) = (ρ.read ((I.event () (read ⁻¹' U)).pull 1)).re
    rw [hI _ (hU.preimage hr), readProjection _ _ (hU.preimage hr), Complex.ofReal_re]
  · have hp : pass ⊆ read ⁻¹' ok := by
      intro y hy
      exact onTime_stamp s hS hn hdiv hδ₁ hy (terminalClock_offset hS hRes hy)
    have hProb : probability ρ (D.joint.P pass) = μ.real pass := by
      rw [probability, readProjection _ _ hPass, Complex.ofReal_re]
    have hb : (δ / ((n : ℝ) + 1)^8)^2 ≤ δ := by
      have h₁ : 1 ≤ ((n : ℝ) + 1)^8 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h₂ := div_le_self hδ₀ h₁
      exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans (by nlinarith)
    rw [hMap ok hOk]
    have hCov : 1 - probability ρ (D.joint.P pass) ≤ (δ / ((n : ℝ) + 1)^8)^2 := hCover
    rw [hProb] at hCov
    exact (show 1 - δ ≤ μ.real pass from by linarith).trans (measureReal_mono hp)

/-- The controller diagonal supplies the clock resolution needed for the
full stamp window as soon as its stage is at least one. -/
theorem staged_clock_resolution {S : ℝ} (hS : 0 < S) {k : ℕ} (hk : 1 ≤ k) :
    S * resolution (4 * (k+1)) 7 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * window S (4 * (k+1)) := by
  let N : ℝ := (k : ℝ) + 1
  have hN : 2 ≤ N := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [N]
    linarith
  have hNpos : 0 < N := by linarith
  have hCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 3
  norm_num at hCube
  have hCast : ((4 * (k+1) : ℕ) : ℝ) = 4 * N := by push_cast; rfl
  rw [show resolution (4 * (k+1)) 7 = ((4 * (k+1) : ℕ) : ℝ) ^ (-5 : ℤ) by
    norm_num [resolution]]
  unfold window cell link
  rw [hCast, show ((k + 1 : ℕ) : ℝ) = N by push_cast; rfl]
  change S * (4 * N) ^ (-5 : ℤ) ≤ N⁻¹ * (S / (4 * N) / 10 / 100)
  rw [zpow_neg, ← div_eq_mul_inv]
  have hr : N⁻¹ * (S / (4 * N) / 10 / 100) = S / (4000 * N ^ 2) := by
    field_simp [hNpos.ne']
    norm_num
  rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hS.le
  calc
    4000 * N ^ 2 ≤ 8192 * N ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = 1024 * 8 * N ^ 2 := by ring
    _ ≤ 1024 * N ^ 3 * N ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCube (by norm_num)) (sq_nonneg _)
    _ = (4*N)^5 := by ring

end QG.Scalar.Laboratory
