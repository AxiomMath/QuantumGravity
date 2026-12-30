import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows

/-! An ordinary block following an increase. Sum all large columns before
any lowering, and return small ordinary dyads directly to the ordinary price. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


namespace ShiftRows

variable {c : Constants} {R : ShiftRows c}
  {U : ℝ → ℝ → Unitary completedHilbert completedHilbert}

/-- On a single large dyad, ordinary propagation respects both prices
and misses the low faces. Errors have arbitrary decay in that dyad. -/
def Cross (R : ShiftRows c) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ δ N : ℝ, 0 < δ → 0 < N → ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ},
    |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T → ∀ v i, R.col v i ≠ 0 → r i.2.1 ≤ A →
    let d : ℝ := 2^i.2.2
    (1+L*t^2)*(L*T)^δ ≤ d →
    ∃ z, ShiftCap c (((L*T)^δ*A)^(5/3:ℝ)) z ∧ R.Clear ((L*T)^δ*A) z ∧
      ‖U L t (R.col v i)-z‖ ≤ d^(-N)*‖R.col v i‖

/-- In the large part the possible uncovered component stays in the
ordinary energy enclosure and the next change acts on the entire sum. -/
theorem Cross.split (h : R.Cross U) (ε N : ℝ) (hε : 0 < ε) (hN : 0 < N) :
    ∀ᶠ L : ℝ in atTop, ∀ {t A T : ℝ}, |t| ≤ 1 → 1+L*t^2 ≤ A → 1 ≤ T →
    ∀ v, R.Retained A v →
    ∃ u w z, v = u + w ∧ ‖u‖ ≤ ‖v‖ ∧ ‖w‖ ≤ ‖v‖ ∧ R.Retained A w ∧
      ShiftCap c ((L*T)^ε*A) u ∧ ShiftCap c (((L*T)^ε*A)^(5/3:ℝ)) z ∧
      R.Clear ((L*T)^ε*A) z ∧ ‖z‖ ≤ 2*‖v‖ ∧ ‖U L t w-z‖ ≤ (L*T)^(-N)*‖v‖ := by
  obtain ⟨D,hD,hPrice⟩ := sharp_shift_rows_price c R.hC R.hR
  obtain ⟨B,hB,hSum⟩ := sharp_shift_rows_sum c R.hC R.hR
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  let M := (N+1)/δ
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [h δ (M+2) hδ (by positivity), eventually_ge_atTop B,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop D] with L hRun hBL hDL
  intro t A T ht hA hT v hv
  obtain ⟨I, hI, hv⟩ := hv
  let F := L*T
  let Y := (1+L*t^2)*F^δ
  have hL := hB.trans hBL
  have hl := zero_lt_one.trans_le hL
  have hLF : L ≤ F := le_mul_of_one_le_right hl.le hT
  have hF := hL.trans hLF
  have hf := hl.trans_le hLF
  have hs : 1 ≤ 1+L*t^2 := le_add_of_nonneg_right (by positivity)
  have hY : F^δ ≤ Y := le_mul_of_one_le_left (by positivity) hs
  have hY₁ : 1 ≤ Y := (Real.one_le_rpow hF hδ.le).trans hY
  have hA₀ := zero_le_one.trans (hs.trans hA)
  have hRaise : F^δ*A ≤ F^ε*A :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hF
      (show δ ≤ ε by dsimp [δ]; linarith)) hA₀
  let d (i : ResponseRetainedRow) : ℝ := 2^i.2.2
  let J := I.filter (fun i => d i < Y)
  let K := I.filter (fun i => ¬ d i < Y)
  let u := ∑ i ∈ J, R.col v i
  let w := ∑ i ∈ K, R.col v i
  have hSplit : v = u + w := hv.symm.trans
    (Finset.sum_filter_add_sum_filter_not I (fun i => d i < Y) (R.col v)).symm
  have hu : ‖u‖ ≤ ‖v‖ := (part (R := R) (v := v) (A := A) J
    (fun i hi => hI i (Finset.mem_filter.mp hi).1)).1
  have hw := part (R := R) (v := v) (A := A) K
    (fun i hi => hI i (Finset.mem_filter.mp hi).1)
  have hSmall : ShiftCap c (F^ε*A) u := by
    have hDF : D ≤ F^δ := hDL.trans (Real.rpow_le_rpow hl.le hLF hδ.le)
    apply ShiftCap.sum
    intro i hi
    obtain ⟨hi,hiY⟩ := Finset.mem_filter.mp hi
    have hc : ShiftCap c (D*d i) (R.col v i) :=
      (hPrice R.patch R.top R.order v i (hI i hi).1).2.2.2
    apply hc.mono
    calc
      D*d i ≤ F^δ*Y := mul_le_mul hDF hiY.le (by dsimp [d]; positivity) (by positivity)
      _ ≤ F^δ*(A*F^δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
      _ = F^ε*A := by rw [mul_comm A, ← mul_assoc, ← Real.rpow_add hf, show δ+δ = ε from add_halves ε]
  have hLarge (i : ResponseRetainedRow) (hi : i ∈ K) :
      ∃ z, ShiftCap c ((F^δ*A)^(5/3:ℝ)) z ∧ R.Clear (F^δ*A) z ∧
        ‖U L t (R.col v i)-z‖ ≤ (d i)^(-(M+2))*‖R.col v i‖ := by
    obtain ⟨hj,hYj⟩ := Finset.mem_filter.mp hi
    exact hRun ht hA hT v i (hI i hj).1 (hI i hj).2 (le_of_not_gt hYj)
  choose! z hz using hLarge
  let y := ∑ i ∈ K, z i
  have hCap : ShiftCap c ((F^δ*A)^(5/3:ℝ)) y := ShiftCap.sum fun i hi => (hz i hi).1
  have hClear : R.Clear (F^δ*A) y := Clear.sum fun i hi => (hz i hi).2.1
  have hErr : ‖U L t w-y‖ ≤ F^(-N)*‖v‖ := by
    have hRate : B*Y^(-M) ≤ F^(-N) := by
      calc
        _ ≤ F*(F^δ)^(-M) := mul_le_mul (hBL.trans hLF)
          (Real.rpow_le_rpow_of_nonpos (by positivity) hY (by linarith))
          (by positivity) hf.le
        _ = F^(-N) := by
          rw [← Real.rpow_mul hf.le, mul_comm, ← Real.rpow_add_one hf.ne']
          congr 1
          dsimp [M]
          field_simp
          ring
    calc
      _ = ‖∑ i ∈ K, (U L t (R.col v i)-z i)‖ := by
        dsimp only [w,y]
        rw [map_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ K, ‖U L t (R.col v i)-z i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ K, (d i)^(-(M+2))*‖R.col v i‖ :=
        Finset.sum_le_sum fun i hi => (hz i hi).2.2
      _ ≤ B*Y^(-M)*‖v‖ := hSum R.patch R.top R.order v K hY₁ hM.le
        (fun i hi _ => le_of_not_gt (Finset.mem_filter.mp hi).2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hRate (norm_nonneg _)
  refine ⟨u,w,y,hSplit,hu,hw.1,hw.2,hSmall,hCap.mono
    (Real.rpow_le_rpow (by positivity) hRaise (by norm_num)),hClear.mono hRaise,?_,hErr⟩
  have hError := hErr.trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hF (neg_nonpos.mpr hN.le)))
  calc
    _ ≤ ‖y-U L t w‖+‖U L t w‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖v‖+‖v‖ := by rw [norm_sub_rev, LinearIsometryEquiv.norm_map]; exact add_le_add hError hw.1
    _ = _ := (two_mul _).symm

end ShiftRows

end QG.Scalar.Dynamics.Radiation
