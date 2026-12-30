import QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot
import QG.Scalar.Laboratory.Communication.Offers.DatedRows
import QG.Scalar.Laboratory.Controls.LabAngleFailure
import QG.Scalar.Laboratory.Controls.LabOpeningError

/-! Ordinary opening rows on exactly centered, displaced pilot-vacant columns. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing

set_option autoImplicit false

private theorem bounded_norm_le_miss {H : Hilbert} (M : Spectral H Values)
    {G : Set Values} (hG : MeasurableSet G) {f : Values → ℂ} (hf : IsBoundedBorel f)
    (hOne : ∀ u, ‖f u‖ ≤ 1) (hZero : ∀ u ∈ G, f u = 0) (v : H.E) :
    ‖M.bounded f v‖ ≤ ‖M.P Gᶜ v‖ := by
  have hProd : f * ind Gᶜ = f := by
    funext u
    by_cases hu : u ∈ G
    · simp [hZero u hu]
    · simp [ind, hu]
  have hEval : M.bounded f (M.P Gᶜ v) = M.bounded f v := by
    rw [← boundedInd M hG.compl, boundedMul M hf (indBB hG.compl), hProd]
  rw [← hEval, ← one_mul ‖M.P Gᶜ v‖]
  exact (M.bounded f).le_of_opNorm_le (boundedNorm M hf zero_le_one hOne) _

private theorem opening_symbols_le_miss {H : Hilbert} (M : Spectral H Values)
    (α : Values → ℝ) (hα : Measurable α) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ)
    (hDec : ∀ u, α u ∈ Icc 0 (Real.pi / 2) ∧
      (passes n u (targetRow S tag (fun _ => 1) t) 1 → α u = Real.pi / 2) ∧
      (¬passes n u (targetRow S tag (fun _ => 1) t) 2 → α u = 0))
    (enabled : Bool) (v : H.E) :
    let G := {u | passes n u (targetRow S tag (fun _ => if enabled then 1 else 0) t) 1}
    let P := M.bounded (fun u => (Real.sin (α u) : ℂ))
    let Q := M.bounded (fun u => (Real.cos (α u) : ℂ))
    ‖P v - (if enabled then v else 0)‖ ≤ ‖M.P Gᶜ v‖ ∧
      ‖Q v - (if enabled then 0 else v)‖ ≤ ‖M.P Gᶜ v‖ := by
  dsimp only
  have hRes := QG.Scalar.Laboratory.labOpening_angle_residual_sq_le M α hα (fun u => (hDec u).1) v
  cases enabled with
  | false =>
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    have hOne (u : Values) : ‖(Real.sin (α u) : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (α u)
    have hf : IsBoundedBorel (fun u => (Real.sin (α u) : ℂ)) :=
      ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_sin.comp hα), 1, hOne⟩
    have hZero (u : Values) (hu : passes n u (targetRow S tag (fun _ => 0) t) 1) :
        (Real.sin (α u) : ℂ) = 0 := by
      rw [(hDec u).2.2 (disabledPilot n S t tag u hu), Real.sin_zero, Complex.ofReal_zero]
    have h := bounded_norm_le_miss M (QG.Scalar.Laboratory.measurableSet_passes n _ 1) hf hOne hZero v
    exact ⟨h, (le_of_sq_le_sq hRes.2 (norm_nonneg _)).trans h⟩
  | true =>
    simp only [ite_true, sub_zero]
    have hOne (u : Values) : ‖(Real.cos (α u) : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (α u)
    have hf : IsBoundedBorel (fun u => (Real.cos (α u) : ℂ)) :=
      ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_cos.comp hα), 1, hOne⟩
    have hZero (u : Values) (hu : passes n u (targetRow S tag (fun _ => 1) t) 1) :
        (Real.cos (α u) : ℂ) = 0 := by
      rw [(hDec u).2.1 hu, Real.cos_pi_div_two, Complex.ofReal_zero]
    have h := bounded_norm_le_miss M (QG.Scalar.Laboratory.measurableSet_passes n _ 1) hf hOne hZero v
    exact ⟨(le_of_sq_le_sq hRes.1 (norm_nonneg _)).trans h, h⟩

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {L₀ : Pilot ι} {D : Ordinary A}
  {n : ℕ} {S t : ℝ} {tag : ℤ} {y : Means ι} {v : x.H.E}

private theorem dated_opening_branches_le (D : Ordinary A) (M : Spectral x.H Values)
    (hM : ∀ i U, MeasurableSet U →
      M.P {u | u i ∈ U} = (w.freeΦ (A.q (L₀ i))).P U)
    (write : Iso x.H x.H) (α : Values → ℝ) (hα : Measurable α)
    (hDec : ∀ u, α u ∈ Icc 0 (Real.pi / 2) ∧
      (passes n u (targetRow S tag (fun _ => 1) t) 1 → α u = Real.pi / 2) ∧
      (¬passes n u (targetRow S tag (fun _ => 1) t) 2 → α u = 0))
    (hn : 2 ≤ n) (enabled : Bool)
    (hCenter : ∀ i : Fin 10, y (L₀ i) t =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) :
    let u := x.F.D (datedPilotLabel A y t) v
    ‖write (M.bounded (fun a => (Real.sin (α a) : ℂ)) u) -
      (if enabled then write u else 0)‖ ≤ Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ ∧
    ‖M.bounded (fun a => (Real.cos (α a) : ℂ)) u -
      (if enabled then 0 else u)‖ ≤ Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ := by
  let u := x.F.D (datedPilotLabel A y t) v
  have hTail := datedPilot_ordinary_tail D M hM y t hn _ hCenter hv
  have hCoeff : 0 ≤ (90 / (n : ℝ)^28) := by positivity
  have hMiss : ‖M.P {a | passes n a
      (targetRow S tag (fun _ => if enabled then 1 else 0) t) 1}ᶜ u‖ ≤
      Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hCoeff]
    exact hTail
  obtain ⟨hP, hQ⟩ := opening_symbols_le_miss M α hα n S tag t hDec enabled u
  refine ⟨?_, hQ.trans hMiss⟩
  change ‖write _ - (if enabled then write u else 0)‖ ≤ _
  have hWrite : (if enabled then write u else 0) = write (if enabled then u else 0) := by
    cases enabled <;> simp
  rw [hWrite, ← map_sub, write.norm_map]
  exact hP.trans hMiss

/-- The native ordinary accept and reject vectors obey the fourth-moment
tail bound at the exactly centered dated displacement. -/
theorem MeterWriter.datedPilot_error (T : MeterWriter x.H) (D : Ordinary A)
    (hM : ∀ i U, MeasurableSet U →
      T.meter.P {u | u i ∈ U} = (w.freeΦ (A.q (L₀ i))).P U)
    (hn : 2 ≤ n) (enabled : Bool)
    (hCenter : ∀ i : Fin 10, y (L₀ i) t =
      gain n * targetRow S T.tag (fun _ => if enabled then 1 else 0) t i)
    (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) :
    let u := x.F.D (datedPilotLabel A y t) v
    ‖T.accept n S t u - (if enabled then T.write u else 0)‖ ≤
      Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ ∧
    ‖T.reject n S t u - (if enabled then 0 else u)‖ ≤
      Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ := by
  have hn' : 0 < n := by omega
  exact dated_opening_branches_le D T.meter hM T.write (QG.Scalar.Laboratory.labOpeningAngle n S T.tag t)
    (QG.Scalar.Laboratory.labOpeningAngle_smooth n S T.tag t 0).continuous.measurable
    (fun u => ⟨QG.Scalar.Laboratory.labOpeningAngle_range n S T.tag t u,
      QG.Scalar.Laboratory.labOpeningAngle_inner hn', QG.Scalar.Laboratory.labOpeningAngle_outer hn'⟩) hn enabled hCenter hv

/-- Acceptance writes into the empty output flag. Rejection returns the
input letter in its own flag, including when the input letter is itself empty. -/
def idealPilotRow {H : Hilbert} {β : Type} (enabled : Bool) (write : Iso H H)
    (l : β) (u : H.E) : Option β → H.E
  | none => if enabled then write u else 0
  | some k => if k = l then (if enabled then 0 else u) else 0

/-- Literal main comparison row, uniformly in its complete flag type. -/
theorem compared_datedPilot_row_error {o : Opening A} {W : Dials A L₀}
    (E : Compared D o W n S tag t) (hn : 2 ≤ n) (enabled : Bool)
    (hCenter : ∀ i : Fin 10, y (L₀ i) t =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) (l : Lab.Letter) (f : Flag) :
    let u := x.F.D (datedPilotLabel A y t) v
    ‖E.row l f u - idealPilotRow enabled (E.write l) l u f‖ ≤
      Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ := by
  have h := dated_opening_branches_le D E.meter E.axes (E.write l) E.α
    (E.decides.1 0).continuous.measurable E.decides.2.1 hn enabled hCenter hv
  cases f with
  | none => exact h.1
  | some k =>
    by_cases hk : k = l
    · simpa only [Compared.row, idealPilotRow, hk, ite_true] using h.2
    · simpa only [Compared.row, idealPilotRow, hk, ite_false, zero_apply,
        sub_zero, norm_zero] using
        (show 0 ≤ Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ by positivity)

/-- Literal trial comparison row, including a returned record input of
`none` at the outer flag `some none`. -/
theorem comparedTrial_datedPilot_row_error {β : Type} [Fintype β]
    {press : β → (ι → ℕ) → ι → ℕ} {o : Fresh A press} {W : Dials A L₀}
    (E : ComparedTrial D o W n S tag t) (hn : 2 ≤ n) (enabled : Bool)
    (hCenter : ∀ i : Fin 10, y (L₀ i) t =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (hv : ∀ i, v ∈ zeroOccupation D.toColumns (L₀ i)) (l : β) (f : Option β) :
    let u := x.F.D (datedPilotLabel A y t) v
    ‖E.row l f u - idealPilotRow enabled (E.write l) l u f‖ ≤
      Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ := by
  have h := dated_opening_branches_le D E.meter E.axes (E.write l) E.angle
    (E.smooth 0).continuous.measurable E.decides hn enabled hCenter hv
  cases f with
  | none => exact h.1
  | some k =>
    by_cases hk : k = l
    · simpa only [ComparedTrial.row, idealPilotRow, hk, ite_true] using h.2
    · simpa only [ComparedTrial.row, idealPilotRow, hk, ite_false, zero_apply,
        sub_zero, norm_zero] using
        (show 0 ≤ Real.sqrt (90 / (n : ℝ)^28) * ‖v‖ by positivity)

end QG.Scalar.Measurements.Laboratory
