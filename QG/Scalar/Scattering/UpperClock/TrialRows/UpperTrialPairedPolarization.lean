import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

/-! A real Taylor form has a finite polarization expansion paired by
complex conjugation and reversal of every slot sign. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open private trialSlotSign from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

local notation "L" => ContinuousMultilinearMap ℝ (fun _ : ι => E) ℂ

/-- Conjugate the value of the real multilinear form. -/
def trialConjugateForm (A : L) : L :=
  Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap A

omit [DecidableEq ι] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp] theorem trialConjugateForm_apply (A : L) (v : ι → E) :
    trialConjugateForm A v = conj (A v) := rfl

omit [IsScalarTower ℝ ℂ E] in
theorem trialConjugateForm_eigen {A : L} {i : ι} {b : Bool} (h : TrialSlotEigen A i b) :
    TrialSlotEigen (trialConjugateForm A) i (!b) := by
  intro v x
  simp only [trialConjugateForm_apply]
  rw [h v x, map_mul]
  have hs : conj (trialSlotSign b) = trialSlotSign (!b) := by
    cases b <;> simp [trialSlotSign]
  rw [hs]

omit [IsScalarTower ℝ ℂ E] in
private theorem trialScaleForm_eigen {A : L} {i : ι} {b : Bool} (h : TrialSlotEigen A i b)
    (a : ℝ) : TrialSlotEigen (a • A) i b := by
  intro v x
  simp only [smul_apply, Complex.real_smul]
  rw [h v x]
  ring

omit [DecidableEq ι] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem trialForm_pairSum_eval (ts : List ((ι → Bool) × L)) (v : ι → E) :
    (ts.map (fun e => (1/2 : ℝ) • e.2 + trialConjugateForm ((1/2 : ℝ) • e.2))).sum v =
      ((ts.map Prod.snd).sum v + conj ((ts.map Prod.snd).sum v)) / 2 := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih,
      smul_apply, Complex.real_smul, trialConjugateForm_apply,
      map_mul, map_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      map_div₀, map_one, map_ofNat]
    ring

/-- Choose the paired terms from the closure under the slot projections and
real half scaling. -/
theorem exists_trialPairedPolarization_closed [Fintype ι] (A : L) (hreal : ∀ v, conj (A v) = A v) :
    ∃ ts : List ((ι → Bool) × L),
      (∀ e ∈ ts, ∀ i, TrialSlotEigen e.2 i (e.1 i)) ∧
      (ts.map (fun e => e.2 + trialConjugateForm e.2)).sum = A ∧
      ∀ e ∈ ts, TrialPolarizationClosure A e.2 := by
  obtain ⟨ls, hsum, he, hc⟩ := exists_trialPolarization_closed A
  let half (e : (ι → Bool) × L) : (ι → Bool) × L := (e.1, (1/2 : ℝ) • e.2)
  refine ⟨ls.map half, ?_, ?_, ?_⟩
  · intro e hm i
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact trialScaleForm_eigen (he f hf i) _
  · apply ContinuousMultilinearMap.ext
    intro v
    rw [List.map_map]
    change (ls.map (fun e => (1/2 : ℝ) • e.2 + trialConjugateForm ((1/2 : ℝ) • e.2))).sum v = A v
    rw [trialForm_pairSum_eval, hsum, hreal v]
    ring
  · intro e hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact TrialPolarizationClosure.half (hc f hf)

/-- Retain a finite list of polarized terms, each paired with its exact
conjugate. Their sum recovers the original real-valued form. -/
theorem exists_trialPairedPolarization [Fintype ι] (A : L) (hreal : ∀ v, conj (A v) = A v) :
    ∃ ts : List ((ι → Bool) × L),
      (∀ e ∈ ts, ∀ i, TrialSlotEigen e.2 i (e.1 i)) ∧
      (ts.map (fun e => e.2 + trialConjugateForm e.2)).sum = A := by
  obtain ⟨ts, he, hsum, _⟩ := exists_trialPairedPolarization_closed A hreal
  exact ⟨ts, he, hsum⟩

end QG.Scalar.Scattering
