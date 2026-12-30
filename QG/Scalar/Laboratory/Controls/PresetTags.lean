import QG.Canonical.Programs

/-! A finite assignment of tags at the main and calibration pilots. -/

noncomputable section

namespace QG.Scalar.Laboratory
open QG.ScalarModel.Lab QG.Canonical.Timing

private def trialIndex : Trial → Fin 4
  | .long => 0
  | .sender => 1
  | .receiver => 2
  | .writer => 3

private theorem trialIndex_injective : Function.Injective trialIndex := by
  intro t u h
  cases t <;> cases u <;> simp_all [trialIndex]

private def portIndex : CheckPort → Fin 6
  | .paired => 0
  | .standby => 1
  | .record false => 2
  | .record true => 3
  | .memory false => 4
  | .memory true => 5

private theorem portIndex_injective : Function.Injective portIndex := by
  intro t u h
  cases t <;> cases u <;>
    repeat' first | split at h | cases ‹Bool› | simp_all [portIndex]

private def programIndex (s : Program) : Bool × Bool × Fin 4 × Bool × (Bool → Fin 3) × Bool × Bool :=
  (s.through, s.early, trialIndex s.trial, s.coherent, s.basis, s.writer, s.accept)

private theorem programIndex_injective : Function.Injective programIndex := by
  rintro ⟨t, e, k, c, b, w, a⟩ ⟨t', e', k', c', b', w', a'⟩ h
  simp only [programIndex, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hk, rfl, rfl, rfl, rfl⟩ := h
  rw [trialIndex_injective hk]

private def checkIndex (z : Check) :
    (Bool × Bool × Fin 4 × Bool × (Bool → Fin 3) × Bool × Bool) × Fin 6 × Bool :=
  (programIndex z.site, portIndex z.port, z.second)

private theorem checkIndex_injective : Function.Injective checkIndex := by
  rintro ⟨s, p, b⟩ ⟨s', p', b'⟩ h
  simp only [checkIndex, Prod.mk.injEq] at h
  obtain ⟨hs, hp, rfl⟩ := h
  rw [programIndex_injective hs, portIndex_injective hp]

open scoped Classical in
private noncomputable instance : Fintype Program := Fintype.ofInjective _ programIndex_injective

open scoped Classical in
private noncomputable instance : Fintype Check := Fintype.ofInjective _ checkIndex_injective

/-- Main tags leave two integers of slack for the paired read tags. -/
def mainTag (s : Program) : ℤ := 3 * (Fintype.equivFin Program s).val

/-- The entire calibration table fits below the main tags. -/
def extraTag (z : Check) (role : Option Bool) : ℤ :=
  -((Fintype.equivFin (Check × Option Bool) (z, role)).val : ℤ) - 1

theorem mainTag_injective : Function.Injective mainTag := by
  intro s u h
  apply (Fintype.equivFin Program).injective
  apply Fin.ext
  unfold mainTag at h
  omega

theorem mainTag_mod (s : Program) : mainTag s % 3 = 0 := by
  simp [mainTag]

theorem extraTag_injective : Function.Injective (Function.uncurry extraTag) := by
  intro z u h
  apply (Fintype.equivFin (Check × Option Bool)).injective
  apply Fin.ext
  change -((Fintype.equivFin _ z).val : ℤ) - 1 = -((Fintype.equivFin _ u).val : ℤ) - 1 at h
  omega

theorem extraTag_separate (s : Program) (z : Check) (role : Option Bool) :
    extraTag z role ∉ Set.Icc (mainTag s) (mainTag s + 2) := by
  intro h
  have hs : 0 ≤ mainTag s := by unfold mainTag; positivity
  have hz : extraTag z role < 0 := by unfold extraTag; omega
  exact (not_le_of_gt hz) (hs.trans h.1)

/-- There is a single tag bound for both preset families, at every scale. -/
theorem tags_bounded : ∃ C > (0 : ℝ),
    (∀ s, |(mainTag s : ℝ)| ≤ C) ∧ (∀ z k, |(extraTag z k : ℝ)| ≤ C) := by
  let C : ℝ := 3 * Fintype.card Program + Fintype.card (Check × Option Bool) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_, ?_⟩
  · intro s
    have hr : ((Fintype.equivFin Program s).val : ℝ) < Fintype.card Program := by
      exact_mod_cast (Fintype.equivFin Program s).isLt
    simp only [mainTag, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    have hC : (0 : ℝ) ≤ Fintype.card (Check × Option Bool) := by positivity
    dsimp [C]
    linarith
  · intro z k
    have hr : ((Fintype.equivFin (Check × Option Bool) (z,k)).val : ℝ) <
        Fintype.card (Check × Option Bool) := by
      exact_mod_cast (Fintype.equivFin (Check × Option Bool) (z,k)).isLt
    simp only [extraTag, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    rw [abs_of_nonpos (by linarith [show 0 ≤ ((Fintype.equivFin (Check × Option Bool) (z,k)).val : ℝ) by positivity])]
    have hC : (0 : ℝ) ≤ Fintype.card Program := by positivity
    dsimp [C]
    linarith

end QG.Scalar.Laboratory
