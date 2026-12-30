import QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits
import QG.Scalar.Laboratory.Controls.LabSpareVacuumReset

/-! The working and spare reset and the clock excitation use the two
ordinary blocks of the original combined occupation decomposition. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary)
open Canonical.Timing (Preset)
open OccupationSeries (matrixUnit)
open private matrixUnit_on_column from QG.Scalar.Laboratory.Communication.WorkingSpace.BlockUnits

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {O : Ordinary A} {m r : ℕ}

private theorem matrixUnit_adjoint {H : Hilbert} {α : Type} (D : Columns H (α → ℕ))
    (a b : α → ℕ) : (matrixUnit D a b).adjoint = matrixUnit D b a := by
  simp only [matrixUnit, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- The two blocks use the exact ordinary working and spare ladders and
the exact ordinary clock ladders, with either product order. -/
theorem ordinaryBlock_matrixUnit (F : Canonical.Spares.Frame O m) (B : Canonical.Timing.DialBank x r)
    (D : Columns x.H (Low ι m r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (Sum.elim F.q (modeQ ∘ clockAmp B) i))
      (w.freeΦ (Sum.elim F.p (modeP ∘ clockAmp B) i)) i)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (a a' : (ι ⊕ Fin m) → ℕ) (b b' : Clock r → ℕ) :
    matrixUnit D (Sum.elim a b) (Sum.elim a' b') =
      matrixUnit F.toColumns a a' * matrixUnit T b b' ∧
    matrixUnit D (Sum.elim a b) (Sum.elim a' b') =
      matrixUnit T b b' * matrixUnit F.toColumns a a' := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  let J := LinearIsometryEquiv.refl ℂ x.H.E
  have hForward (a a' : (ι ⊕ Fin m) → ℕ) (b b' : Clock r → ℕ) :
      matrixUnit D (Sum.elim a b) (Sum.elim a' b') =
        matrixUnit F.toColumns a a' * matrixUnit T b b' :=
    block_matrixUnit D F.toColumns T J J (fun i => hD (.inl i)) F.ladder
      (fun i => hD (.inr i)) hT a a' b b'
  refine ⟨hForward a a' b b', ?_⟩
  have hAdj := congrArg (fun Q : Op x.H => Q.adjoint) (hForward a' a b' b)
  have hMul : (matrixUnit F.toColumns a' a * matrixUnit T b' b).adjoint =
      (matrixUnit T b' b).adjoint * (matrixUnit F.toColumns a' a).adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  change (matrixUnit D (Sum.elim a' b') (Sum.elim a b)).adjoint = _ at hAdj
  rwa [hMul, matrixUnit_adjoint, matrixUnit_adjoint, matrixUnit_adjoint] at hAdj

/-- On the vacuum the zero reset vanishes outside the zero-clock input.
Any clock target is obtained by applying its clock matrix unit after that
same reset. -/
theorem ordinaryBlock_matrixUnits_vacuum (F : Canonical.Spares.Frame O m)
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (B : Canonical.Timing.DialBank x r) (D : Columns x.H (Low ι m r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (Sum.elim F.q (modeQ ∘ clockAmp B) i))
      (w.freeΦ (Sum.elim F.p (modeP ∘ clockAmp B) i)) i)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i)
    (a : Low ι m r → ℕ) :
    (matrixUnit D 0 a x.o = if a ∘ Sum.inr = 0 then matrixUnit F.toColumns 0 (a ∘ Sum.inl) x.o else 0) ∧
    ∀ b : Clock r → ℕ,
      matrixUnit D (Sum.elim 0 b) a x.o = matrixUnit T b 0 (matrixUnit D 0 a x.o) := by
  let aW := a ∘ Sum.inl
  let aK := a ∘ Sum.inr
  have hIn : Sum.elim aW aK = a := by
    funext i
    cases i <;> rfl
  have hOut : Sum.elim (0 : (ι ⊕ Fin m) → ℕ) (0 : Clock r → ℕ) = 0 := by
    funext i
    cases i <;> rfl
  have hFactor (b : Clock r → ℕ) :
      matrixUnit D (Sum.elim 0 b) a = matrixUnit F.toColumns 0 aW * matrixUnit T b aK ∧
      matrixUnit D (Sum.elim 0 b) a = matrixUnit T b aK * matrixUnit F.toColumns 0 aW := by
    rw [← hIn]
    exact ordinaryBlock_matrixUnit F B D hD T hT 0 aW b aK
  obtain ⟨v, hv⟩ := QG.Scalar.Laboratory.labVacuum_mem_dialZero (w := w) σ S β hx B T hT
  have hProj : matrixUnit T 0 0 x.o = x.o := by
    rw [← hv, matrixUnit_on_column, ite_eq_left rfl]
  have hOff {b : Clock r → ℕ} (h : aK ≠ 0) : matrixUnit T b aK x.o = 0 := by
    rw [← hv, matrixUnit_on_column, ite_eq_right h]
  have hReset : matrixUnit D 0 a x.o = if aK = 0 then matrixUnit F.toColumns 0 aW x.o else 0 := by
    have h := (hFactor 0).1
    rw [hOut] at h
    rw [h]
    change matrixUnit F.toColumns 0 aW (matrixUnit T 0 aK x.o) = _
    by_cases ha : aK = 0
    · rw [ha, hProj, ite_eq_left rfl]
    · rw [hOff ha, map_zero, ite_eq_right ha]
  refine ⟨hReset, fun b => ?_⟩
  rw [hReset]
  by_cases ha : aK = 0
  · rw [ite_eq_left ha, (hFactor b).2, ha]
    rfl
  · rw [ite_eq_right ha, (hFactor b).1, map_zero]
    change matrixUnit F.toColumns 0 aW (matrixUnit T b aK x.o) = 0
    rw [hOff ha, map_zero]

end QG.Scalar.Measurements.Laboratory
