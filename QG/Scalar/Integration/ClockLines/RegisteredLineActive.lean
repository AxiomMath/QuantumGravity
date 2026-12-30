import QG.Scalar.Integration.ClockLines.RegisteredLineFlights
import QG.Canonical.BlackHoles.ClockChart

/-! The grid of active settings on the original flights before clock registration. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : Schedule} (P : LineFlights x s)

/-- The stopped price uses the original mass-indexed design and wave. -/
def stopped (t : ScalarModel.BH.IdleLaw.Setting) : ℝ :=
  let l := ScalarModel.BH.IdleLaw.tag t
  if h : Canonical.BH.valid s l then
    let A := P.wave l h
    total l * prompt l + (∫ v in (0 : ℝ)..last l,
      accepted (P.E.design (total l)) (Canonical.BH.ρ A.h v)) / M l
  else 0

/-- The active settings depend on the unregistered flights and their schedule. -/
def active (t : ScalarModel.BH.IdleLaw.Setting) : Prop :=
  Canonical.BH.valid s (ScalarModel.BH.IdleLaw.tag t) ∧ t.2.1 ∈ Set.Icc (0.45 * r t.1) (2.1 * r t.1) ∧
    t.2.2 ≤ 1 / 16 ∧ P.stopped t ∈ Set.Ico 0 (t.2.1 / 4) ∧
    (∃ n : ℤ, t.2.1 = n * weight s t.1) ∧ ∃ m : ℕ, t.2.2 = m * s.ζ t.1

abbrev Live := {t : ScalarModel.BH.IdleLaw.Setting // P.active t}

theorem floor (t : P.Live) : s.floor ≤ t.val.1 := t.property.1.1

theorem band (t : P.Live) :
    t.val.2.1 ∈ Set.Icc (0.45 * r t.val.1) (2.1 * r t.val.1) := t.property.2.1

theorem grid (t : P.Live) :
    t.val.2.2 ≤ 1 / 16 ∧ (∃ n : ℤ, t.val.2.1 = n * weight s t.val.1) ∧
      ∃ m : ℕ, t.val.2.2 = m * s.ζ t.val.1 :=
  ⟨t.property.2.2.1, t.property.2.2.2.2⟩

theorem setting_injective : Function.Injective (Subtype.val : P.Live → ScalarModel.BH.IdleLaw.Setting) :=
  Subtype.val_injective

theorem mem_range_iff_active (t : ScalarModel.BH.IdleLaw.Setting) :
    t ∈ Set.range (Subtype.val : P.Live → ScalarModel.BH.IdleLaw.Setting) ↔ P.active t := by
  constructor
  · rintro ⟨u, rfl⟩
    exact u.property
  · intro h
    exact ⟨⟨t, h⟩, rfl⟩

/-- Use any injective indexing of the early settings. Its equivalence with
the priced keys preserves the actual triples, including their dyads. -/
def keys {ι : Type} (t : ι → ScalarModel.BH.IdleLaw.Setting)
    (one : Function.Injective t) (full : ∀ y, y ∈ Set.range t ↔ P.active y) :
    ι ≃ P.Live :=
  Equiv.ofBijective (fun i => ⟨t i, (full _).mp ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => one (congrArg Subtype.val h), by
      intro q
      obtain ⟨i, hi⟩ := (full q.val).mpr q.property
      exact ⟨i, Subtype.ext hi⟩⟩

theorem keys_setting {ι : Type} (t : ι → ScalarModel.BH.IdleLaw.Setting)
    (one : Function.Injective t) (full : ∀ y, y ∈ Set.range t ↔ P.active y) (i : ι) :
    (P.keys t one full i).val = t i := rfl

section Installed

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F}
    (a : Canonical.BH.Inputs B) (rows : StoppedRows a)

/-- Installing the flights preserves the stopped-price formula. -/
theorem installed_stopped (t : ScalarModel.BH.IdleLaw.Setting) :
    (installed a rows).stopped t = Canonical.BH.IdleLaw.stopped B t := rfl

theorem installed_active (t : ScalarModel.BH.IdleLaw.Setting) :
    (installed a rows).active t ↔ Canonical.BH.IdleLaw.activeKey B t := Iff.rfl

/-- The same active settings index the installed opening. -/
theorem installed_range (t : ScalarModel.BH.IdleLaw.Setting) :
    t ∈ Set.range (Subtype.val : (installed a rows).Live → ScalarModel.BH.IdleLaw.Setting) ↔
      Canonical.BH.IdleLaw.activeKey B t :=
  ((installed a rows).mem_range_iff_active t).trans (installed_active a rows t)

end Installed

section Matching

variable {x' : Realized c} {f : Factors x'} {w : Field x'} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} (P : LineFlights x B.clock.s)
    {ι : Type} {t : ι → ScalarModel.BH.IdleLaw.Setting}
    (one : Function.Injective t) (full : ∀ y, y ∈ Set.range t ↔ P.active y)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped B)

include full price in
theorem activeKeys (y : ScalarModel.BH.IdleLaw.Setting) :
    y ∈ Set.range t ↔ Canonical.BH.IdleLaw.activeKey B y := by
  rw [full, active, price]
  rfl

/-- The original indexing of the flights also indexes the live table
on the installed witness. The equivalence keeps all three coordinates. -/
def installedKeys : ι ≃ Canonical.BH.IdleLaw.Live B :=
  (P.keys t one full).trans
    { toFun y := ⟨y.val, (P.activeKeys full price y.val).mp ((full _).mpr y.property)⟩
      invFun y := ⟨y.val, (full _).mp ((P.activeKeys full price y.val).mpr y.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem installedKeys_setting (i : ι) :
    (P.installedKeys one full price i).val = t i := rfl

end Matching

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
