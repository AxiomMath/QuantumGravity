import QG.Scalar.Laboratory.Controls.LabVacuumReset
import QG.Scalar.Laboratory.Controls.LabPacketEnergy

/-! The actual vacuum provides one unit vector in every nonnegative
original free-energy cut of the installed zero-clock range. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {r : ℕ}

/-- The actual vacuum is fixed by every nonnegative original sharp cut.
Its only occupied sector is the empty shell, whose free energy is zero. -/
theorem labVacuum_energyCut_fixed (x : Realized c) {d : ℝ} (hd : 0 ≤ d) :
    x.F.energy.P (Iic d) x.o = x.o := by
  rw [show x.o = x.F.o from x.Q.vacuum]
  apply (labEnergyCutoff_iff_wave x d x.F.o).mpr
  intro n
  by_cases hn : n = 0
  · subst n
    filter_upwards with k hk
    have hE : (freeTotal c.hbar k).1 = 0 := by simp [freeTotal]
    exact ((hE ▸ hk).not_ge hd).elim
  · filter_upwards [vacuum_positive x.F hn] with k hk _
    exact hk

/-- For every supplied ordinary dial ladder, the actual vacuum supplies
a unit vector in the zero-clock range at all nonnegative caps at once. -/
theorem labVacuum_mem_dialZero_at_all_caps (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (B : Canonical.Timing.DialBank x r)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i) :
    x.o ∈ range (T.V 0) ∧ ‖x.o‖ = 1 ∧
      ∀ d : ℝ, 0 ≤ d → x.F.energy.P (Iic d) x.o = x.o :=
  ⟨labVacuum_mem_dialZero a S b hx B T hL, QG.Cutoffs.vacuumNorm x.D,
    fun _ hd => labVacuum_energyCut_fixed x hd⟩

variable {ι : Type} {A : OscFrame w ι} {O : Ordinary A} {m : ℕ}
  {F : Canonical.Spares.Frame O m}

/-- The installed dial's remainder has a single unit coordinate for the
actual physical vacuum. It can pad any nonnegative sharp-cap preparation. -/
theorem InstalledDialModes.unitVacuum_in_zeroClock (M : InstalledDialModes F r)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (T : Columns x.H (Clock r → ℕ))
    (hL : ∀ i : Clock r,
      let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i) :
    ∃ z : T.rem.E, T.V 0 z = x.o ∧ ‖z‖ = 1 ∧
      ∀ d : ℝ, 0 ≤ d → x.F.energy.P (Iic d) (T.V 0 z) = T.V 0 z := by
  obtain ⟨B, hB, _⟩ := M.vacuumDialBank
  have hL' (i : Clock r) : ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i := by
    simpa only [clockAmp, hB] using hL i
  obtain ⟨⟨z, hz⟩, hn, hE⟩ := labVacuum_mem_dialZero_at_all_caps a S b hx B T hL'
  refine ⟨z, hz, ?_, ?_⟩
  · rw [← (T.V 0).norm_map z, hz, hn]
  · simpa only [hz] using hE

end QG.Scalar.Laboratory
