import QG.Scalar.Laboratory.Dials.DialVacuumExcitation

/-! Ordinary occupation columns for a fixed ordinary and reflected dial pair. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Canonical.InstalledSupply Boson

variable {c : Constants} {x : Realized c} {r : ℕ}

def occupiedClock (i : Preset × Frequency r) (reflected : Bool) : Clock r → ℕ :=
  changeNumber 0 (i, reflected) 1

private theorem occupiedClock_injective (b : Bool) :
    Function.Injective (fun i : Preset × Frequency r => occupiedClock i b) := by
  intro i j h
  by_contra hne
  have he := congrFun h (i, b)
  simp [occupiedClock, changeNumber, hne] at he

private theorem occupiedClock_opposite (i j : Preset × Frequency r) :
    occupiedClock i false ≠ occupiedClock j true := by
  intro h
  have he := congrFun h (i, false)
  simp [occupiedClock, changeNumber] at he

variable {f : Preset → Frequency r → Amp} {K : Hilbert}

/-- Construct the slice from a finite compression of the untouched factor
of ordinary clock occupation columns. The count and excitation premises use
the original Fock-coordinate definitions. The mate premise needs only range
membership in the reflected one-quantum column of the same factorization. -/
def DialOccupationSlice.ofOrdinaryColumns (T : Columns x.H (Clock r → ℕ))
    (J : Iso K T.rem)
    (packet : ∀ v, finitePacket x (T.V 0 (J v)))
    (one : ∀ i v, excite x (f i.1 i.2) (T.V 0 (J v)) (T.V (occupiedClock i false) (J v)))
    (mate : ∀ i v, x.θ.boundary.symmetry.mate (T.V (occupiedClock i false) (J v)) ∈
      Set.range (T.V (occupiedClock i true))) : DialOccupationSlice (x := x) f K where
  empty := (T.V 0).comp J
  packet := packet
  occupied i := (T.V (occupiedClock i false)).comp J
  one := one
  separate := by
    intro i j hij u v
    exact T.orthogonal _ _ (fun h => hij (occupiedClock_injective false h)) (J u) (J v)
  reflected := by
    intro i j u v
    obtain ⟨a, ha⟩ := mate j v
    change ⟪T.V (occupiedClock i false) (J u),
      x.θ.boundary.symmetry.mate (T.V (occupiedClock j false) (J v))⟫_ℂ = 0
    rw [← ha]
    exact T.orthogonal _ _ (occupiedClock_opposite i j) (J u) a

/-- Both ordinary copies have the same canonical number columns. This is the ordinary field
instance of the ladder construction. -/
theorem ordinary_dial_columns (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (w : Field x)
    (B : Canonical.Timing.DialBank x r) :
    ∃ T : Columns x.H (Clock r → ℕ), ∀ i,
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ (clockAmp B i))) (w.freeΦ (modeP (clockAmp B i))) i := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Fintype (Clock r) := Fintype.ofFinite _
  exact Fields.ordinary_ladders a S b hx w (clockAmp_shift B)

variable {w : Field x} {ι : Type} {G : OscFrame w ι} {U : Ordinary G}
  {m : ℕ} {F : Canonical.Spares.Frame U m}

/-- The Fourier modes determine both ordinary ladder graphs independently
of the later choice of a finite stock slice. -/
theorem InstalledDialModes.ordinaryColumns (M : InstalledDialModes F r)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ T : Columns x.H (Clock r → ℕ), ∀ i,
      let f := if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2
      ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
        (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i := by
  obtain ⟨B, hB, _⟩ := M.vacuumDialBank
  simpa only [clockAmp, hB] using ordinary_dial_columns a S b hx w B

end QG.Scalar.Laboratory
