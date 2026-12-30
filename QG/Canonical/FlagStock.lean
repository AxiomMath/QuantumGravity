import QG.Canonical.StationFlags

/-! Occupied station columns use the actual equipment register and the simultaneous
physical levels of all active flags. -/

noncomputable section
open scoped Classical

namespace QG.Canonical.FlagStock
open ScalarModel ScalarModel.Shares StationFlags

variable {c : Constants} {x : Realized c} {w : Field x}
variable {ι Key Group : Type}
variable {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))} {L : ℝ}

def Valid (key : Group → Key) (y : Key → Bool) : Prop :=
  ∀ k ∉ Set.range key, y k = true

def flip (y : Key → Bool) (k : Key) : Key → Bool :=
  Function.update y k (!y k)

theorem valid_flip {key : Group → Key} {y : Key → Bool} (hy : Valid key y) (i : Group) :
    Valid key (flip y (key i)) := by
  intro k hk
  have hki : k ≠ key i := fun h => hk ⟨i, h.symm⟩
  rw [flip, Function.update_of_ne hki]
  exact hy k hk

/-- The residual spectrum and all-true embedding are fixed before the program. -/
structure Incoming (R : Columns P.equipment ((ι → ℕ) × (Key → Bool))) where
  idle : Hilbert
  spectrum : Spectrum idle
  embed : Iso idle R.rem

def Incoming.column (A : Incoming R) (n : ι → ℕ) (z : A.idle.E) : P.equipment.E :=
  R.V (n, fun _ => true) (A.embed z)

private def closedSpanProjection (s : Set P.equipment.E) : Op P.equipment :=
  let K := (Submodule.span ℂ s).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  K.starProjection

private theorem closedSpanProjection_fixes (s : Set P.equipment.E) {v : P.equipment.E}
    (hv : v ∈ s) : closedSpanProjection s v = v := by
  let K := (Submodule.span ℂ s).topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hv))

def Incoming.projection (A : Incoming R) : Op P.equipment :=
  closedSpanProjection {v | ∃ n z, v = A.column n z}

def levelOp (F : Flag P R k L) (u : F.charge.E) : Op P.H :=
  P.split.right.pull (F.split.left.pull (pointer u))

variable [Fintype Group]

def levelEnergy {key : Group → Key} (F : ∀ i, Flag P R (key i) L)
    (E : ∀ i, Exit (F i)) (y : Key → Bool) : ℝ :=
  ∑ i, if y (key i) then (F i).incomingEnergy else (E i).energy

structure Bank (A : Incoming R) (key : Group → Key) (F : ∀ i, Flag P R (key i) L)
    (E : ∀ i, Exit (F i)) where
  distinct : Function.Injective key
  spectator : (Key → Bool) → Iso A.idle R.rem
  incoming : spectator (fun _ => true) = A.embed
  occupied : ∀ y, Valid key y → ∀ n z i,
    let u := R.V (n, y) (spectator y z)
    let e := if y (key i) then (F i).incoming.vector else (E i).level.vector
    (F i).split.left.pull (pointer e) u = u
  free : ∀ y, Valid key y → ∀ n z t,
    P.A.bounded (forward c.hbar t) (R.V (n, y) (spectator y z)) =
      cis (-t * levelEnergy F E y / L) •
        R.V (n, y) (spectator y (A.spectrum.bounded (forward c.hbar t) z))

variable {A : Incoming R} {key : Group → Key} {F : ∀ i, Flag P R (key i) L}
variable {E : ∀ i, Exit (F i)}

def Bank.column (B : Bank A key F E) (n : ι → ℕ) (y : Key → Bool) (z : A.idle.E) :
    P.equipment.E := R.V (n, y) (B.spectator y z)

theorem Bank.incoming_column (B : Bank A key F E) (n : ι → ℕ) (z : A.idle.E) :
    B.column n (fun _ => true) z = A.column n z := by
  unfold Bank.column Incoming.column
  rw [B.incoming]

/-- The projection includes coherent sums of different bit strings during a pulse. -/
def Bank.projection (B : Bank A key F E) : Op P.equipment :=
  closedSpanProjection {v | ∃ n y z, Valid key y ∧ v = B.column n y z}

theorem Bank.projection_column (B : Bank A key F E) {y : Key → Bool}
    (hy : Valid key y) (n : ι → ℕ) (z : A.idle.E) :
    B.projection (B.column n y z) = B.column n y z :=
  closedSpanProjection_fixes _ ⟨n, y, z, hy, rfl⟩

/-- Present the same spectator vector before the physical retuning, in the
number and flag coordinates used by the nominal exchange. -/
theorem Bank.retune_column (B : Bank A key F E) (i : Group)
    {sharp : Unitary P.H P.H} {cut program : Op P.H}
    (D : ProgramFlip P R (F i) sharp cut program) :
    ∃ U : Bool → Unitary R.rem R.rem, ∀ n y v z,
      D.tune (P.split.pair v (R.V (n, y) ((U (y (key i))).symm (B.spectator y z)))) =
        P.split.pair v (B.column n y z) := by
  obtain ⟨U, action⟩ := D.onColumns
  refine ⟨U, fun n y v z => ?_⟩
  rw [action]
  simp only [LinearIsometryEquiv.apply_symm_apply, Bank.column]

/-- Each cut uses the joint incoming field and equipment occupations. Both
exchanges use the same residual vector in the target bit string. -/
structure Bank.Exchange (B : Bank A key F E) (T : OscFrame w ι)
    (I : Finset ι) (i : Group) (K : ℕ) (sharp cut : Op P.H) : Prop where
  sharpAction : ∀ y, Valid key y → ∀ a b v z,
    sharp (P.split.pair (T.V a v) (B.column b y z)) =
      P.split.pair (T.V (maskReplace a b I) v)
        (B.column (maskReplace b a I) (flip y (key i)) z)
  cutAction : ∀ y, Valid key y → ∀ a b v z,
    let u := P.split.pair (T.V a v) (B.column b y z)
    cut u = if (∑ j ∈ I, a j) ≤ K ∧ (∑ j ∈ I, b j) ≤ K then sharp u else 0

/-- Test both rank-one levels of every other active flag on the full apparatus. -/
def PreservesOther (F : ∀ i, Flag P R (key i) L) (E : ∀ i, Exit (F i))
    (i : Group) (op : Op P.H) : Prop :=
  ∀ j ≠ i, Commute op (levelOp (F j) (F j).incoming.vector) ∧
    Commute op (levelOp (F j) (E j).level.vector)

end QG.Canonical.FlagStock
