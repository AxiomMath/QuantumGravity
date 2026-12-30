import QG.Witness.EnergyEntries
import QG.Witness.PatternRecovery

/-! Transport the actual mixed values, including repeated slots,
through J. On the two sides the vacuum vectors are those of the
respective dynamics, and the physical multiplier is pulled by Fₑ. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Boson Cutoffs

variable {hbar : ℝ} {C E : Continuum hbar} {J : Unitary C.H E.H}
    {X : Values C.H} {Y : Values E.H} {n : ℕ}

theorem moveDisplaced (h : Intertwines C E J) (u : Label) :
    J (C.D.displaced u) = E.D.displaced u :=
  (h.2.1 _ _).trans (congrArg (E.D.S.act (.disp u)) h.1)

theorem moveEntry (h : Intertwines C E J) (u v : Label) :
    inversePair C.D u v = inversePair E.D u v := by
  unfold inversePair inverseEnergy
  rw [← J.inner_map_map,← Recognition.transferBounded (Recognition.energyTransport h)
    (Recognition.inverseBB continuous_id),moveDisplaced h,moveDisplaced h]

theorem moveWord (h : Intertwines C E J) (hx : Runs C.D X) (hy : Runs E.D Y)
    (w : Mixed n) (z : Sample n) : J (X n w z) = Y n w z :=
  expandedValue hy _ _ (moveColumn h (expandedColumn hx w z))

theorem moveTerms (h : Intertwines C E J) (hx : Runs C.D X) (hy : Runs E.D Y)
    (L : Terms n) (z : Sample n) : J (combine X L z) = combine Y L z := by
  induction L with
  | nil => rw [combineNil,combineNil,map_zero]
  | cons l L ih =>
    obtain ⟨r,w⟩ := l
    rw [combineCons,combineCons,map_add,map_smul,moveWord h hx hy,ih]

variable {c : Constants} {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m)
namespace MapLaws

theorem physicalEntry (u v : Label) :
    inversePair h.dynamics u v = fockEntry c (m.field.trans m.spectral) u v :=
  (moveEntry (h.cutIntertwines (Boson.cutPowerCore c)) u v).symm.trans (h.cutEntry u v)

theorem physicalWords (w : Mixed n) (z : Sample n) :
    m.field ((prescribedActions h.onCut).values n w z) =
      (prescribedActions h).values n w z :=
  moveWord (h.cutIntertwines (Boson.cutPowerCore c)) (prescribedActions h.onCut).runs
    (prescribedActions h).runs w z

theorem physicalDerivatives (w : Pattern n) (d : List (Fin n)) (z : Sample n) :
    let X := (prescribedActions h.onCut).values
    let Y := (prescribedActions h).values
    let L := derivatives c.hbar w d
    m.field (combine X L z) = combine Y L z ∧
    ColumnAt h.dynamics w z.1 d z.2 (combine Y L z) ∧
    ∀ (q : ℝ → ℂ), Measurable q → ∀ y, Graph (h.onCut.dynamics.energy.mult q)
      (combine X L z) y ↔ Graph (h.dynamics.energy.mult q) (combine Y L z) (m.field y) := by
  let C := h.continuum (Boson.cutPowerCore c)
  let u := h.cutIntertwines (Boson.cutPowerCore c)
  have he := moveTerms u (prescribedActions h.onCut).runs (prescribedActions h).runs
    (derivatives c.hbar w d) z
  refine ⟨he,(prescribedActions h).runs.mixed (continuumHalfStep C) w d z,fun q hq y => ?_⟩
  have ht := Recognition.transferGraph (Recognition.energyTransport u) hq
    (combine (prescribedActions h.onCut).values (derivatives c.hbar w d) z) y
  rw [he] at ht
  exact ht

theorem physicalInequivalent :
    ¬ ∃ U : Unitary completedHilbert completedHilbert, ∀ z v,
      U (h.dynamics.S.act (.disp z) v) = (fock c.hbar).D (amplitude c.hbar z) (U v) := by
  rintro ⟨U,hU⟩
  apply inequivalent c
  refine ⟨m.field.trans U,fun z v => ?_⟩
  have he : h.dynamics.S.act (.disp z) (m.field v) = m.field ((cut c).W z v) :=
    Recognition.conjugate_apply m.field _ _
  exact (congrArg U he.symm).trans (hU z (m.field v))

end MapLaws
end QG.Witness
