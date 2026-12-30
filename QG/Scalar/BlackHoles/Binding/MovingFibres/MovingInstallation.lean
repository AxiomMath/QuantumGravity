import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyBanks

/-! Connect the occupied unitary to the same fixed assignment and the
full late projections. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.MovingInstallation

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p} {Q : ℕ → Op x.H}
  (D : MovingCompletion.Data x.H)

/-- The old-to-late completion uses the canonical projections (Q_j). -/
theorem old_head (hU : MovingCompletion.unitary D = f.occupied)
    (hQ : D.late.level 0 = Q) (j : ℕ) :
    D.old.level 0 j = pullOp f.occupied (Q j) := by
  rw [← MovingCompletion.old_head D, hU, hQ]

theorem original (hU : MovingCompletion.unitary D = f.occupied)
    (hQ : D.late.level 0 = Q) (v : x.H.E) :
    HasSum (fun j => Q j v) (f.occupied (D.image (f.occupied.symm v))) := by
  apply ((D.oldSum (f.occupied.symm v)).mapL (unitaryOp f.occupied)).congr_fun
  intro j
  rw [old_head D hU hQ j]
  symm
  change f.occupied (f.occupied.symm (Q j (f.occupied (f.occupied.symm v)))) = Q j v
  rw [f.occupied.apply_symm_apply, f.occupied.apply_symm_apply]

/-- A physical defect read gives exactly the scalar-only ordinary support
required by the frozen old placement. -/
theorem defect_copyRange {a : ℝ} (V : Vacancy x (Set.Icc a (a + 1)))
    {v : x.H.E} (hv : V.reads v) : IdleLaw.copyRange x a v := by
  intro n
  by_cases h₅ : n = 5
  · subst n
    filter_upwards [hv.2.1] with k hk σ hs
    have h := hk σ hs
    exact ⟨Or.inl rfl, h.1, fun i => (h.2.2.2 i).1⟩
  by_cases h₆ : n = 6
  · subst n
    filter_upwards [hv.2.2] with k hk σ hs
    have h := hk σ hs
    exact ⟨Or.inr rfl, h.1, fun i => (h.2.2.2 i).1⟩
  filter_upwards [hv.1 n h₅ h₆] with k hk σ hs
  exact (hs (congrFun hk σ)).elim

/-- The two actual shift chains, physical defect bank and scale estimates
on the same old-to-late completion. -/
structure Inputs where
  installed : MovingCompletion.unitary D = f.occupied
  lateHead : D.late.level 0 = Q
  oldActions : D.old.PhysicalIntertwining
  lateActions : D.late.PhysicalIntertwining
  disjointFixed : M.fixed * D.image = 0
  good : M.P true * D.image = M.moving * D.image
  lower : ℕ → ℝ
  price : ∃ C > (0 : ℝ), ∀ j,
    |lower j - (Body.kappa p true)^(-8/3:ℝ) * (r j)^(5/3:ℝ) / 25| ≤ C
  oldStrip : ℕ → ℕ
  lateStrip : ℕ → ℕ
  weights : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ j,
    lo * (r j)^(5/3:ℝ) ≤ oldStrip j ∧ (oldStrip j : ℝ)+1 ≤ hi * (r j)^(5/3:ℝ) ∧
    lo * r j ≤ lateStrip j ∧ (lateStrip j : ℝ)+1 ≤ hi * r j
  oldWave : ∀ j k v, (MovingVacancyBanks.bank x oldStrip lateStrip lower
    (.oldCopy j k)).reads (D.old.level (k + 1) j v)
  lateWave : ∀ j k v, (MovingVacancyBanks.bank x oldStrip lateStrip lower
    (.lateCopy j k)).reads (D.late.level (k + 1) j v)
  oldDefect : ∀ j v, (MovingVacancyBanks.bank x oldStrip lateStrip lower
    (.defect j)).reads ((1 - M.moving) (f.occupied.symm (Q j v)))

variable {D} (A : Inputs (M := M) (Q := Q) D)

/-- Install the exact old image and its full late projection sum. -/
def oldImage : LateRanges.OldImage M Q where
  image := D.image
  projection := ⟨D.project.isSelfAdjoint, D.project.isIdempotentElem⟩
  original := original D A.installed A.lateHead
  disjointFixed := A.disjointFixed
  good := A.good
  lower := A.lower
  price := A.price
  defect j v := defect_copyRange _ (A.oldDefect j v)

/-- The canonical moving witness with the literal old and late heads and
the supplied physical copy reads. -/
def moving : Moving (oldImage A) where
  Iold := D.old.shift
  Ilate := D.late.shift
  oldChain := D.old.chain A.oldActions
  lateChain := D.late.chain A.lateActions
  oldHead := old_head D A.installed A.lateHead
  lateHead := A.lateHead
  orbit := A.installed ▸ MovingCompletion.orbit D
  oldStrip := A.oldStrip
  lateStrip := A.lateStrip
  weights := A.weights
  patch := MovingVacancyBanks.bank x A.oldStrip A.lateStrip A.lower
  apart := MovingVacancyBanks.apart x A.oldStrip A.lateStrip A.lower
  oldWave := A.oldWave
  lateWave := A.lateWave
  oldDefect := A.oldDefect

end QG.Scalar.Binding.MovingInstallation
