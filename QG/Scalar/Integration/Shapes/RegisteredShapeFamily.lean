import QG.Scalar.Integration.Shapes.RegisteredShapeAtlas

/-! Resolve the preselected grid at the actual active triples. The full
chart separates different settings, while each key keeps its own signed
copy chain. Installation only changes the index of the family. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalShapeDyads (residueRegions)
open QG.Scalar.Microscopic.PhysicalPolygonDyadColours (colour)
open QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation (Separated)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {active : ScalarModel.BH.IdleLaw.Setting → Prop} {n first : ℕ}
    (D : Family active n first) (q : Fin n)
    (floor : ∀ t : {s // active s}, first ≤ t.val.1) (t : {s // active s})

local notation "dyad[" a "]" => D.dyad (Prod.fst (Subtype.val a)) (floor a)

def chart : Chart t.val frameHaar QG.Scalar.Microscopic.PhysicalPolygonMirror.shape :=
  (dyad[t]).chart q ⟨t,rfl⟩

def packed : Packed t.val := (dyad[t]).packed q ⟨t,rfl⟩

def shapes : Shapes (D.chart q floor t) (D.packed q floor t) :=
  (dyad[t]).shapes q ⟨t,rfl⟩

def chain (d : Mesh t.val) : QG.Scalar.Microscopic.PhysicalPolygonCopyShapes.Chain d (D.shapes q floor t) :=
  (dyad[t]).chain q ⟨t,rfl⟩ d

theorem physical :
    ∃ (ι : Type) (_ : Countable ι)
        (A : QG.Scalar.Microscopic.PhysicalPolygonArmPatches.Allocation ι QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch)
        (i : ι) (hw : QG.Scalar.Microscopic.PhysicalPolygonRows.Windows t.val),
      D.chart q floor t = QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart A i hw frameHaar_uniform := by
  let := (dyad[t]).countable
  exact ⟨Fin n × Key active t.val.1, inferInstance, (dyad[t]).allocation,
    (q,⟨t,rfl⟩), (dyad[t]).window ⟨t,rfl⟩, rfl⟩

theorem key_laws (k : Fin (D.packed q floor t).n) :
    MemLp ((D.packed q floor t).key k) 2 volume ∧
    ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve t.val / 2) (2 * reserve t.val) →
      (D.packed q floor t).key k ζ = 0 := by
  let R := QG.Scalar.Microscopic.packedRadialKeys t.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos ((dyad[t]).margin ⟨t,rfl⟩))
  exact ⟨Lp.memLp (R.vector k), R.support k⟩

/-- On equal dyads the settings belong to different chart patches. On
different dyads of the same residue their TT windows are disjoint. -/
theorem separated : Pairwise fun s t => Separated (D.chart q floor s) (D.chart q floor t) := by
  intro s t hst
  by_cases hj : s.val.1 = t.val.1
  · have change_dyad (j : ℕ) (hj : first ≤ j) (ht : t.val.1 = j) :
        (D.chart q floor t).patch = ((D.dyad j hj).chart q ⟨t,ht⟩).patch := by
      subst j
      rfl
    left
    rw [change_dyad s.val.1 (floor s) hj.symm]
    exact (dyad[s]).allocation.patch_disjoint
      (show (q, (⟨s,rfl⟩ : Key active s.val.1)) ≠ (q, ⟨t,hj.symm⟩) from
        fun he => hst (congrArg (fun z => z.2.val) he))
  by_cases hc : colour D.positive s.val.1 = colour D.positive t.val.1
  · exact Or.inr ⟨_, _, QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.ttBand_one _,
      QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.ttBand_one _, D.bands s t (floor s) (floor t) hj hc⟩
  · exact Or.inl (((residueRegions D.period).patch_disjoint hc).mono
      ((dyad[s]).patch_subset q ⟨s,rfl⟩) ((dyad[t]).patch_subset q ⟨t,rfl⟩))

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {H : Barrier} {sys : Canonical.BH.System w f J H}

/-- Reindex the original grids by the physical active predicate. -/
def onSystem (h : active = Canonical.BH.IdleLaw.activeKey sys) :
    QG.Scalar.Microscopic.PhysicalShapeDyads.Family sys n :=
  installed (sys := sys) (h ▸ D)

theorem onSystem_floor (h : active = Canonical.BH.IdleLaw.activeKey sys) :
    (D.onSystem h).floor = first := rfl

/-- Equality includes the complete spent family outside the finite list
as well as every retained packed bin, on the original Haar probability. -/
theorem installed_key (h : active = Canonical.BH.IdleLaw.activeKey sys)
    (u : (D.onSystem h).Late) (same : t.val = u.val.val) :
    HEq (D.chart q floor t) ((D.onSystem h).chart frameHaar_uniform q u) ∧
    HEq (D.packed q floor t) ((D.onSystem h).packed q u) ∧
    HEq (D.shapes q floor t) ((D.onSystem h).shapes frameHaar_uniform q u) := by
  subst active
  have eq : t = u.val := Subtype.ext same
  subst t
  obtain ⟨chart, packed, shapes⟩ := Dyad.installed_key q (D.dyad _ u.property) ⟨u.val, rfl⟩
  exact ⟨heq_of_eq chart, heq_of_eq packed, shapes⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open ScalarModel ScalarModel.BH

set_option autoImplicit false

/-- The schedule and stopped price identify the full indexing predicate. -/
theorem active_eq {c : Constants} {x y : Realized c} {s : Schedule} (P : LineFlights x s)
    {w : Field y} {f : Factors y} {J : ℝ} {H : Barrier} {sys : Canonical.BH.System w f J H}
    (same : s = sys.clock.s) (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    P.active = Canonical.BH.IdleLaw.activeKey sys := by
  subst s
  funext t
  rw [active, price]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
