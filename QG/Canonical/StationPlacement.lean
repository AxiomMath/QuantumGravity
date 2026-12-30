import QG.Canonical.Faces
import QG.ScalarModel.PilotTests

/-! Geometry and prefix gates for the occupied station trial of Volume III. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal Classical
namespace QG.Canonical.StationPlacement

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

variable {c : Constants} {x : Realized c} {e : Background x}
variable {b : ℝ} {z : Label}

/-- A fixed tile label in the affine face coordinate, shared by all programs. -/
structure Cell where
  lower : ℝ
  center : ℝ
  upper : ℝ
  ordered : lower < center ∧ center < upper

def Cell.range (I : Cell) := Set.Icc I.lower I.upper

def hits (D : Diamond e b z) (I : Cell) : Set ℝ :=
  {r | r ∈ Set.Ioo 0 D.rim ∧ D.affine r ∈ I.range}

def date (D : Diamond e b z) (r : ℝ) := (D.q (0,r)).1

/-- Actual ADM dates are evaluated on the null face through the tile. -/
def Window (D : Diamond e b z) (I : Cell) (width t σ : ℝ) : Prop :=
  I.range ⊆ Set.Ioo 0 D.B ∧ I.upper - I.lower ≤ width ∧
  (∃ r ∈ hits D I, D.affine r = I.center) ∧
  ∃ ε > (0 : ℝ), ∀ r ∈ hits D I,
    t + σ + ε ≤ date D r ∧ date D r - (t-σ) ≤ width

def direction (y : Space3) : Space3 := ‖y‖⁻¹ • y

/-- A compact representative has clearance within the angular disk and the
physical diamond. Its distance to its own tile is measured in ADM coordinates. -/
def layerWithin (D : Diamond e b z) (U : Set Four) (R : Set ℝ)
    (O : Disk) (width ε : ℝ) : Set Four :=
  {p | Metric.ball p ε ⊆ U ∧ p.2 ≠ 0 ∧
    Metric.ball (direction p.2) ε ⊆ O.region ∧
    ∃ r ∈ R, let q := radialMap D.q (0,r) (direction p.2)
             dist p q ≤ width}

def layer (D : Diamond e b z) (R : Set ℝ) (O : Disk) (width ε : ℝ) : Set Four :=
  layerWithin D D.domain R O width ε

def slice (D : Diamond e b z) (R : Set ℝ) (O : Disk) (width ε t : ℝ) : Set Space3 :=
  (fun y => (t,y)) ⁻¹' layer D R O width ε

/-- Value and time derivative of the metric/scalar representative on an ADM slice. -/
def sliceJets (v : Source) (t : ℝ) (U : Set Space3) : Prop :=
  tsupport (fun y => v.1 (t,y)) ⊆ U ∧ tsupport (fun y => v.2 (t,y)) ⊆ U ∧
  tsupport (fun y => deriv (fun s => v.1 (s,y)) t) ⊆ U ∧
  tsupport (fun y => deriv (fun s => v.2 (s,y)) t) ⊆ U

/-- A compact Ward source and its causal propagator identify the same
commanded axis by the initial Cauchy pairing, before dilation and restoration. -/
def LocalAxis (D : Diamond e b z) (S : History → Tangent) (I : Cell) (O : Disk)
    (width L t σ : ℝ) (A : Amp) : Prop :=
  ∃ ε > (0 : ℝ), ∃ J f, completeIn D J ∧ Amplitude f ∧ initialDual D J f ∧
    A =ᵐ[volume] dilate L ((S [(z,t)]).direct f) ∧
    ∃ R V, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J V false ∧
      ∀ u ∈ Set.Icc (t-σ) (t+σ),
        sliceJets (V-R) u (slice D (hits D I) O width ε u)

/-- A support envelope in fixed laboratory coordinates at each command date. -/
abbrev Footprint := ℝ → Set Space3

/-- The fixed support lies in the regular collar and near its marked face tile. -/
def fits (D : Diamond e b z) (U : Set Four) (R : Set ℝ) (O : Disk)
    (width : ℝ) (dates : Set ℝ) (K : Footprint) : Prop :=
  ∃ ε > (0 : ℝ), ∀ t ∈ dates,
    t ∈ D.slab ∧ K t ⊆ (fun y => (t,y)) ⁻¹' layerWithin D U R O width ε

/-- The predicted geometry supplies the source. The frozen footprint contains
its Cauchy jets throughout the command. -/
structure CompactAxis (D : Diamond e b z) (S : History → Tangent) (L t σ : ℝ) where
  axis : Amp
  footprint : Footprint
  compact : ∀ u ∈ Set.Icc (t-σ) (t+σ), IsCompact (footprint u)
  source : ∃ J f, completeIn D J ∧ Amplitude f ∧ initialDual D J f ∧
    axis =ᵐ[volume] dilate L ((S [(z,t)]).direct f) ∧
    ∃ R V, Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J V false ∧
      ∀ u ∈ Set.Icc (t-σ) (t+σ), sliceJets (V-R) u (footprint u)

open QG.ScalarModel.Stations

/-- Fixed, executed pilot axes have to fit the collar on the geometry under
test, independently of the last pilot estimate. -/
def ArmSupport (D : Diamond e b z) (O : Disk) (width : ℝ) {w : Field x} {L : ℝ}
    (a : Arm w L) : Prop :=
  ∃ ε > (0 : ℝ), ∀ t ∈ tsupport a.h, ∃ v : Label,
    a.axis t =ᵐ[volume] amplitude c.hbar v ∧
    SliceSupport v.1 (slice D (Set.Ioc 0 D.rim) O width ε t) ∧
    SliceSupport v.2 (slice D (Set.Ioc 0 D.rim) O width ε t)

/-- Before a command begins, all earlier selected commands and the current
command must have passed their gate. Omitted stations consume their slots. -/
def enabled {I : Type*} (earlier : I → I → Prop) (selected allow : I → Prop) (i : I) : Prop :=
  selected i ∧ allow i ∧ ∀ j, earlier j i → selected j → allow j

theorem disabled_after {I : Type*} {earlier : I → I → Prop} {selected allow : I → Prop}
    {i j : I} (hij : earlier i j) (hs : selected i) (hv : ¬allow i) :
    ¬enabled earlier selected allow j :=
  fun hj => hv (hj.2.2 i hij hs)

/-- The effect of a retained decision in the classical output register. -/
def recordEffect {I : Type} [Fintype I] (bad : I → Prop) : Op (Register I) :=
  ∑ r, if bad r then diag r else 0

theorem recordEffect_apply {I : Type} [Fintype I] (bad : I → Prop) (r : I) :
    recordEffect bad (ket r) = if bad r then ket r else 0 := by
  have hket (i j : I) : ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  have entry (j : I) : (if bad j then diag j else 0 : Op (Register I)) (ket r) =
      if j = r then (if bad r then ket r else 0) else 0 := by
    by_cases hj : j = r
    · subst j
      by_cases hb : bad r
      · simp [hb, diag, mu, outer, ket]
      · simp [hb]
    · by_cases hb : bad j
      · simp [hb, hj, diag, mu, outer, hket]
      · simp [hb, hj]
  simp [recordEffect, sum_apply, entry]

theorem prefixRecord_nested (r : Record) {i j : Fin 6} (h : j ≤ i) :
    prefixRecord (prefixRecord r i) j = prefixRecord r j := by
  funext l
  by_cases hl : l < j
  · simp [prefixRecord, hl, hl.trans_le h]
  · simp [prefixRecord, hl]

end QG.Canonical.StationPlacement
