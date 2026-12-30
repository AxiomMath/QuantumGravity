import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedOrbit
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedScore

/-! The compact-stage filter and its omitted bare-weight bound on the original sorted tape. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table actualAt translated translatedOrbit)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

/-- The original key passes exactly the finite hypotheses of compact Page coverage. -/
def VisitRetained (T : Table B) (i : Bool) (R : ℝ) (S : CompactDesign)
    (radius b m cap : ℝ) (a : Live B) : Prop :=
  let P := T.atKey a
  let M := a.val.2.1
  |(origin B.Y i R + opens a.val) / R ^ 3 - sourceEnd B.pair i| ≤ radius ∧
  |visitTimeScale P / R ^ 3 - 1| ≤ radius ∧ VisitDesignFit S P ∧
  mass a.val P.initial ≤ 2 * M ∧ P.d.x₀ + 2 * S.margin ≤ b ∧
  m ≤ mass a.val P.initial / M ∧
  ∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap

/-- Filter the canonical settings using the same key for every visit test. -/
def visitRetainedKeys (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) : Finset (Live B) :=
  Z.settings.filter (VisitRetained T i R S radius b m cap)

theorem mem_visitRetainedKeys (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) (a : Live B) :
    a ∈ visitRetainedKeys Z S radius b m cap ↔
      a ∈ Z.settings ∧ VisitRetained T i R S radius b m cap a :=
  Finset.mem_filter

/-- For the bare launch, retain the canonical acquisition time and actual occupied field. -/
def visitBareLaunch (Occ : QG.Canonical.BH.Occupation B) (i : Bool) (h : R ≥ Occ.first) :
    x.H.E :=
  actualAt Occ i h (startTime B R) (ket 0)

/-- The same-key launch weight on a finite list of canonical settings. -/
def visitLaunchWeight (L : Chart D) (Occ : QG.Canonical.BH.Occupation B) (i : Bool)
    (h : R ≥ Occ.first) (K : Finset (Live B)) : ℝ :=
  ∑ a ∈ K, ‖(D.sigma a.val.1).P (visitKeyEvent a)
    (L.initial a.val.1 (lateInput f (visitBareLaunch Occ i h)))‖ ^ 2

/-- The comparison weight uses the positive late slices of the translated
orbit at the actual date of collection. -/
def visitTranslatedWeight (Z : Sorted N Occ i h) (K : Finset (Live B)) : ℝ :=
  ∑ a ∈ K, ‖visitPositiveSlice L a (translated Occ i h a.val.1 Z.col (ket 0))‖ ^ 2

/-- A launch event with high measured mass excludes only small launch
weight when its tags pass the compact tests at every matching tape key. -/
theorem visitLaunchWeight_excluded_le (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) {G : Set Tag} {loss : ℝ}
    (hG : 1 - loss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real G)
    (hgood : ∀ l ∈ G, ∀ a ∈ Z.settings, key l = a.val → VisitRetained T i R S radius b m cap a) :
    visitLaunchWeight L Occ i h (Z.settings \ visitRetainedKeys Z S radius b m cap) ≤ loss := by
  have hnorm : ‖visitBareLaunch Occ i h‖ ≤ 1 := by
    change ‖((Occ.cols i R h).atTime (startTime B R)) (ket 0)‖ ≤ 1
    rw [((Occ.cols i R h).atTime (startTime B R)).norm_map]
    exact ((EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0).le
  apply visit_launch_excluded_le L _ (fun a _ => a.property.1.1) _ hnorm hG
  apply Set.disjoint_left.mpr
  intro l hl hk
  change key l ∈ ↑((Z.settings \ visitRetainedKeys Z S radius b m cap).image Subtype.val) at hk
  obtain ⟨a, ha, hkey⟩ := Finset.mem_image.mp hk
  obtain ⟨hset, hexcl⟩ := Finset.mem_sdiff.mp ha
  exact hexcl ((mem_visitRetainedKeys Z S radius b m cap a).mpr ⟨hset, hgood l hl a hset hkey.symm⟩)

/-- The single collection estimate needed from the translated comparison
is an upper bound by the same omitted-key launch weight plus leakage. -/
theorem visitRetained_bareWeight_le (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) {loss leakage err : ℝ}
    (he : 0 ≤ err)
    (hOrbit : translatedOrbit D Occ i h Z.col err 0 (ket 0))
    (hlaunch : visitLaunchWeight L Occ i h (Z.settings \ visitRetainedKeys Z S radius b m cap) ≤ loss)
    (htransfer : let K := Z.settings \ visitRetainedKeys Z S radius b m cap
      visitTranslatedWeight Z K ≤ visitLaunchWeight L Occ i h K + leakage) :
    (∑ a ∈ Z.settings \ visitRetainedKeys Z S radius b m cap, Z.bareWeight a) ≤
      (Real.sqrt (loss + leakage) + err) ^ 2 :=
  (excluded_bareWeight_le_opened Z _).trans
    (visit_opened_sum_le_of_translatedOrbit Z _ he hOrbit
      (htransfer.trans (add_le_add_left hlaunch leakage)))

end QG.Scalar.Microscopic.PhysicalCutCenter
