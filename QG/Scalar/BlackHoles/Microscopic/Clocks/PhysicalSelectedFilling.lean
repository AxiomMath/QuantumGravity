import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryFillingFamily
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedBodyWidth
import QG.Scalar.BlackHoles.Microscopic.Clocks.SignedFullEntrance

/-! Carry the physical shell rank and aperture on the same rounded
design and signed dyad that pass the entrance tests. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Records (refiningMesh)
open QG.Canonical.BH.IdleLaw (Live Opening)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedFilling

open PhysicalStationaryOpening (StageDesign SignedTail EarlyRoundedDefaults)
open PhysicalSelectedBodyWidth (width filling_le_half_width)
open PhysicalStationaryLevelFilling (MeshFilling exists_eventually_meshFilling)

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}

/-- At a fixed mesh rate, the actual shell rank, collar and occupation
bound are chosen before the signed dyad and before any graph orders. -/
structure StageFilling (B : QG.Canonical.BH.System w f J F) (p : Body.Calibration b)
    (τ : ℝ) (k : ℕ) where
  rate : ℝ
  count : ℝ
  exteriorRadius : ℝ
  bound : ℕ → ℝ
  rate_lt : (refiningMesh k).rate < rate
  count_pos : 0 < count
  exteriorRadius_pos : 0 < exteriorRadius
  exteriorRadius_lt : exteriorRadius < dagger b.b
  bound_nonneg : ∀ n, 0 ≤ bound n
  eventual : ∀ᶠ j : ℕ in atTop, ∀ key : Live B, key.val.1 = j →
    ∀ P : Opening B key.val, P.d.rate ≤ (refiningMesh k).rate →
    ∀ C ≥ max 2 count, Nonempty (MeshFilling p P τ C rate count exteriorRadius bound)

/-- Select the installed filling parameters for each original stage.
The rate comparison stays strict for every finite refining mesh. -/
theorem exists_stageFillings (p : Body.Calibration b) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) :
    Nonempty (∀ k, StageFilling B p τ k) := by
  have h (k : ℕ) := exists_eventually_meshFilling (B := B) p hτ hτ' (refiningMesh k).positive.2.2.2.2.2.2
  choose rate count ext bd hr hc he hb hbd hReady using h
  exact ⟨fun k => ⟨rate k, count k, ext k, bd k, hr k, hc k, he k, hb k, hbd k, hReady k⟩⟩

variable {τ : ℝ} {k : ℕ} (W : StageFilling B p τ k)

/-- The readiness check uses the original mesh design, including its
particular port and body width. -/
def StageFilling.Ready (D : StageDesign) (j : ℕ) : Prop :=
  PhysicalSelectedBodyWidth.Ready B τ k D W.count j ∧
    ∀ key : Live B, key.val.1 = j → ∀ P : Opening B key.val,
      P.d.rate ≤ (refiningMesh k).rate →
      Nonempty (MeshFilling p P τ (width k D W.count / 2)
        W.rate W.count W.exteriorRadius W.bound)

theorem StageFilling.eventually_ready (hτ : 0 < τ) (hτ' : τ ≤ 1) (D : StageDesign) :
    ∀ᶠ j in atTop, W.Ready D j := by
  filter_upwards [PhysicalSelectedBodyWidth.eventually_ready (B := B) p hτ hτ' k D W.count,
    W.eventual] with j hGeom hFill
  exact ⟨hGeom, fun key hKey P hRate => hFill key hKey P hRate _ (filling_le_half_width k D W.count)⟩

private theorem exists_uniform_stageFilling (p : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (k : ℕ) :
    ∃ floor : StageDesign → ℕ, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
      (B : QG.Canonical.BH.System w f J F),
      ∃ W : StageFilling B p τ k, ∀ D j, floor D ≤ j → W.Ready D j := by
  obtain ⟨rate, count, ext, bd, hr, hc, he, hb, hbd, hFill⟩ :=
    PhysicalStationaryLevelFilling.exists_uniform_meshFilling (x := x) p hτ hτ'
      (refiningMesh k).positive.2.2.2.2.2.2
  have hGeometry (D : StageDesign) := PhysicalSelectedBodyWidth.eventually_ready_uniform (x := x)
    p hτ (hτ'.trans (by norm_num)) k D count
  choose floor hFloor using fun D => eventually_atTop.mp (hFill.and (hGeometry D))
  refine ⟨floor, fun B => ?_⟩
  let W : StageFilling B p τ k :=
    ⟨rate, count, ext, bd, hr, hc, he, hb, hbd,
      hFill.mono fun _ h key hKey P hRate C hC => h key hKey P hRate C hC⟩
  refine ⟨W, fun D j hj => ⟨(hFloor D j hj).2 B, ?_⟩⟩
  intro key hKey P hRate
  exact (hFloor D j hj).1 key hKey P hRate _ (filling_le_half_width k D count)

/-- The family of stage shells can be chosen before the physical clock
and before the design tests. Its dyad thresholds depend only on the
stage and its design, uniformly over the systems on this carrier. -/
theorem exists_uniform_stageFillings (p : Body.Calibration b)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) :
    ∃ floor : ℕ → StageDesign → ℕ,
      ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F),
        ∃ W : ∀ k, StageFilling B p τ k, ∀ k D j, floor k D ≤ j → (W k).Ready D j := by
  choose floor hFloor using fun k => exists_uniform_stageFilling (x := x) p hτ hτ' k
  refine ⟨floor, fun B => ?_⟩
  choose W hW using fun k => hFloor k B
  exact ⟨W, hW⟩

variable {A q : ℝ} {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}

/-- The filling now lives on the actual signed table opening, at its
original dimension. This keeps all parameters available for the common
interior event. -/
theorem table_meshFilling
    (V : ∀ k, StageFilling B p τ k) (S : SignedTail.{u} B A q gap δ hmesh ready)
    (defaults : EarlyRoundedDefaults S.tail) {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hf : charts.floor ≤ B.clock.s.floor) (key : Live B)
    (hlate : S.tail.floor ≤ key.val.1)
    (hReady : let k := S.tail.stage key.val.1; (V k).Ready (S.design k) key.val.1) :
    let k := S.tail.stage key.val.1
    let W := V k
    let C := width k (S.design k) W.count
    let P := (S.family defaults charts copy hf).table.atKey key
    Nonempty (MeshFilling p P τ (C / 2) W.rate W.count W.exteriorRadius W.bound) := by
  dsimp only
  apply hReady.2 key rfl
  rw [S.table_opening defaults charts copy hf key hlate]
  exact le_of_eq rfl

end QG.Scalar.Microscopic.PhysicalSelectedFilling
