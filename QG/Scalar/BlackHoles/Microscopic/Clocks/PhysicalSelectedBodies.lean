import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedFilling
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledFillingBodies
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCommonStageInterior

/-! The actual filling, hard shell and stored partner of the common
signed selection. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedBodies

open PhysicalSelectedFilling (StageFilling table_meshFilling)
open PhysicalSelectedBodyWidth (width width_gt_ports opening_bounds)
open PhysicalCommonStageInterior (Fixed exists_fixed)
open PhysicalStationaryOpening (StageDesign SignedTail FullSignedTail EarlyRoundedDefaults)
open PhysicalInstalledFillingBodies (Installed exists_installed)

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {τ A q : ℝ}
  {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  (W : ∀ k, StageFilling B p τ k)

/-- On each candidate mesh choose one localized hard family, then retain
its graph test and the literal filling through the original signed choice. -/
theorem exists_fullSignedTail_with_bodies
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q)
    (hδ : ∀ k, 0 < δ k) (hgap : ∀ k, 0 < gap k)
    (supply : PhysicalStationaryOpening.FullSignedStageSupply.{u} B A gap hmesh)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j) :
    ∃ S : FullSignedTail.{u} B A q gap δ hmesh ready,
      ∃ V : ∀ k, Fixed B p τ k (S.signed.design k)
          (W k).rate (W k).count (W k).exteriorRadius (W k).bound,
        ∀ j ≥ S.signed.tail.floor, let k := S.signed.tail.stage j
          (W k).Ready (S.signed.design k) j ∧ (V k).Ready j := by
  let V (k : ℕ) (D : StageDesign) := Classical.choice <|
    exists_fixed (B := B) p k D hτ hτ' (W k).count_pos.le
      (W k).exteriorRadius_pos (W k).exteriorRadius_lt (rate := (W k).rate) (bd := (W k).bound)
  have h (k : ℕ) (D : StageDesign) :
      ∀ᶠ j in atTop, (W k).Ready D j ∧ (V k D).Ready j :=
    ((W k).eventually_ready hτ (hτ'.trans (by norm_num)) D).and ((V k D).eventually_ready hτ hτ')
  obtain ⟨S, hS⟩ := PhysicalStationaryOpening.exists_fullSignedTail_with_design hA hq hδ hgap supply hReady
    (fun D k j => (W k).Ready D j ∧ (V k D).Ready j) (fun k D _ => h k D)
  exact ⟨S, fun k => V k (S.signed.design k), hS⟩

/-- The normalized filling and the localized shell give actual base and
stored axes, on the selected opening with its own partner frame. -/
theorem table_installed
    (S : SignedTail.{u} B A q gap δ hmesh ready)
    (V : ∀ k, Fixed B p τ k (S.design k) (W k).rate (W k).count
      (W k).exteriorRadius (W k).bound)
    (defaults : EarlyRoundedDefaults S.tail) {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hf : charts.floor ≤ B.clock.s.floor) (key : Live B)
    (hlate : S.tail.floor ≤ key.val.1)
    (hReady : let k := S.tail.stage key.val.1
      (W k).Ready (S.design k) key.val.1 ∧ (V k).Ready key.val.1)
    (hfactors : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048)) :
    let k := S.tail.stage key.val.1
    let C := width k (S.design k) (W k).count
    let P := (S.family defaults charts copy hf).table.atKey key
    ∃ M : PhysicalStationaryLevelFilling.MeshFilling p P τ (C / 2)
        (W k).rate (W k).count (W k).exteriorRadius (W k).bound,
      ∃ hr : 1 < C ∧ τ ∈ Ioc 0 (1/2048), Nonempty (Installed M hfactors hr (V k).hard) := by
  let k := S.tail.stage key.val.1
  let D := S.design k
  let C := width k D (W k).count
  have hC : 1 < C := (by norm_num : (1 : ℝ) < 392).trans (width_gt_ports k D (W k).count)
  obtain ⟨M⟩ := table_meshFilling W S defaults charts copy hf key hlate hReady.1
  obtain ⟨hPorts, hMesh, _⟩ := opening_bounds (S.family defaults charts copy hf)
    (S.tail.select key hlate).val (S.family_input defaults charts copy hf key hlate) (W k).count
  exact ⟨M, ⟨hC, hτ⟩, exists_installed M hfactors ⟨hC, hτ⟩ (by linarith)
    (hReady.1.1.keys key rfl).2 hPorts hMesh (V k).hard_physical⟩

end QG.Scalar.Microscopic.PhysicalSelectedBodies
