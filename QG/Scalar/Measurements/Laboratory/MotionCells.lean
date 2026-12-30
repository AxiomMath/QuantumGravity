import QG.Scalar.Measurements.Laboratory.CellExchange
import QG.Scalar.Measurements.Laboratory.CellFit
import QG.Scalar.Measurements.Laboratory.PatchWaves
import QG.Scalar.Measurements.Laboratory.RadialCells
import QG.Scalar.Measurements.Laboratory.ElementaryPlacement

/-! Cellwise exchange, and the full kinetic graph after the selected
regular and radial maps. The norm estimate includes the component
perpendicular to the announced laboratory space. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness Canonical.RadialDelay
open Canonical.BodyPlacement (Supported)
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding (normalizedOrdinaryKinetic)
open Canonical.BindingRanges (Vacancy stripWindow)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)
    {j l : ℕ}

/-- One compressed component enters a five- or six-leg scalar patch at the
same edge, with the full multiplicity of that component. -/
theorem motion_part (hj : Y.start ≤ j) (hl : l ∈ (G j hj).cells) (v : completedHilbert.E) :
    let w := Y.motion G (Y.part M j hj l v)
    (Patches.patch (base c) M (j,l)).reads w ∧
      (normalizedOrdinaryKinetic (base c)).P (M.cell l) w = w ∧
      Supported (base c) w (fun n k _ =>
        (n = 5 ∨ n = 6) ∧ Body.energy c k ∈ M.cell l) := by
  let a : Y.Slot G := ⟨(j,l), hj, hl⟩
  let u : (Y.source G a).space := ⟨Y.part M j hj l v, v, rfl⟩
  have e : Y.motion G (Y.part M j hj l v) =
      QG.Scalar.Binding.BindingPhysicalInsert.embedding (Y.target G a) (Y.source G a) u :=
    Y.motion_source G a u
  dsimp only
  rw [e]
  exact ⟨Y.target_reads G a u, Patches.kinetic M (j,l) ((G j hj).high hl) (Y.source G a) u,
    Patches.waves M (j,l) ((G j hj).high hl) (Y.source G a) u⟩

theorem motion_swap : Y.Swap (Y.motion G) := by
  refine ⟨Y.motion_involutive G, ?_, Y.motion_fixes G⟩
  intro j v
  by_cases hj : Y.start ≤ j
  · have hSum : ∑ l ∈ (G j hj).cells, Y.part M j hj l v = Y.cut j v :=
      (Y.request j hj).sum_pieces (Y.cutStar j) M (G j hj) v
    erw [← hSum, map_sum]
    apply Patches.supported_sum
    intro l hl n
    filter_upwards [(Y.motion_part G hj hl v).2.2 n] with k hk a ha
    obtain ⟨hn, he⟩ := hk a ha
    exact ⟨hn, (G j hj).within l hl he⟩
  · erw [show Y.cut j = 0 from dite_eq_right hj, zero_apply, map_zero]
    intro n
    filter_upwards [wave_zero completedSectors n] with k hk a ha
    exact (ha (congrFun hk a)).elim

/-- The original placement has no action on the forty labelled inputs.
The regular and radial maps keep the images in the same upper cells. -/
theorem motion_fit (r : Registration c) (V₀ W : Unitary completedHilbert completedHilbert)
    (hp : r.F.placement.map = V₀.trans (Y.motion G))
    (hw : r.F.regular.map.trans r.F.radial.map = W)
    (hs : ∀ᶠ j in atTop, ∀ v, V₀ (Y.cut j v) = Y.cut j v)
    (hc : ∀ᶠ i : ℕ in atTop, ∀ (V : Vacancy (base c) (stripWindow i)) (v : completedHilbert.E),
      V.reads v → ∀ l : ℕ, (normalizedOrdinaryKinetic (base c)).P (M.cell l) v = v →
        (normalizedOrdinaryKinetic (base c)).P (M.cell l) (W v) = W v) :
    Y.fit r := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have hWord : QG.Scalar.Integration.registeredPrincipalProduct r.factors = (V₀.trans (Y.motion G)).trans W := by
    rw [← hp, ← hw]
    rfl
  filter_upwards [hs, Bins.eventually_high M N] with j hFix hHigh hj
  rw [hWord]
  apply (Y.request j hj).priorFit_of_cells (x := base c) (Y.cutStar j) (G j hj)
  intro l hl v
  have hFixed : V₀ (Y.part M j hj l v) = Y.part M j hj l v := by
    obtain ⟨u, hu⟩ := Y.part_below M j hj l (show Y.part M j hj l v ∈ (Y.part M j hj l).range
      from ⟨v,rfl⟩)
    change Y.cut j u = Y.part M j hj l v at hu
    rw [← hu, hFix]
  obtain ⟨hRead,hCell,_⟩ := Y.motion_part G hj hl v
  have hMap := hN _ (hHigh (G j hj) l hl) _ _ hRead l hCell
  change (normalizedOrdinaryKinetic (base c)).P (M.cell l)
    (W (Y.motion G (V₀ (Y.part M j hj l v)))) = W (Y.motion G (V₀ (Y.part M j hj l v)))
  rw [hFixed]
  exact hMap

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
