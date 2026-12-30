import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixImplicit

/-! A common graph aperture for the exact translated prepared charts. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

/-- At a fixed entrance the graph radius is common to all physical
translations of the exact prepared mesh. The remaining supplier is the
small order-six representative of the actual selected increment on the
pulled-back inputs. The output identifies the transported selected
auxiliary fields and keeps the order-six norm under the transport. -/
theorem regularEnergyPrepared_translated_graph
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d)
    (hBranch : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ ε > (0 : ℝ), ε ≤ d ∧
      ∀ x : Space3,
        let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
          (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
            (S.project (S.modes.vector p)))
        let U := {p | xNorm 6 (y p - DS.translate (-x) (A.y t)) < ε}
        let v := fun p => DS.translate x (y p)
        let η := fun p => coordinates 6 (v p) - coordinates 6 (A.y t)
        (∀ p ∈ U, ∃ u : AuxiliarySlot → ScalarCompletion 6, ‖u‖ < ε ∧
          phaseSixAuxiliary (A.a t) (η p, u) = A.solve t (v p)) →
        IsOpen U ∧ ∃ u : EuclideanSpace ℂ (Fin S.modes.d) → AuxiliarySlot → ScalarCompletion 6,
          ContDiffOn ℝ n u U ∧ ∀ p ∈ U,
            ‖u p‖ < ε ∧
            phaseSixAuxiliary (shiftAuxFields x (A.a t)) (η p, strongAuxiliaryShift x (u p)) =
              shiftAuxFields x (A.solve t (v p)) := by
  obtain ⟨Z, _, hZ, hGraph⟩ := continuationCentre_phaseSixStationaryGraph A t hC n hn
  obtain ⟨r, hr, hUnique⟩ := Metric.eventually_nhds_iff.mp hGraph
  obtain ⟨V, hV, hSmooth⟩ := hZ.contDiffOn (le_refl (n : ℕ∞ω)) (by simp)
  obtain ⟨r', hr', hIn⟩ := Metric.mem_nhds_iff.mp hV
  let ε := min d (min r r')
  have hε : 0 < ε := lt_min hd (lt_min hr hr')
  have hεd : ε ≤ d := min_le_left _ _
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hεr' : ε ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  have hy₀ := (A.lift t).2.1
  refine ⟨ε, hε, hεd, fun x => ?_⟩
  intro y U v η hNative
  have hSmallBranch : onBranch (A.y t) (A.a t) 6 ε B (A.solve t) :=
    ⟨hBranch.1, fun Y hY hNear => hBranch.2 Y hY (hNear.trans_le hεd)⟩
  obtain ⟨hU, hFree, hLocal⟩ := regularEnergyPrepared_translated_chart S D hL hy₀ hSmallBranch x
  have hRel (p : EuclideanSpace ℂ (Fin S.modes.d)) (hp : p ∈ U) : ‖η p‖ < ε := by
    have h := hLocal p hp
    change ‖coordinates 6 (v p) - coordinates 6 (A.y t)‖ < ε
    rw [← coordinates_sub (h.1 6) (hy₀ 6)]
    exact (coordinates_norm_le_xNorm (x_sub (h.1 6) (hy₀ 6))).trans_lt h.2.1
  have hη : ContDiff ℝ n η := (hFree.sub contDiff_const).of_le (by simp)
  refine ⟨hU, Z ∘ η, hSmooth.comp hη.contDiffOn (fun p hp => hIn ?_), ?_⟩
  · rw [mem_ball, dist_zero_right]
    exact (hRel p hp).trans_le hεr'
  · intro p hp
    obtain ⟨u, hu, huEq⟩ := hNative p hp
    have hNear : (η p,u) ∈ ball (0 : StrongPhaseSixParameter) r := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨(hRel p hp).trans_le hεr, hu.trans_le hεr⟩
    have hCoord : coordinates 6 (A.y t) + η p = coordinates 6 (v p) := by
      dsimp only [η]
      abel
    have hSame : Z (η p) = u := by
      apply (hUnique hNear (v p) (hLocal p hp).1 hCoord).mpr
      rw [huEq]
      intro w hw
      obtain ⟨w', rfl⟩ := exists_testAux hw
      exact stationary_compact_weak_zero (hLocal p hp).2.2.1 (hLocal p hp).1 w' hw
    change ‖Z (η p)‖ < ε ∧ _
    rw [hSame]
    refine ⟨hu, ?_⟩
    rw [← huEq]
    simp only [Function.comp_apply, hSame, phaseSixAuxiliary, shiftAuxFields_add,
      nativeAuxiliaryIncrement_shift]

end QG.Scalar.Fields
