import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsGraph
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedStrongIncrement

/-! Exact selected-branch identification on full prepared annular charts. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)
open QG.Geometry (Orders)

set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

/-- The selected order-six increment is always represented with a uniform
finite bound on every translated prepared chart. Entry into the smaller
implicit-uniqueness ball is equivalent to equality of the selected fields
with the canonical stationary graph on that very chart. The radius and
graph are chosen once before the physical translation. -/
theorem regularEnergyPrepared_selected_stationaryGraph_iff
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) {d : ℝ} {B : ℕ → ℝ}
    (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (n : ℕ) (hn : n ≠ 0) :
    ∃ e > (0 : ℝ), e ≤ d ∧ ∃ ε > (0 : ℝ),
      ∃ Z : Phase → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
      ∀ x : Space3,
        let y := fun p : EuclideanSpace ℂ (Fin S.modes.d) => dilatedEnergy L
          (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
            (S.project (S.modes.vector p)))
        let U := {p | xNorm 6 (y p - DS.translate (-x) (A.y t)) < e}
        let v := fun p => DS.translate x (y p)
        let η := fun p => coordinates 6 (v p) - coordinates 6 (A.y t)
        IsOpen U ∧ ContDiffOn ℝ n (Z ∘ η) U ∧
        ∀ p ∈ U,
          ‖Z (η p)‖ < ε ∧
          (∃ u : AuxiliarySlot → ScalarCompletion 6,
            ‖u‖ ≤ (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) *
              (2 * max (B 0) 0) ∧
            phaseSixAuxiliary (A.a t) (η p,u) = A.solve t (v p)) ∧
          ((∃ u : AuxiliarySlot → ScalarCompletion 6, ‖u‖ < ε ∧
              phaseSixAuxiliary (A.a t) (η p,u) = A.solve t (v p)) ↔
            phaseSixAuxiliary (A.a t) (η p,Z (η p)) = A.solve t (v p)) := by
  obtain ⟨Z, h0, hZ, hGraph⟩ := continuationCentre_phaseSixStationaryGraph A t hC n hn
  obtain ⟨r, hr, hUnique⟩ := Metric.eventually_nhds_iff.mp hGraph
  obtain ⟨V, hV, hSmooth⟩ := hZ.contDiffOn (le_refl (n : ℕ∞ω)) (by simp)
  have hContinuous := hZ.continuousAt
  let ε := min d r / 2
  have hε : 0 < ε := half_pos (lt_min hd hr)
  have hεd : ε ≤ d := (half_le_self (lt_min hd hr).le).trans (min_le_left _ _)
  have hεr : ε ≤ r := (half_le_self (lt_min hd hr).le).trans (min_le_right _ _)
  have hImage : ∀ᶠ η in 𝓝 (0 : Phase), ‖Z η‖ < ε := by
    have H := hContinuous.eventually (ball_mem_nhds (Z 0) hε)
    simpa only [h0, mem_ball, dist_zero_right] using H
  obtain ⟨ρ, hρ, hSmall⟩ := Metric.eventually_nhds_iff.mp (hImage.and hV)
  let e := min ε ρ
  have he : 0 < e := lt_min hε hρ
  have hed : e ≤ d := (min_le_left _ _).trans hεd
  have her : e ≤ r := (min_le_left _ _).trans hεr
  have hSelected (η : Phase) (hη : ‖η‖ < e) :
      ‖Z η‖ < ε ∧ η ∈ V := hSmall (by
        rw [dist_zero_right]
        exact hη.trans_le (min_le_right _ _))
  have hy₀ := (A.lift t).2.1
  refine ⟨e,he,hed,ε,hε,Z,h0,hZ,fun x => ?_⟩
  intro y U v η
  have hSmallChart : onBranch (A.y t) (A.a t) 6 e B (A.solve t) :=
    ⟨chart.1, fun Y hY hYNear => chart.2 Y hY (hYNear.trans_le hed)⟩
  obtain ⟨hU,hFree,hLocal⟩ := regularEnergyPrepared_translated_chart S D hL hy₀ hSmallChart x
  have hRel (p : EuclideanSpace ℂ (Fin S.modes.d)) (hp : p ∈ U) : ‖η p‖ < e := by
    have h := hLocal p hp
    change ‖coordinates 6 (v p) - coordinates 6 (A.y t)‖ < e
    rw [← coordinates_sub (h.1 6) (hy₀ 6)]
    exact (coordinates_norm_le_xNorm (x_sub (h.1 6) (hy₀ 6))).trans_lt h.2.1
  have hη : ContDiff ℝ n η := (hFree.sub contDiff_const).of_le (by simp)
  refine ⟨hU, hSmooth.comp hη.contDiffOn (fun p hp => (hSelected (η p) (hRel p hp)).2),
    fun p hp => ?_⟩
  have hLoc := hLocal p hp
  have hCoord : coordinates 6 (A.y t) + η p = coordinates 6 (v p) := by
    dsimp only [η]
    abel
  have hFinite := onBranch_phaseSixAuxiliary_increment chart hy₀ hd hLoc.1
    (hLoc.2.1.trans_le hed)
  have hSmallZ : ‖Z (η p)‖ < ε := (hSelected (η p) (hRel p hp)).1
  refine ⟨hSmallZ, hFinite, ?_⟩
  constructor
  · rintro ⟨u, hu, hRep⟩
    have hNear : (η p,u) ∈ ball (0 : StrongPhaseSixParameter) r := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨(hRel p hp).trans_le her, hu.trans_le hεr⟩
    have hSame : Z (η p) = u := by
      apply (hUnique hNear (v p) hLoc.1 hCoord).mpr
      rw [hRep]
      intro w hw
      obtain ⟨w', rfl⟩ := exists_testAux hw
      exact stationary_compact_weak_zero hLoc.2.2.1 hLoc.1 w' hw
    rw [hSame]
    exact hRep
  · exact fun hRep => ⟨Z (η p), hSmallZ, hRep⟩

end QG.Scalar.Fields
