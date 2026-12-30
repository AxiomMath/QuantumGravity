import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingEndpointGeometry

/-! One stationary compact footprint pays the ray motion over each full powered switch. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Canonical Canonical.PilotSettings Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open private bumpDates_radius from QG.Scalar.Measurements.Survey.Rim.PilotChosenSchedule

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center}

theorem SeedPilotAnnulus.scheduled_support_close (J : SeedPilotAnnulus B)
    {θ : Param} (hθ : θ ∈ closedBall center B.r)
    {D : Design} {κ : Fin 6 → ℝ} {N : ℕ} {t₀ C : ℝ} (hN : 0 < N)
    (A : PilotChosenSchedule D κ N t₀ C) (ht₀ : t₀ ≤ J.T)
    {i : Fin 6} (hi : 2 ≤ i.val) {y p : ℝ → Space3}
    (hRay : ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p)
    (hAnn : ∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi)
    {S : Set Space3} (hS : IsCompact S) {R ℓ : ℝ} (hR : ∀ q ∈ S, ‖q‖ ≤ R)
    (hWidth : (2*J.M)*D.width i ≤ D.depth/16) (hScale : |ℓ| *R ≤ D.depth/(16*N)) :
    ∀ side, let date := pilotChosenGrazingDate t₀ i side
      let Y := grazingDilatedSupport S (y date) ℓ
      IsCompact Y ∧ ∀ t ∈ bumpDates (D.endBump N i) date, ∀ q ∈ Y,
        dist q (y t) ≤ D.depth/(8*N) := by
  let j := J.charts θ hθ
  have hEq := J.charts_eq θ hθ
  obtain ⟨hT,hlo,hhi,_,hM,_,hv,hShift⟩ := hEq
  have hTj : t₀ ≤ j.T := hT.symm ▸ ht₀
  have hAnn' (t : ℝ) (ht : t ∈ Icc 0 t₀) : ‖y t‖ ∈ Ioo j.lo j.hi := by
    rw [hlo,hhi]
    exact hAnn t ht
  have hV (t : ℝ) (ht : t ∈ Icc 0 t₀) : |j.V t ‖y t‖| ≤ j.M := by
    have hTime : t ∈ Icc (-J.T) J.T :=
      ⟨(neg_nonpos.mpr J.posTime.le).trans ht.1,ht.2.trans ht₀⟩
    have hSpeed := j.speed t ⟨ht.1,ht.2.trans hTj⟩ _ (hAnn' t ht)
    change |(J.charts θ hθ).v t ‖y t‖| ≤ j.M at hSpeed
    rw [hv] at hSpeed
    rw [hShift]
    exact (J.shift θ hθ t hTime _ (Ioo_subset_Icc_self (hAnn t ht))).le.trans
      ((le_abs_self _).trans hSpeed)
  intro side date Y
  have hSub : Icc (A.start i) (A.stop i) ⊆ Icc 0 t₀ :=
    Icc_subset_Icc ((A.ready_pos.trans (A.ready_lt_start i)).le)
      ((A.stop_lt_finish i).trans A.finish_lt).le
  have hBudget : |ℓ| *R + (j.M + j.M) * (D.width i/N) ≤ D.depth/(8*N) := by
    have hn := (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    have h := div_le_div_of_nonneg_right hWidth hn.le
    rw [hM]
    calc
      _ = |ℓ| *R + ((2*J.M)*D.width i)/N := by ring
      _ ≤ D.depth/(16*N) + (D.depth/16)/N := add_le_add hScale h
      _ = _ := by ring
  refine ⟨grazingDilatedSupport_compact hS (y date) ℓ,?_⟩
  exact pilotGrazing_fixedSupport_close j hTj hRay hAnn' hV (hSub (A.dateInside i hi side))
    (add_nonneg j.speed_nonneg j.speed_nonneg) ((A.bumpInside i hi side).trans hSub)
    (fun _ ht => bumpDates_radius D hN i date ht) hR hBudget

end QG.Scalar.Measurements.Stations
