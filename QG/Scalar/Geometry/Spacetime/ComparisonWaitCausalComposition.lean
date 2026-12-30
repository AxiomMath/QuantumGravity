import QG.Scalar.Geometry.Spacetime.TraceConeBounds
import QG.Scalar.Geometry.Spacetime.CausalClockControl
import QG.Scalar.Fields.Slices.ADMWaitBounds
import QG.Scalar.Geometry.Flow.EinsteinVerticalTrace

/-! The actual small comparison waits satisfy the closed causal composition
law used in the attached boundary restriction. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields Dirichlet

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

/-- A uniform smaller entrance size provides the vertical cone margins and
closed causal composition on each actual comparison wait. -/
theorem EinsteinFlow.comparisonWait_causal_control {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y : Amp} {δ t : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 e.small →
          δ ≤ d → ∀ ht : t ∈ comparisonTimes e δ,
            let A := comparisonWait e y δ t ht
            CausalSpeedBound A 9 ∧
              (∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0) ∧
              ClosedCausalComposition A ∧ VerticalConeMargin A 9 (1/4) := by
  obtain ⟨r,hr,hNear⟩ := stationary_adm_nearFlat_bounds c
  obtain ⟨d₁,hd₁,hdE,hSmall⟩ := E.uniform_graph_entrance hr
  obtain ⟨d₂,hd₂,_,hVert⟩ := E.vertical_timelike
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,(min_le_left _ _).trans hdE,?_⟩
  intro x e hf hl he y δ t hy hsize hδ hδd ht
  let A := comparisonWait e y δ t ht
  have hWithin {s : ℝ} (hs : s ∈ comparisonTimes e δ) : |s| < 4 * E.time / δ :=
    ((abs_lt.mpr hs).trans_le (div_le_div_of_nonneg_right he hδ.1.le)).trans (E.public_time hδ.1)
  have hv (p : Four) (hp : p.1 ∈ A.times) : metricPair (A.metric p) (1,0) (1,0) < 0 := by
    change metricPair (metricPath c e.lift (e.flow y) p) (1,0) (1,0) < 0
    rw [hf,hl]
    exact hVert hy hsize ⟨hδ.1,hδd.trans (min_le_right _ _)⟩ p (hWithin hp)
  have hADM (p : Four) (hp : p.1 ∈ A.times) : ∃ (h : Mat3) (N : ℝ) (V : Space3),
      A.metric p = assemble h N (fun j => V j) ∧ h.PosDef ∧ (1/2 ≤ N ∧ N ≤ 2) ∧ ‖V‖ ≤ 1/1000 ∧
      ∀ u : Space3, (‖u‖/2)^2 ≤ admSpatialPair h (fun j => u j) (fun j => u j) ∧
        admSpatialPair h (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2 := by
    let z := E.flow y p.1
    let a := E.base.w (coordinates 2 z)
    have hδ₁ : δ ∈ Ioc 0 d₁ := ⟨hδ.1,hδd.trans (min_le_left _ _)⟩
    have hδE : δ ∈ Ioc 0 E.size := ⟨hδ.1,hδ₁.2.trans hdE⟩
    have hFlow := (E.solved y hy δ hsize (E.public_size hδE)).1
    have hz : SmoothEnergy z := (hFlow.2 p.1 (abs_le.mp (hWithin hp).le)).2.1
    have hGraph : xNorm 2 z + ‖a‖ < r := hSmall hy hsize hδ₁ (hWithin hp).le
    have hm := hNear z a hz hGraph p.2
    let h := spatialMetric c z (realizeAux a) p.2
    let N := 1 + (realizeAux a).2.1 p.2
    let V := WithLp.toLp 2 (fun i : Axis => (realizeAux a).2.2 i p.2)
    refine ⟨h,N,V,?_,hm⟩
    change metricPath c e.lift (e.flow y) p = _
    rw [hf,hl]
    rfl
  have hSpeed : CausalSpeedBound A 9 := by
    intro p hp w hw hCausal
    obtain ⟨h,N,V,hg,hh,hN,hV,hBounds⟩ := hADM p hp
    rw [hg] at hCausal
    have hCoer (z : Space3) : ((1/2 : ℝ)*‖z‖)^2 ≤
        admSpatialPair h (fun j => z j) (fun j => z j) := by
      convert (hBounds z).1 using 1; ring
    have hB := adm_tangent_speed (Matrix.isHermitian_iff_isSymm.mp hh.1)
      (by linarith only [hN.1]) hN.2 (by norm_num : 0 < (1/2 : ℝ)) hV hCoer hw hCausal
    exact hB.trans (mul_le_mul_of_nonneg_right (by norm_num) hw)
  have hMixed : VerticalConeMargin A 9 (1/4) := by
    intro p hp u hu
    obtain ⟨h,N,V,hg,hh,hN,hV,hBounds⟩ := hADM p hp
    rw [hg]
    exact (nearFlatADM_delay_pairings hh hN.1 hV hu (fun u => (hBounds u).2)).1
  refine ⟨hSpeed,hv,?_,hMixed⟩
  exact closedCausalComposition_of_vertical_cone_margin (comparisonWait_solved e hy hsize hδ ht)
    ordConnected_Ioo (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : 0 < (1/4 : ℝ)) hSpeed hv hMixed

/-- Extract the speed, vertical timelikeness, and composition bounds. -/
theorem EinsteinFlow.comparisonWait_causal_bounds {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y : Amp} {δ t : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 e.small →
          δ ≤ d → ∀ ht : t ∈ comparisonTimes e δ,
            let A := comparisonWait e y δ t ht
            CausalSpeedBound A 9 ∧
              (∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0) ∧
              ClosedCausalComposition A := by
  obtain ⟨d,hd,hdE,h⟩ := E.comparisonWait_causal_control
  refine ⟨d,hd,hdE,?_⟩
  intro x e hf hl he y δ t hy hsize hδ hδd ht
  obtain ⟨hSpeed,hVert,hComp,_⟩ := h e hf hl he hy hsize hδ hδd ht
  exact ⟨hSpeed,hVert,hComp⟩

end QG.Scalar.Geometry
