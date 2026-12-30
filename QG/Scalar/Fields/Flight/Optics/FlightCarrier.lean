import QG.Scalar.Fields.Flight.Optics.FlightLegendre
import QG.Scalar.Fields.Flight.Optics.FlightScalarCone
import QG.Scalar.Fields.Flight.Optics.FlightSpeed
import QG.Scalar.Fields.Slices.ADMWaitSupport
import QG.Canonical.CarrierLabels

/-! A single support radius for the signed seed developments. We apply
finite speed to the scalar on its actual metric. The elliptic lift can
have exterior tails. -/

noncomputable section
open Filter Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Geometry QG.Scalar.Geometry.ADM

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The same cap works for all seed amplitudes and shapes and all
signed times up to the physical endpoint. -/
theorem flight_scalar_carrier {c : Constants} (G : EinsteinFlow c) {χ : Test}
    (hχ : Completion χ) :
    ∃ d₀ > (0:ℝ), d₀ ≤ G.size ∧ ∃ R : ℝ, ∀ {θ : Param} {z : Label} {d t : ℝ},
      Seed c χ θ z → xNorm 6 (energyData c z) ≤ d → d ∈ Ioc 0 d₀ →
      |t| ≤ G.time / d → ∀ y : Space3, R + 5 * (1 + |t|) < ‖y‖ →
        let w := G.flow (energyData c z) t
        position w sc y = 0 ∧ velocity w sc y = 0 := by
  obtain ⟨d₀,hd₀,hs,hSpeed⟩ := flight_speed G
  obtain ⟨R,hInit⟩ := flight_seed_data (c := c) hχ
  refine ⟨d₀,hd₀,hs,R,?_⟩
  intro θ z d t hz hsize hd ht y hy
  let Y := energyData c z
  let f := G.flow Y
  let a := fun s => G.base.lift (f s)
  let h := fun p : Four => spatialMetric c (f p.1) (a p.1) p.2
  let N := fun p : Four => 1 + (a p.1).2.1 p.2
  let V := fun (p : Four) j => (a p.1).2.2 j p.2
  let π := scalarLegendreRate h N (fun k p => V p k) (scalarPath f)
  let I := Ioo (-(4 * G.time / d)) (4 * G.time / d)
  let O := I ×ˢ (univ : Set Space3)
  have hY : SmoothEnergy Y := Canonical.CarrierLabels.smoothLabels c z
  have hd' : d ∈ Ioc 0 G.size := ⟨hd.1, hd.2.trans hs⟩
  have hfield := G.smooth_fields hY hsize hd'
  have hm (p : Four) (hp : p ∈ O) := hSpeed hY hsize hd p (abs_lt.mpr hp.1).le
  have hsp (p : Four) (hp : p ∈ O) : (h p).PosDef := (hm p hp).1
  have hN (p : Four) (hp : p ∈ O) : 0 < N p := (hm p hp).2.1
  have hmat (i j : Axis) : ContDiffOn ℝ 1 (fun p => h p i j) O := by
    simp only [h, spatialMetric, Matrix.of_apply]
    exact (((contDiffOn_const.add hfield.conformal).mul contDiffOn_const).add
      (contDiffOn_const.mul (hfield.position (tt i j)))).of_le (by simp)
  have hπ {s : ℝ} (ht' : |s| ≤ G.time / d) (x : Space3) :
      π (s,x) = velocity (f s) sc x := flight_legendre G hY hsize hd' ht' x
  have hWindow : uIcc 0 t ⊆ I := by
    intro s h
    have hst : |s| ≤ |t| := by
      rcases mem_uIcc.mp h with h | h
      · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
        exact h.2
      · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
        exact neg_le_neg h.1
    exact abs_lt.mp (hst.trans_lt (ht.trans_lt (G.public_time hd.1)))
  have hp : (scalarPath f) (t,y) = 0 ∧ π (t,y) = 0 := by
    refine flight_scalar_cone (h := h) (N := N) (V := V) (φ := scalarPath f)
      (isOpen_Ioo.prod isOpen_univ) hsp
      (inv_contDiffOn_entries hmat (fun p hp => (hsp p hp).det_pos.ne'))
      ((contDiffOn_const.add hfield.lapse).of_le (by simp))
      (fun j => (hfield.shift j).of_le (by simp)) hN
      (hfield.scalar.of_le (by simp)) (t := t) (y := y) (by norm_num : (0:ℝ) < 5)
      (prod_mono hWindow (subset_univ _)) (fun p hp => (hm p ⟨hWindow hp.1,mem_univ _⟩).2.2)
      (fun i j => (hfield.metric c i j).of_le (by simp)) ?_
      (fun p hp => G.box_equation hY hsize hd' hp.1 p.2) ?_
    · intro p hp
      rw [det_assemble _ _ _ (Matrix.isHermitian_iff_isSymm.mp (hsp p hp).1)]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr
        (pow_ne_zero 2 (hN p hp).ne')) (hsp p hp).det_pos.ne')
    · intro x hx
      have hx' : R < ‖x‖ := by
        have hxy := dist_triangle y x 0
        rw [dist_zero_right, dist_comm y x, dist_zero_right] at hxy
        linarith only [hy,hxy,Metric.mem_closedBall.mp hx]
      have hzero : |(0:ℝ)| ≤ G.time / d := by
        rw [abs_zero]
        exact (abs_nonneg _).trans ht
      obtain ⟨hq,hv⟩ := Canonical.RegularSlices.fields_congr
        (G.solved Y hY d hsize (G.public_size hd')).1.1
      change position (G.flow Y 0) sc x = 0 ∧ π (0,x) = 0
      rw [hπ hzero, show f 0 = G.flow Y 0 from rfl, hq, hv]
      exact hInit hz x hx'
  rw [hπ ht] at hp
  exact hp

end QG.Scalar.Fields
