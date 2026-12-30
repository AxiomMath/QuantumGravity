import QG.Canonical.CellFrame
import QG.Scalar.Measurements.Laboratory.SourceGuards
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalSource

/-! The laboratory subprojection range as a source for the physical vacancy copies. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH Canonical QG.Scalar.Binding
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius range_mapsTo commute_apply)
open private physical_momentum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

set_option autoImplicit false

private theorem multiplier_momentum_le_one {c : Constants} {j n : ℕ}
    {k : Shell n} {a : Spins n} (h : multiplier c j k a) : ‖Body.momentum c k‖ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, hRecoil⟩ := h
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hUnits : c.length * c.mass = c.hbar := by
    unfold Constants.length Constants.mass
    rw [← Real.sqrt_mul (mul_nonneg c.gravity.le c.quantum.le),
      show c.G * c.hbar * (c.hbar / c.G) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [← physical_momentum k, norm_smul, Real.norm_of_nonneg (div_nonneg hLength c.quantum.le)]
  calc
    (c.length / c.hbar) * ‖(freeTotal c.hbar k).2‖ ≤ (c.length / c.hbar) * c.mass :=
      mul_le_mul_of_nonneg_left hRecoil (div_nonneg hLength c.quantum.le)
    _ = 1 := by rw [div_mul_eq_mul_div, hUnits, div_self c.quantum.ne']

/-- A spatially equivariant subprojection of the forty-label projection is a
physical vacancy source at radius two, on its actual range. -/
def projectionSource {c : Constants} {x : Realized c} {j : ℕ}
    {D : Labels x j} {P : Op x.H} (hP : projection D P) (T : Op x.H)
    (hBelow : T.range ≤ P.range) (hT : CellFrame.spatiallyEquivariant x T) :
    SourceAtRadius (x := x) 2 := by
  have hSupported (v : T.range) :
      BodyPlacement.Supported x v.val (fun _ k a => multiplier c j k a) := by
    obtain ⟨w, hw⟩ := hBelow v.property
    rw [← hw]
    exact projection_supported hP w
  exact {
    space := T.range
    positiveNumber := by
      intro v hv
      apply (BindingFixedSource.mem_source_iff x v).mpr
      intro n hn
      filter_upwards [hSupported ⟨v, hv⟩ n] with k hk
      funext a
      change x.F.wave n v k a = 0
      by_contra hNonzero
      have hCount := multiplier_count_ge_forty (hk a hNonzero)
      omega
    recoil := fun v => by
      apply (RowTableSpectrum.sectors x).ext
      intro n
      filter_upwards [RowMomentum.cut_wave x measurableSet_ball n v.val, hSupported v n]
        with k hCut hk
      change x.F.wave n (RowMomentum.cut x (Metric.ball 0 2) v.val) k = x.F.wave n v.val k
      rw [hCut]
      by_cases hBall : Body.momentum c k ∈ Metric.ball 0 2
      · rw [ite_eq_left hBall]
      · rw [ite_eq_right hBall]
        funext a
        change 0 = x.F.wave n v.val k a
        symm
        by_contra hNonzero
        exact hBall (by
          rw [Metric.mem_ball, dist_zero_right]
          exact (multiplier_momentum_le_one (hk a hNonzero)).trans_lt (by norm_num))
    momentum := fun U hU => by
      let V := (fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' U
      have hV : MeasurableSet V := (measurable_const_smul (c.length / c.hbar)) hU
      exact range_mapsTo (commute_apply (hT.1 V hV))
    sign := range_mapsTo (commute_apply hT.2.2.1)
    mate := range_mapsTo hT.2.2.2
    rotation := fun A hA => range_mapsTo (commute_apply (hT.2.1 A hA)) }

end QG.Scalar.Measurements.Laboratory
