import QG.Scalar.Measurements.Stations.AngularModes.StationAngularBump
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularArea
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCompare
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRectangle
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWave
import QG.Geometry.Constraints.Gauge

/-! A lower bound for the axial derivative of a localized angular wave. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem packet_azimuth {ι : Type} [Fintype ι] (p : ℝ) (m : ι → ℕ × ℕ)
    (θ a : ι → ℝ) (q : Space3) :
    let g (y : Space3) := stationAngularPacket p p m θ a (y 1) (y 2)
    DifferentiableAt ℝ g q ∧
      partialD g 2 q = stationAngularPacket p p m (fun i => θ i + Real.pi/2)
        (fun i => a i * (p * (m i).2)) (q 1) (q 2) := by
  let P (j : Axis) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj j
  let phase (i : ι) (y : Space3) : ℝ :=
    p * (m i).1 * y 1 + p * (m i).2 * y 2 + θ i
  let term (i : ι) (y : Space3) : ℝ := a i * Real.cos (phase i y)
  have hCoord (j : Axis) : HasFDerivAt (fun y : Space3 => y j) (P j) q := (P j).hasFDerivAt
  have hPhase (i : ι) : HasFDerivAt (phase i)
      ((p * (m i).1) • P 1 + (p * (m i).2) • P 2) q :=
    (((hCoord 1).const_mul (p * (m i).1)).add ((hCoord 2).const_mul (p * (m i).2))).add_const (θ i)
  have hTerm (i : ι) : DifferentiableAt ℝ (term i) q :=
    ((hPhase i).cos.const_mul (a i)).differentiableAt
  change DifferentiableAt ℝ (fun y => ∑ i, term i y) q ∧
    partialD (fun y => ∑ i, term i y) 2 q = _
  refine ⟨DifferentiableAt.fun_sum fun i _ => hTerm i, ?_⟩
  rw [QG.Geometry.partialD_sum Finset.univ (fun i _ => hTerm i) 2]
  have hFirst : P 1 (axis 2) = 0 := by simp [P, axis, EuclideanSpace.proj]
  have hSecond : P 2 (axis 2) = 1 := by simp [P, axis, EuclideanSpace.proj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : HasFDerivAt (term i) _ q := (hPhase i).cos.const_mul (a i)
  rw [partialD, hd.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, hFirst,
    hSecond, mul_zero, mul_one, zero_add, stationAngularPhase, ← add_assoc, Real.cos_add_pi_div_two]
  change a i * (-Real.sin (phase i q) * (p * (m i).2)) =
    a i * (p * (m i).2) * -Real.sin (phase i q)
  ring

/-- The full-period plateau gives a lower bound for the squared axial derivative. -/
theorem StationAngularCutoff.axial_lower {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {ι : Type} [Fintype ι] {m : ι → ℕ × ℕ} (hm : Function.Injective m)
    (hm' : ∀ i, 0 < (m i).2) (θ a : ι → ℝ)
    (hf : ContDiff ℝ ∞ (stationAngularWave T.bump p m θ a)) :
    let f := stationAngularWave T.bump p m θ a
    2*Real.pi^2/((p:ℝ)*p) * (∑ i, (a i * ((p:ℝ)*(m i).2))^2) ≤
      ∫ n : Angle, (n.val 0 * partialD f 1 n.val - n.val 1 * partialD f 0 n.val)^2 ∂solid := by
  intro f
  let energy (x : Space3) := (x 0 * partialD f 1 x - x 1 * partialD f 0 x)^2
  have hPartial (j : Axis) : Continuous (partialD f j) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hCoord (j : Axis) : Continuous (fun x : Space3 => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hEnergy : Continuous energy :=
    (((hCoord 0).mul (hPartial 1)).sub ((hCoord 1).mul (hPartial 0))).pow 2
  have hOutside (n : Angle) (hn : T.d * n.val 0 ≤ 0) : energy n.val = 0 := by
    have hNot : n.val ∉ tsupport T.bump := fun hx => (not_lt_of_ge hn) (T.bump_chart hx).1
    have hZero : f =ᶠ[𝓝 n.val] (fun _ => 0) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hNot] with y hy
      change T.bump y = 0 at hy
      simp only [f, stationAngularWave, hy, zero_mul]
    simp [energy, partialD, hZero.fderiv_eq (𝕜 := ℝ)]
  let shifted (i : ι) := θ i + Real.pi/2
  let coeff (i : ι) := a i * ((p:ℝ) * (m i).2)
  let power (z φ : ℝ) := (stationAngularPacket p p m shifted coeff z φ)^2
  have hPower : Continuous (Function.uncurry power) := by
    apply Continuous.pow
    unfold stationAngularPacket
    refine continuous_finsetSum _ fun i _ => ?_
    unfold stationAngularPhase
    fun_prop
  have hp : 0 < (p : ℝ) := by exact_mod_cast T.pos
  change 2*Real.pi^2/((p:ℝ)*p) * (∑ i, (coeff i)^2) ≤ ∫ n : Angle, energy n.val ∂solid
  rw [stationAngularArea T.sign hEnergy hOutside,
    ← stationAngularRectangle hp hm hm' shifted coeff T.z T.φ]
  refine stationAngularCompare (G := fun z φ => energy (stationAngularPoint T.d z φ))
    hPower (hEnergy.comp (stationAngularPoint_continuous T.d))
    (fun z φ hz hφ _ => ?_) (fun z φ => sq_nonneg _)
  have hz' : |z - T.z| < Real.pi/p :=
    abs_lt.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hφ' : |φ - T.φ| < Real.pi/p :=
    abs_lt.mpr ⟨by linarith only [hφ.1], by linarith only [hφ.2]⟩
  let x := stationAngularPoint T.d z φ
  obtain ⟨hzD, hφD, hSign, hChart, hBump⟩ := T.bump_one hz' hφ'
  let packet (y : Space3) := stationAngularPacket p p m θ a (y 1) (y 2)
  have hEq : f =ᶠ[𝓝 x] (packet ∘ stationAngularCoord) := by
    filter_upwards [hBump] with y hy
    change T.bump y = 1 at hy
    simp only [f, stationAngularWave, packet, Function.comp_apply, hy, one_mul]
  have hEqD (j : Axis) : partialD f j x = partialD (packet ∘ stationAngularCoord) j x := by
    simp only [partialD, hEq.fderiv_eq (𝕜 := ℝ)]
  have hPacket := packet_azimuth (p : ℝ) m θ a (stationAngularCoord x)
  have hRotation := stationAngularCoord_rotation (right_ne_zero_of_mul hSign.ne') packet hPacket.1
  refine ⟨hzD, hφD, le_of_eq ?_⟩
  change power z φ = (x 0 * partialD f 1 x - x 1 * partialD f 0 x)^2
  rw [hEqD 1, hEqD 0, hRotation, hPacket.2, hChart]
  rfl


end QG.Scalar.Measurements.Stations
