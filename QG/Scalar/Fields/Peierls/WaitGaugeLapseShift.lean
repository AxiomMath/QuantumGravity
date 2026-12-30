import QG.Scalar.Fields.Peierls.WaitGaugeADMVariations

/-! The lapse and shift of the canonical restoring deformation. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (d4_mul)
open private transport transport_apply transport_flatGaugeVector frameMetric_lie
  gaugeFrameDerivative gaugeFrameDerivative_eq from QG.Scalar.Fields.Peierls.WaitGaugeADMVariations

set_option maxHeartbeats 1200000

/-- The recovered lapse and shift depend on the first normal and spatial
derivatives of the normal and tangential displacements. -/
theorem flatGaugeVector_lapse_shift {h : Four → Mat3} {N m : Function4}
    {V Y : Axis → Function4} {p : Four} (H : RegularADM h N V p)
    (hm : DifferentiableAt ℝ m p) (hY : ∀ i, DifferentiableAt ℝ (Y i) p) :
    let M := Null.lie (admMetric h N V) (flatGaugeVector N m V Y)
    boundaryLapseVariation N V M p =
      normalD V m p + (∑ j : Axis, Y j p * d4 N j.succ p) ∧
    ∀ i : Axis, boundaryShiftVariation h V M i p =
      normalD V (Y i) p + (∑ j : Axis, Y j p * d4 (V i) j.succ p) +
      ∑ j : Axis, (h p)⁻¹ i j * (m p * d4 N j.succ p - N p * d4 m j.succ p) := by
  intro M
  let a : Function4 := fun q => m q / N q
  let X := flatGaugeVector N m V Y
  let B := gaugeFrameDerivative N m V Y p
  let D := frameMetric (admMetric h N V) (admFrame V)
  let C (i : Axis) := normalD V (Y i) p + ∑ j : Axis, Y j p * d4 (V i) j.succ p
  obtain ⟨hPos, hN₀⟩ := H.positive.self_of_nhds
  have hN := H.lapse.differentiableAt (by norm_num)
  have hInv : DifferentiableAt ℝ (fun q => (N q)⁻¹) p :=
    ((hasFDerivAt_inv hN₀.ne').comp p hN.hasFDerivAt).differentiableAt
  have ha : DifferentiableAt ℝ a p := by
    have he : a = m * (fun q => (N q)⁻¹) := funext fun q => div_eq_mul_inv (m q) (N q)
    rw [he]
    exact hm.mul hInv
  have hB := gaugeFrameDerivative_eq ha (fun i => (H.shift i).differentiableAt (by norm_num)) hY
  have hF := frameMetric_lie (H.metric.of_le (by norm_num)) (H.frame.of_le (by norm_num)) X hB
  change frameMetric M (admFrame V) p = transport X D p + Bᵀ * D p + D p * B at hF
  have hD : D =ᶠ[𝓝 p] (fun q => Matrix.of
      (Fin.cases (Fin.cases (-(N q)^2) 0) fun i => Fin.cases 0 (h q i))) :=
    H.positive.mono fun q hq => admFrame_metric q (Matrix.isHermitian_iff_isSymm.mp hq.1.1)
  have hD00 : (fun q => D q 0 0) =ᶠ[𝓝 p] fun q => -(N q)^2 :=
    hD.mono fun q hq => congrArg (fun T : Tensor => T 0 0) hq
  have hDi0 (i : Axis) : (fun q => D q i.succ 0) =ᶠ[𝓝 p] (fun _ => 0) :=
    hD.mono fun q hq => congrArg (fun T : Tensor => T i.succ 0) hq
  have hD0j (j : Axis) : D p 0 j.succ = 0 :=
    congrArg (fun T : Tensor => T 0 j.succ) hD.self_of_nhds
  have hDij (i j : Axis) : D p i.succ j.succ = h p i j :=
    congrArg (fun T : Tensor => T i.succ j.succ) hD.self_of_nhds
  have hDer {f g : Function4} (e : f =ᶠ[𝓝 p] g) (i : Index) : d4 f i p = d4 g i p :=
    congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) e.fderiv_eq
  have hSq (i : Index) : d4 (fun q => -(N q)^2) i p = -2 * N p * d4 N i p := by
    simp only [d4, fderiv_fun_neg, _root_.neg_apply, pow_two, fderiv_fun_mul hN hN,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hCoord (i : Index) : d4 m i p = d4 a i p * N p + a p * d4 N i p := by
    have he : m =ᶠ[𝓝 p] (fun q => a q * N q) :=
      H.positive.mono fun q hq => (div_mul_cancel₀ (m q) hq.2.ne').symm
    rw [hDer he i, d4_mul ha hN]
  have hTime : normalD V m p = N p * normalD V a p + a p * normalD V N p := by
    simp only [normalD, hCoord, mul_sub, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
      mul_left_comm (N p), mul_left_comm (a p)]
    ring
  have hT00 : transport X D p 0 0 =
      -2 * N p * (a p * normalD V N p + ∑ j : Axis, Y j p * d4 N j.succ p) := by
    rw [transport_apply]
    simp only [hDer hD00, hSq]
    have he (j : Index) : at4 (X p) j * (-2 * N p * d4 N j p) =
        (-2 * N p) * (at4 (X p) j * d4 N j p) := by ring
    rw [Finset.sum_congr rfl (fun j _ => he j), ← Finset.mul_sum, transport_flatGaugeVector]
  have hTj (j : Axis) : transport X D p j.succ 0 = 0 := by
    rw [transport_apply]
    have hZero (k : Index) : d4 (fun q => D q j.succ 0) k p = 0 :=
      (hDer (hDi0 j) k).trans (by simp [d4])
    simp only [hZero, mul_zero, Finset.sum_const_zero]
  have hZ : D p 0 0 = -(N p)^2 := hD00.self_of_nhds
  have hZsp (i : Axis) : D p i.succ 0 = 0 := (hDi0 i).self_of_nhds
  have hM₀ : frameMetric M (admFrame V) p 0 0 =
      transport X D p 0 0 + B 0 0 * -(N p)^2 + -(N p)^2 * B 0 0 := by
    rw [hF]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_succ (f := fun k => B k 0 * D p k 0),
      Fin.sum_univ_succ (f := fun k => D p 0 k * B k 0)]
    simp only [hZ, hZsp, hD0j, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hMj (j : Axis) : frameMetric M (admFrame V) p j.succ 0 =
      B 0 j.succ * -(N p)^2 + ∑ k : Axis, h p j k * C k := by
    rw [hF]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_succ (f := fun k => B k j.succ * D p k 0),
      Fin.sum_univ_succ (f := fun k => D p j.succ k * B k 0)]
    simp only [hTj, hZ, hZsp, hDij, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rfl
  constructor
  · unfold boundaryLapseVariation
    rw [hM₀, hTime, hT00]
    change -(-2 * N p * (a p * normalD V N p + _) +
      normalD V a p * -(N p)^2 + -(N p)^2 * normalD V a p) / (2 * N p) = _
    field_simp [hN₀.ne']
    ring
  · intro i
    have hMix : (fun j => frameMetric M (admFrame V) p j.succ 0) =
        h p *ᵥ C + fun j => m p * d4 N j.succ p - N p * d4 m j.succ p := by
      funext j
      rw [hMj j]
      change d4 a j.succ p * -(N p)^2 + (∑ k : Axis, h p j k * C k) =
        (∑ k : Axis, h p j k * C k) + (m p * d4 N j.succ p - N p * d4 m j.succ p)
      rw [hCoord j.succ, show m p = a p * N p from (div_mul_cancel₀ _ hN₀.ne').symm]
      ring
    unfold boundaryShiftVariation
    rw [hMix, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPos.det_pos.ne'), Matrix.one_mulVec]
    rfl

end QG.Scalar.Fields
