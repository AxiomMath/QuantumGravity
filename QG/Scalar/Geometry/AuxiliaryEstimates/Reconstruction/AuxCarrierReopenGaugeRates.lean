import QG.Scalar.Geometry.Dirichlet.StationaryGauge
import QG.Canonical.PhaseTrace

/-! Extract equality of the gauge rates from a compact-test difference
identity on the changed slice. The common rates may be nonzero. -/

noncomputable section
open MeasureTheory Matrix QG.ScalarModel QG.Geometry QG.Canonical QG.Geometry.Hamiltonian
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private compact_longitudinal_ibp longitudinal_trace from QG.Scalar.Geometry.Dirichlet.StationaryGauge

/-- A compact-test identity for the differences of the two Hamiltonian
rates forces equality of their flat trace and divergence rates. -/
theorem reopenedGaugeRates_of_compactDifference
    (B B₀ P P₀ : Metric3)
    (hB : MatSmooth 1 B) (hB₀ : MatSmooth 1 B₀)
    (hSymm : ∀ x, (B x - B₀ x).IsSymm)
    (hP : Continuous (fun x => (P x - P₀ x).trace))
    (hDifference : ∀ v : Potentials, CompactPotential v →
      (∫ x, dot3 (B x - B₀ x) (longitudinalAt v.Y x) -
        v.u x * (P x - P₀ x).trace) = 0) :
    (∀ x, (P x).trace = (P₀ x).trace) ∧
    ∀ i x, ∑ j, partialD (fun r => traceFree (B r) i j) j x =
      ∑ j, partialD (fun r => traceFree (B₀ r) i j) j x := by
  have hTrace : (fun x => (P x - P₀ x).trace) = 0 := by
    apply zero_of_compact_pairings hP
    intro q hq hK
    have h := hDifference ⟨q,0⟩ ⟨⟨hK,contDiff_infty.mp hq⟩,CompactPotential.zero.2⟩
    simp only [longitudinal_zero, show ∀ M : Mat3, dot3 M 0 = 0 from fun M => by simp [dot3],
      zero_sub, integral_neg, neg_eq_zero] at h
    exact h
  have hTracePoint (x : Space3) : (P x).trace = (P₀ x).trace := by
    have h := congrFun hTrace x
    rw [Matrix.trace_sub] at h
    exact sub_eq_zero.mp h
  refine ⟨hTracePoint, ?_⟩
  intro i x
  have hΔ : MatSmooth 1 (fun x => B x - B₀ x) := fun a b => (hB a b).sub (hB₀ a b)
  have hA (i j : Axis) : ContDiff ℝ 1 (fun x => traceFree (B x - B₀ x) i j) :=
    (hΔ i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hΔ k k)).div_const 3)
  have hd : (fun x => ∑ j, partialD (fun r => traceFree (B r - B₀ r) i j) j x) = 0 := by
    apply zero_of_compact_pairings (continuous_finsetSum _ fun j _ => partialD_continuous (hA i j) j)
    intro q hq hqK
    let Y : Vector3 := fun j => if j = i then q else 0
    have hY : CompactPotential ⟨0,Y⟩ := by
      refine ⟨CompactPotential.zero.1, fun j => ?_⟩
      by_cases hj : j = i
      · simpa only [Y, ite_eq_left hj] using And.intro hqK (contDiff_infty.mp hq)
      · simpa only [Y, ite_eq_right hj, Pi.zero_apply] using (CompactPotential.zero.2 j)
    have hI := compact_longitudinal_ibp hΔ hSymm (Y := Y) (fun j => (hY.2 j).2 1)
      (fun j => (hY.2 j).1)
    have hz := hDifference ⟨0,Y⟩ hY
    simp only [Pi.zero_apply, zero_mul, sub_zero] at hz
    rw [hz] at hI
    simp only [Y, ite_apply, ite_mul, Pi.zero_apply, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hI
    exact (mul_eq_zero.mp hI.symm).resolve_left (by norm_num)
  have hx := congrFun hd x
  have he (j : Axis) : (fun r => traceFree (B r - B₀ r) i j) =
      (fun r => traceFree (B r) i j - traceFree (B₀ r) i j) := by
    funext r
    simp only [traceFree, Matrix.of_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    ring
  have hS (F : Metric3) (hf : MatSmooth 1 F) (j : Axis) :
      DifferentiableAt ℝ (fun x => traceFree (F x) i j) x := by
    have ht : ContDiff ℝ 1 (fun y => traceFree (F y) i j) :=
      (hf i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hf k k)).div_const 3)
    exact ht.differentiable one_ne_zero x
  have hh (j : Axis) : partialD (fun r => traceFree (B r - B₀ r) i j) j x =
      partialD (fun r => traceFree (B r) i j) j x - partialD (fun r => traceFree (B₀ r) i j) j x := by
    rw [he]
    change (fderiv ℝ ((fun r => traceFree (B r) i j) - (fun r => traceFree (B₀ r) i j)) x)
      (axis j) = _
    rw [fderiv_sub (hS B hB j) (hS B₀ hB₀ j)]
    rfl
  simp only [hh, Finset.sum_sub_distrib, Pi.zero_apply] at hx
  exact sub_eq_zero.mp hx

/-- Pure trace and longitudinal trace-free increments preserve the old
flat gauge values on the slice, with the canonical low TT additions. -/
theorem reopenedGaugeValues_of_sliceChanges
    (c : Constants) {S δ : ℝ} {v : CarrierData} (hv : RestartInput S δ v)
    (h h₀ P P₀ : Metric3) (u : Function3) (Y : Vector3)
    (hh : MatSmooth 1 h) (hh₀ : MatSmooth 1 h₀)
    (hm : ∀ x i j, h x i j - h₀ x i j = u x * kr i j + c.kappa * v.q (tt i j) 0 x)
    (hp : ∀ x i j, P x i j - P₀ x i j =
      c.kappa⁻¹ * v.p (tt i j) 0 x + longitudinalAt Y x i j) :
    (∀ x, (P x).trace = (P₀ x).trace) ∧
    ∀ i x, ∑ j, partialD (fun r => traceFree (h r) j i) j x =
      ∑ j, partialD (fun r => traceFree (h₀ r) j i) j x := by
  have hqTT := physicalTT (fun i => (v.regular i).1) hv.1.1 0
  have hpTT := physicalTT (fun i => (v.regular i).2) hv.1.2.1 0
  have hqTrace (x : Space3) : ∑ i, v.q (tt i i) 0 x = 0 := by
    simpa only [alongCarrier, zero_mul, add_zero, Finset.sum_apply, Pi.zero_apply] using
      congrFun hqTT.2.1 x
  have hpTrace (x : Space3) : ∑ i, v.p (tt i i) 0 x = 0 := by
    simpa only [alongCarrier, zero_mul, add_zero, Finset.sum_apply, Pi.zero_apply] using
      congrFun hpTT.2.1 x
  have hqDiv (i : Axis) (x : Space3) : ∑ j, partialD (v.q (tt j i) 0) j x = 0 := by
    have he (j : Axis) : alongCarrier 0 0 (v.q (tt j i)) = v.q (tt j i) 0 := by
      funext y
      simp [alongCarrier]
    simpa only [he, Finset.sum_apply, Pi.zero_apply] using congrFun (hqTT.2.2 i) x
  constructor
  · intro x
    apply sub_eq_zero.mp
    rw [← Matrix.trace_sub]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, hp, Finset.sum_add_distrib,
      ← Finset.mul_sum, hpTrace, mul_zero, zero_add]
    exact longitudinal_trace Y x
  · intro i x
    have hTrace (r : Space3) : (h r).trace - (h₀ r).trace = 3 * u r := by
      rw [← Matrix.trace_sub]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, hm, kr,
        Finset.sum_add_distrib, ← Finset.mul_sum, hqTrace, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [mul_comm]
    have he (j : Axis) : (fun r => traceFree (h r) j i - traceFree (h₀ r) j i) =
        (fun r => c.kappa * v.q (tt j i) 0 r) := by
      funext r
      have hm' := hm r j i
      have ht := hTrace r
      change h r j i - kr j i * (h r).trace / 3 -
        (h₀ r j i - kr j i * (h₀ r).trace / 3) = _
      calc
        _ = (h r j i - h₀ r j i) - kr j i * ((h r).trace - (h₀ r).trace) / 3 := by ring
        _ = _ := by rw [hm', ht]; ring
    have hS (F : Metric3) (hf : MatSmooth 1 F) (j : Axis) :
        DifferentiableAt ℝ (fun x => traceFree (F x) j i) x := by
      have ht : ContDiff ℝ 1 (fun y => traceFree (F y) j i) :=
        (hf j i).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hf k k)).div_const 3)
      exact ht.differentiable one_ne_zero x
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← mul_zero c.kappa, ← hqDiv i x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hderiv := fderiv_sub (hS h hh j) (hS h₀ hh₀ j)
    have hr : (fun r => c.kappa * v.q (tt j i) 0 r) = c.kappa • v.q (tt j i) 0 := rfl
    simp only [partialD, ← _root_.sub_apply, ← hderiv]
    change (fderiv ℝ (fun r => traceFree (h r) j i - traceFree (h₀ r) j i) x) (axis j) = _
    rw [he j]
    obtain ⟨q,_,hq,_,_⟩ := hv.physical 0 (tt j i)
    rw [hr, fderiv_const_smul (hq ▸ q.differentiable x), _root_.smul_apply, smul_eq_mul]

end QG.Scalar.Geometry.AuxiliaryPrice
