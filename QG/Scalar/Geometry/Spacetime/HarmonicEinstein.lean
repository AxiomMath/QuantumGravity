import QG.Scalar.Geometry.Spacetime.HarmonicRicci
import QG.Scalar.Geometry.Spacetime.EinsteinProjections

/-! The reduced Einstein–scalar system in a spacetime harmonic chart. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

private theorem contract_self_inverse (G : Tensor) (hG : IsUnit G.det) (hs : G.IsSymm) :
    contract G⁻¹ G = 4 := by
  have h : contract G⁻¹ G = (G⁻¹ * G).trace := by
    simp only [contract, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs.apply a b]
  rw [h, Matrix.nonsing_inv_mul _ hG, Matrix.trace_one]
  norm_num

private theorem traceAdjust_smul (G S : Tensor) (a : ℝ) :
    ADM.traceAdjust G (a • S) = a • ADM.traceAdjust G S := by
  unfold ADM.traceAdjust
  have h : contract G⁻¹ (a • S) = a * contract G⁻¹ S := by
    simp only [contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, smul_sub, smul_smul, mul_div_assoc]

private theorem traceAdjust_traceAdjust (G S : Tensor) (hG : IsUnit G.det) (hs : G.IsSymm) :
    ADM.traceAdjust G (ADM.traceAdjust G S) = S := by
  have h : contract G⁻¹ (ADM.traceAdjust G S) = -contract G⁻¹ S := by
    have he : contract G⁻¹ (ADM.traceAdjust G S) =
        contract G⁻¹ S - (contract G⁻¹ S / 2) * contract G⁻¹ G := by
      simp only [ADM.traceAdjust, contract, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he, contract_self_inverse G hG hs]
    ring
  rw [ADM.traceAdjust, h, neg_div, neg_smul, sub_neg_eq_add, ADM.traceAdjust, sub_add_cancel]

/-- The certified raised variational equations imply the unraised
trace-reversed Ricci equation and the scalar wave equation. -/
theorem ricci_eq_scalarDyad_of_fieldEq {c : Constants} {g : Metric4} {φ : Function4}
    {x : Four} (hn : IsUnit (g x).det) (hs : (g x).IsSymm) (h : fieldEq c g φ x = 0) :
    ricci g x = (c.gamma / 2) • ADM.scalarDyad φ x ∧ box g φ x = 0 := by
  have hγ : c.gamma ≠ 0 := (show 0 < c.gamma from
    mul_pos (mul_pos (by norm_num : (0:ℝ) < 16) Real.pi_pos) c.gravity).ne'
  let G := g x
  let R := (-c.gamma⁻¹) • ein g x + (2 : ℝ)⁻¹ • stress g φ x
  have hR : G⁻¹ * R * G⁻¹ = 0 := congrArg Prod.fst h
  have hR₀ : R = 0 := by
    have he := congrArg (fun A : Tensor => G * A * G) hR
    have hG : IsUnit G.det := hn
    calc
      R = (G * G⁻¹) * R * (G⁻¹ * G) := by
        rw [Matrix.mul_nonsing_inv _ hG, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, Matrix.mul_one]
      _ = G * (G⁻¹ * R * G⁻¹) * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by simpa only [Matrix.mul_zero, Matrix.zero_mul] using he
  have hEin : ein g x = (c.gamma / 2) • stress g φ x := by
    have hm := congrArg (fun A : Tensor => c.gamma • A) hR₀
    simp only [R, smul_add, smul_zero, smul_smul, mul_neg, mul_inv_cancel₀ hγ,
      neg_one_smul, ← div_eq_mul_inv] at hm
    exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hm)).symm
  have ht := congrArg (ADM.traceAdjust G) hEin
  change ADM.traceAdjust G (ADM.traceAdjust G (ricci g x)) =
    ADM.traceAdjust G ((c.gamma / 2) • ADM.traceAdjust G (ADM.scalarDyad φ x)) at ht
  rw [traceAdjust_smul, traceAdjust_traceAdjust G _ hn hs, traceAdjust_traceAdjust G _ hn hs] at ht
  exact ⟨ht, congrArg Prod.snd h⟩

/-- The actual Einstein–scalar equations in a harmonic-coordinate
neighborhood have one scalar principal wave operator on each component. -/
theorem harmonicEinstein_equations {c : Constants} {g : Metric4} {φ : Function4} {x : Four}
    (hg : ContDiffAt ℝ 2 g x) (hn : ∀ᶠ p in 𝓝 x, IsUnit (g p).det)
    (hs : ∀ᶠ p in 𝓝 x, (g p).IsSymm)
    (hΓ : ∀ᶠ p in 𝓝 x, ∀ i, contractedConnection g i p = 0)
    (h : fieldEq c g φ x = 0) :
    (∀ i j, metricWaveTerm g i j x =
      2 * harmonicRicciRemainder (g x)⁻¹ (fun k => matrixD g k x) i j -
        c.gamma * (d4 φ i x * d4 φ j x)) ∧
      ∑ a, ∑ b, (g x)⁻¹ a b * d4 (d4 φ b) a x = 0 := by
  obtain ⟨hR,hφ⟩ := ricci_eq_scalarDyad_of_fieldEq hn.self_of_nhds hs.self_of_nhds h
  refine ⟨fun i j => ?_, (box_eq_harmonic hΓ.self_of_nhds).symm.trans hφ⟩
  have he := congrArg (fun A : Tensor => A i j) hR
  change ricci g x i j = (c.gamma / 2) * (d4 φ i x * d4 φ j x) at he
  rw [ricci_eq_harmonic hg hn hs hΓ] at he
  linarith only [he]

end QG.Scalar.Geometry.Gauge
