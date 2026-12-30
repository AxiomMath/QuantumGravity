import QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
import QG.Geometry.Constraints.LocalGenerator
import QG.Scalar.Geometry.Dirichlet.FreeTransverse

/-! Exact dependence on the changing second spatial jets in the scalar
constraint and the flat trace of the native ADM momentum equation. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry Matrix
open private partialD_gamma_at from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- If the value and first spatial jet of the metric are fixed at a point
with conformal inverse, the full Ricci change is a scalar multiple of the
flat Ricci change. The metric can vary arbitrarily away from that point. -/
theorem radial_ricci_change_of_secondJet {G H : Metric3} {x : Space3}
    (hG : MatSmooth 2 G) (hH : MatSmooth 2 H) (h₀ : G x = H x)
    (h₁ : ∀ k i j, entryD G k i j x = entryD H k i j x)
    (hdet : (G x).det ≠ 0) {b : ℝ} (hB : ∀ i j, (G x)⁻¹ i j = b * kr i j)
    (i j : Axis) :
    ricci3 G x i j - ricci3 H x i j = b * (flatRicci G i j x - flatRicci H i j x) := by
  have hmat (k : Axis) : matD G k x = matD H k x := by
    ext a d
    exact h₁ k a d
  have hFlat (a r s : Axis) : flatGamma G a r s x = flatGamma H a r s x := by
    simp only [flatGamma, h₁]
  have hGamma (a r s : Axis) : gamma3 G x a r s = gamma3 H x a r s := by
    simp only [gamma_formula, h₀, hFlat]
  have hB' (a d : Axis) : (H x)⁻¹ a d = b * kr a d := h₀ ▸ hB a d
  have hd (k a r s : Axis) :
      partialD (fun y => gamma3 G y a r s) k x -
        partialD (fun y => gamma3 H y a r s) k x =
      b * (partialD (flatGamma G a r s) k x - partialD (flatGamma H a r s) k x) := by
    rw [partialD_gamma_at hG hdet, partialD_gamma_at hH (h₀ ▸ hdet),
      ← Finset.sum_sub_distrib]
    simp only [h₀, hmat, hFlat, add_sub_add_right_eq_sub, ← mul_sub, hB', mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp [kr, ite_mul]
  simp only [ricci3, flatRicci, hGamma, ← Finset.sum_sub_distrib, add_sub_add_right_eq_sub]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by
    intros; ring, hd k k i j, hd j k i k]
  ring

/-- The spatial Hessian of the TT field cancels in the exact flat trace. The remaining
scalar Laplacian is the change in the conformal metric entry, with coefficient -2 in the
normalization. -/
theorem radial_flatRicci_trace_of_conformal_TT {G : Metric3} {u : Function3}
    (hG : MatSmooth 2 G) (hS : ∀ x i j, G x i j = G x j i)
    (hDiv : ∀ j, flatDiv G j = partialD u j)
    (hTrace : (fun x => ∑ i, G x i i) = fun x => 3 * u x) (x : Space3) :
    ∑ i, flatRicci G i i x = -2 * grad2 u x := by
  rw [flatRicci_trace hG hS, hTrace]
  simp only [grad2, hDiv, partialD_scale, ← Finset.mul_sum]
  ring

/-- The coefficient of the second metric jet in the ADM scalar constraint
is the conformally weighted flat trace. -/
theorem radial_scalarCurvature_change_of_secondJet {G H : Metric3} {x : Space3}
    (hG : MatSmooth 2 G) (hH : MatSmooth 2 H) (h₀ : G x = H x)
    (h₁ : ∀ k i j, entryD G k i j x = entryD H k i j x)
    (hdet : (G x).det ≠ 0) {b : ℝ} (hB : ∀ i j, (G x)⁻¹ i j = b * kr i j) :
    scalar3 G x - scalar3 H x = b ^ 2 *
      ((∑ i, flatRicci G i i x) - ∑ i, flatRicci H i i x) := by
  have h := radial_ricci_change_of_secondJet hG hH h₀ h₁ hdet hB
  simp only [scalar3, ← h₀, ← Finset.sum_sub_distrib, ← mul_sub, h, hB]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Axis) : (b * kr i j) * (b * (flatRicci G i j x - flatRicci H i j x)) =
      if i = j then b ^ 2 * (flatRicci G i j x - flatRicci H i j x) else 0 := by
    by_cases hij : i = j
    · simp [kr, hij]; ring
    · simp [kr, hij]
  simp [he]

/-- The exact native momentum trace sees the second lapse jet at a
conformal point only through its Cartesian Laplacian. All coefficients,
including the sign, are those of `Hamiltonian.generator`. -/
theorem radial_momentumTrace_change_of_lapseHessian
    (c : Constants) (z : Fields) (p : Potentials) (V : Vector3)
    {N M : Function3} {x : Space3} (h₀ : N x = M x)
    (h₁ : ∀ k, partialD N k x = partialD M k x)
    {b : ℝ} (hB : ∀ i j, (z.metric c p x)⁻¹ i j = b * kr i j) :
    (Hamiltonian.generator c z p N V x).momentum.trace -
      (Hamiltonian.generator c z p M V x).momentum.trace =
      -(2 * (Real.sqrt (z.metric c p x).det / c.gamma) * b ^ 2) *
        (grad2 N x - grad2 M x) := by
  let A := Real.sqrt (z.metric c p x).det / c.gamma
  let D (k l : Axis) := partialD (partialD N l) k x - partialD (partialD M l) k x
  let B := (z.metric c p x)⁻¹
  have hD (k l : Axis) : covHess (z.metric c p) N k l x - covHess (z.metric c p) M k l x =
      D k l := by simp only [covHess, h₁, sub_sub_sub_cancel_right, D]
  have hCoeff (k l : Axis) :
      ∑ i, (B i i * B k l - B i k * B i l) = 2 * b ^ 2 * kr k l := by
    change (∑ i, ((z.metric c p x)⁻¹ i i * (z.metric c p x)⁻¹ k l -
      (z.metric c p x)⁻¹ i k * (z.metric c p x)⁻¹ i l)) = _
    simp only [hB]
    fin_cases k <;> fin_cases l <;> norm_num [Fin.sum_univ_three, kr] <;> ring
  have hLap (i : Axis) : lapsePrincipal c (z.metric c p) N i x -
      lapsePrincipal c (z.metric c p) M i x =
      A * ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * D k l := by
    simp only [lapsePrincipal, ← mul_sub, ← Finset.sum_sub_distrib, hD, B, A]
  have hSum :
      (∑ i, ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * D k l) =
      2 * b ^ 2 * (grad2 N x - grad2 M x) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset Axis))
      (f := fun i l => (B i i * B _ l - B i _ * B i l) * D _ l)]
    simp only [← Finset.sum_mul, hCoeff, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [kr, ite_mul, grad2, D, Finset.sum_sub_distrib]
  simp only [Hamiltonian.momentum_trace, gaugeTrace, h₀, ← Finset.sum_sub_distrib]
  simp_rw [show ∀ a b c d : ℝ, a - (b + c) - (a - (b + d)) = -(c - d) by intros; ring,
    hLap, Finset.sum_neg_distrib, ← Finset.mul_sum, hSum]
  ring

open QG.Canonical
open QG.Canonical.Energy (position_smooth tensor_fields_symm)

/-- The TT cancellation applies to the actual free reconstruction in the
native stationary chart, with the native conformal entry `1 + u`. -/
theorem radial_flatRicci_trace_energyData (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) (p : Potentials) (hu : ContDiff ℝ 2 p.u) (x : Space3) :
    ∑ i, flatRicci ((Energy.data y).metric c p) i i x = -2 * grad2 p.u x := by
  let G := (Energy.data y).metric c p
  have hG (i j : Axis) : (fun x => G x i j) =
      fun x => (1 + p.u x) * kr i j + c.kappa * position y (tt i j) x := rfl
  have hSmooth : MatSmooth 2 G := fun i j => by
    rw [hG]
    exact ((contDiff_const.add hu).mul contDiff_const).add (contDiff_const.mul (position_smooth hy _))
  have hSymm (x : Space3) (i j : Axis) : G x i j = G x j i := by
    rw [congrFun (hG i j) x, congrFun (hG j i) x,
      show kr i j = kr j i by simp [kr, eq_comm], (tensor_fields_symm hy i j).1]
  have hD (i j k : Axis) (r : Space3) : entryD G k i j r =
      partialD p.u k r * kr i j + c.kappa * partialD (position y (tt i j)) k r := by
    unfold entryD
    rw [hG]
    have h₁ := (hu.differentiable (by decide) r).const_add (1 : ℝ)
    have h₂ := (position_smooth hy (tt i j)).differentiable (by decide) r
    rw [partialD, fderiv_fun_add (h₁.mul_const _) (h₂.const_mul _),
      fderiv_mul_const h₁, fderiv_const_mul h₂, fderiv_const_add]
    simp only [partialD, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hDiv (j : Axis) : flatDiv G j = partialD (fun x => 1 + p.u x) j := by
    funext r
    simp only [flatDiv, hD, Finset.sum_add_distrib, ← Finset.mul_sum,
      (free_transverse hy).2.1 j r, mul_zero, add_zero]
    simp [kr, mul_ite, partialD, fderiv_const_add]
  have hTrace : (fun x => ∑ i, G x i i) = fun x => 3 * (1 + p.u x) := by
    funext r
    simp_rw [fun i => congrFun (hG i i) r]
    simp [kr, Finset.sum_add_distrib, ← Finset.mul_sum, position_tt_trace hy r]
    ring
  have hlap : grad2 (fun x => 1 + p.u x) x = grad2 p.u x := by
    have h (i : Axis) : partialD (fun x => 1 + p.u x) i = partialD p.u i := by
      funext r
      simp [partialD, fderiv_const_add]
    simp only [grad2, h]
  rw [← hlap]
  exact radial_flatRicci_trace_of_conformal_TT hSmooth hSymm hDiv hTrace x

/-- In the actual free chart the frozen scalar curvature Hessian sees
only the conformal Laplacian. This statement compares native spatial
metrics with equal values and first spatial jets at the given point. -/
theorem radial_scalarCurvature_hessian_energyData (c : Constants) {y z : Amp}
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (p q : Potentials)
    (hp : ContDiff ℝ 2 p.u) (hq : ContDiff ℝ 2 q.u) (x : Space3)
    (h₀ : (Energy.data y).metric c p x = (Energy.data z).metric c q x)
    (h₁ : ∀ k i j, entryD ((Energy.data y).metric c p) k i j x =
      entryD ((Energy.data z).metric c q) k i j x)
    (hdet : ((Energy.data y).metric c p x).det ≠ 0)
    {b : ℝ} (hB : ∀ i j, ((Energy.data y).metric c p x)⁻¹ i j = b * kr i j) :
    scalar3 ((Energy.data y).metric c p) x - scalar3 ((Energy.data z).metric c q) x =
      (-2 * b ^ 2) * (grad2 p.u x - grad2 q.u x) := by
  have hSmooth (v : Amp) (hv : SmoothEnergy v) (r : Potentials) (hr : ContDiff ℝ 2 r.u) :
      MatSmooth 2 ((Energy.data v).metric c r) := fun i j =>
    ((contDiff_const.add hr).mul contDiff_const).add (contDiff_const.mul (position_smooth hv _))
  rw [radial_scalarCurvature_change_of_secondJet
    (hSmooth y hy p hp) (hSmooth z hz q hq) h₀ h₁ hdet hB,
    radial_flatRicci_trace_energyData c hy p hp, radial_flatRicci_trace_energyData c hz q hq]
  ring

/-- The flat transport and divergence factors in the momentum trace
vanish identically for the native free plus longitudinal momentum field. -/
theorem radial_lieMomentum_trace_energyData (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) (p : Potentials) (hY : ∀ j, ContDiff ℝ 2 (p.Y j))
    (V : Vector3) (x : Space3) :
    let P := (Energy.data y).momentum c p
    (∑ i, lieMomentum P V i x) =
      -(∑ i, ∑ k, (P x k i * partialD (V i) k x + P x i k * partialD (V i) k x)) := by
  let P := (Energy.data y).momentum c p
  have hP (i j : Axis) : (fun x => P x i j) = fun x => velocity y (tt i j) x / c.kappa +
      partialD (p.Y j) i x + partialD (p.Y i) j x -
        2 / 3 * kr i j * ∑ k, partialD (p.Y k) k x := rfl
  have hTr (r : Space3) : ∑ i, P r i i = 0 := by
    simp_rw [fun i => congrFun (hP i i) r]
    simp only [kr, ite_true, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, (free_transverse hy).2.2.1 r, zero_div, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Axis]
    ring
  have hPd (i j : Axis) : DifferentiableAt ℝ (fun x => P x i j) x := by
    rw [hP]
    have hV : DifferentiableAt ℝ (fun r => velocity y (tt i j) r / c.kappa) x := by
      simp only [div_eq_mul_inv]
      exact ((Energy.velocity_smooth hy (tt i j)).differentiable (by decide) x).mul_const _
    have hG (a b : Axis) := (partialD_smooth (m := 1) (hY b) a).differentiable one_ne_zero x
    exact ((hV.add (hG i j)).add (hG j i)).sub
      ((DifferentiableAt.fun_sum fun k _ => hG k k).const_mul _)
  have hD (k : Axis) : (∑ i, entryD P k i i x) = 0 := by
    unfold entryD
    rw [← partialD_sum _ (f := fun i r => P r i i) (fun i _ => hPd i i),
      funext hTr]
    simp [partialD]
  change (∑ i, lieMomentum P V i x) = _
  simp only [lieMomentum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => V k x * entryD P k i i x),
    Finset.sum_comm (f := fun i k => partialD (V k) k x * P x i i)]
  simp only [← Finset.mul_sum, hD, hTr, mul_zero, Finset.sum_const_zero, add_zero, zero_sub, neg_add]
  change _ = -(∑ i, ∑ k, P x k i * partialD (V i) k x) +
    -(∑ i, ∑ k, P x i k * partialD (V i) k x)
  ring

end QG.Scalar.Geometry.Dirichlet
