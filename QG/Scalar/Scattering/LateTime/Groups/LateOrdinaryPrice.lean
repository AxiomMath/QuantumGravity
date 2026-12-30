import QG.Scalar.Scattering.LateTime.Angles.LateRestRow
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCollisionCeilings
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeBound
import QG.Scalar.Scattering.Collision.Generators.OrdinaryScaleAnchor
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

/-! A uniform logarithmic first-jet price for the ordinary block at small rest mass. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private activeEnergyProduct_lab_le from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff

private theorem lateOrdinary_exp_degree (m l : ℕ) (y : ℝ) :
    Real.exp (((2+m+(2+l) : ℕ) - (4 : ℝ)) * y) = Real.exp y ^ (m+l) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem lateOrdinary_restCurve_eq_scale (A : CollisionData) (c : Constants)
    {m l : ℕ} (p : Shell (2+m)) (q : Shell (2+l)) (i : Spins (2+m)) (j : Spins (2+l)) :
    lateRestCurve (m:=m) (l:=l) (ordinaryBlock A c) p q i j =
      fun y => ordinaryScale c A (2+m+(2+l)) y (2+m) (2+l) p q i j := by
  funext y
  simp only [lateRestCurve, ordinaryScale, ite_true, lateOrdinary_exp_degree]

private theorem lateOrdinary_scaledTotal {r : ℕ} (p : Shell r) (hp : total p = (1,0)) (y : ℝ) :
    total (Real.exp y • p) = (Real.exp y,0) := by
  rw [total_smul _ (Real.exp_nonneg y), hp]
  simp

private theorem lateOrdinary_zeta_eq_one (A : CollisionData) {z R : ℝ}
    (hR : 0 < R) (hz : z ≤ R/2) : A.zeta (z/R) = 1 := by
  have hhalf : z/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  rw [CollisionData.zeta, A.step.2.1 _ (by linarith), sub_zero]

private theorem lateOrdinary_window_eq (A : CollisionData) (c : Constants)
    (R : ℕ → ℝ) (hAnti : Antitone R) (hPos : ∀ n, 0 < R n) {r s : ℕ}
    (p : Shell r) (q : Shell s) (hRA : R (r+s) ≤ A.R (r+s))
    (hz : c.vertex * invariantMass (total p) ≤ R (r+s)/2) :
    ordinaryWindow A c p q = ordinaryWindow (withOrdinaryCeilings A R hAnti hPos) c p q := by
  let mass := invariantMass (total p)
  let z := c.vertex * mass
  let χprod := ∏ B ∈ internal (PairIndex r s),
    A.χ ((1 + Real.log (1/z)) * |squareMass (signedLegs p q) B| / mass^2)
  change A.zeta (z/A.R (r+s)) * χprod = A.zeta (z/R (r+s)) * χprod
  rw [lateOrdinary_zeta_eq_one A (hPos _) hz,
    lateOrdinary_zeta_eq_one A (A.decreasing.2.1 _) (hz.trans (by linarith))]

private theorem lateOrdinary_iteratedDeriv_bound (A' : CollisionData) (c : Constants)
    {m l order : ℕ} (hR : A'.R (2+m+(2+l)) ≤ Real.exp (-2))
    (K : ℝ)
    (hK : ∀ (p : Shell (2+m)) (q : Shell (2+l)) (i : Spins (2+m)) (j : Spins (2+l)),
      total p = total q → (total p).1 ≤ 1 →
      ‖energyNormalizedOrdinaryDerivative A' c (2+m+(2+l)) order 0 p q i j‖ *
        invariantMass (total p)^(m+l) ≤ K)
    (p : Shell (2+m)) (q : Shell (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (hp : total p = (1,0)) (hq : total q = (1,0)) {y : ℝ} (hy : Real.exp y ≤ 1) :
    ‖iteratedDeriv order (lateRestCurve (m:=m) (l:=l) (ordinaryBlock A' c) p q i j) y‖ ≤ K := by
  let d := 2+m+(2+l)
  let p' := Real.exp y • p
  let q' := Real.exp y • q
  have hp' : total p' = (Real.exp y, 0) := lateOrdinary_scaledTotal p hp y
  have hq' : total q' = (Real.exp y, 0) := lateOrdinary_scaledTotal q hq y
  have hcon := hp'.trans hq'.symm
  have hEp : (total p').1 ≤ 1 := by rwa [hp']
  have hEq : (total q').1 ≤ 1 := by rwa [← hcon]
  have hmass : invariantMass (total p') = Real.exp y := by
    rw [hp', invariantMass_rest _ (Real.exp_nonneg y)]
  have hsqrt {r : ℕ} (w : Shell r) (hw : (total w).1 ≤ 1) :
      Real.sqrt (activeEnergyProduct w) ≤ 1 := by
    have hprod := activeEnergyProduct_lab_le w hw
    rw [one_pow] at hprod
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hprod
  let E := Real.sqrt (activeEnergyProduct p') * Real.sqrt (activeEnergyProduct q')
  have hE₀ : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hE₁ : E ≤ 1 :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hsqrt p' hEp)).trans (hsqrt q' hEq)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [lateOrdinary_restCurve_eq_scale]
  change ‖ordinaryScaleDerivative c A' d order y (2+m) (2+l) p q i j‖ ≤ K
  rw [ordinaryScaleDerivative_eq_relative A' c d order _ _ (by omega) (by omega) y y,
    lateOrdinary_exp_degree, sub_self]
  rw [ordinaryScaleDerivative_eq_normalized_mul A' c (by omega) (by omega) d order
    p' q' i j hcon hR h0]
  change ‖((Real.exp y ^ (m+l) : ℝ) : ℂ) *
    (energyNormalizedOrdinaryDerivative A' c d order 0 p' q' i j * (E : ℂ))‖ ≤ K
  rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg y) _), Real.norm_of_nonneg hE₀]
  refine (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (Real.exp_nonneg y) _) (norm_nonneg _))
    hE₁).trans ?_
  rw [mul_comm, ← hmass]
  exact hK p' q' i j hcon hEp

/-- For fixed ordinary arities, the rest-scaled entry and its first logarithmic
derivative have a common uniform bound down to zero mass. -/
theorem late_ordinary_price (A : CollisionData) (c : Constants) (m l : ℕ)
    (hd : 5 ≤ 2+m+(2+l)) :
    ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (p : Shell (2+m)) (q : Shell (2+l)),
        total p = (1,0) → total q = (1,0) → ∀ i j,
        LateRestJet 0 e C
          (lateRestCurve (m:=m) (l:=l) (ordinaryBlock A c) p q i j) := by
  let d := 2+m+(2+l)
  let R (n : ℕ) := min (A.R n) (Real.exp (-2))
  have hAnti : Antitone R := fun _ _ h => min_le_min (A.decreasing.1 h) le_rfl
  have hPos (n : ℕ) : 0 < R n := lt_min (A.decreasing.2.1 n) (Real.exp_pos _)
  let A' := withOrdinaryCeilings A R hAnti hPos
  have hR : A'.R d ≤ Real.exp (-2) := min_le_right _ _
  let e := min 1 (R d / (4*c.vertex))
  have hv := vertex_pos c
  have he : 0 < e := lt_min zero_lt_one (div_pos (hPos d) (mul_pos (by norm_num) hv))
  obtain ⟨K₀, hK₀, hBound₀⟩ := exists_ordinaryDerivative_compensated_bound A m l 0 hd
  obtain ⟨K₁, _, hBound₁⟩ := exists_ordinaryDerivative_compensated_bound A m l 1 hd
  let C := max K₀ K₁ * c.vertex^((d : ℝ)/2) * (c.vertex*1)^((d : ℝ)/2-9/4)
  have hC : 0 ≤ C := by
    unfold C
    positivity [hK₀.trans (le_max_left K₀ K₁), hv]
  refine ⟨e, he, C, hC, ?_⟩
  intro p q hp hq i j y hy
  let f := lateRestCurve (m:=m) (l:=l) (ordinaryBlock A c) p q i j
  let g := lateRestCurve (m:=m) (l:=l) (ordinaryBlock A' c) p q i j
  have hy₁ : Real.exp y ≤ 1 := hy.2.trans (min_le_left _ _)
  have hyR : c.vertex * Real.exp y < R d/2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hv)).mp
      (hy.2.trans (min_le_right 1 (R d / (4*c.vertex))))
    linarith [hPos d]
  have hnear : ∀ᶠ z in 𝓝 y, c.vertex * Real.exp z < R d/2 :=
    (continuous_const.mul Real.continuous_exp).continuousAt.eventually (Iio_mem_nhds hyR)
  have hfg : f =ᶠ[𝓝 y] g := hnear.mono fun z hz => by
    have hmass : invariantMass (total (Real.exp z • p)) = Real.exp z := by
      rw [lateOrdinary_scaledTotal p hp, invariantMass_rest _ (Real.exp_nonneg z)]
    have hwindow := lateOrdinary_window_eq A c R hAnti hPos (Real.exp z • p) (Real.exp z • q)
      (min_le_left _ _) (by rw [hmass]; exact hz.le)
    simp only [f, g, lateRestCurve, ordinaryBlock, hwindow, A']
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcommon {K : ℝ} (hK : K ≤ max K₀ K₁) :
      K * c.vertex^((d : ℝ)/2) * (c.vertex*1)^((d : ℝ)/2-9/4) ≤ C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hv.le _))
      (Real.rpow_nonneg (mul_nonneg hv.le zero_le_one) _)
  have hValue : ‖iteratedDeriv 0 g y‖ ≤ C :=
    lateOrdinary_iteratedDeriv_bound A' c hR C
      (fun u v a b huv hE => (hBound₀ A' rfl hR c zero_le_one u v a b huv hE 0 h0).trans
        (hcommon (le_max_left _ _))) p q i j hp hq hy₁
  have hDeriv : ‖iteratedDeriv 1 g y‖ ≤ C :=
    lateOrdinary_iteratedDeriv_bound A' c hR C
      (fun u v a b huv hE => (hBound₁ A' rfl hR c zero_le_one u v a b huv hE 0 h0).trans
        (hcommon (le_max_right _ _))) p q i j hp hq hy₁
  have hSmooth : ContDiff ℝ 1 f := by
    change ContDiff ℝ 1 (lateRestCurve (m:=m) (l:=l) (ordinaryBlock A c) p q i j)
    rw [lateOrdinary_restCurve_eq_scale]
    exact contDiff_ordinaryScale_entry A c d 1 (by omega) (by omega) p q i j
  refine ⟨hSmooth.contDiffAt, ?_, ?_⟩
  · change ‖f y‖ ≤ C
    simpa only [hfg.eq_of_nhds, iteratedDeriv_zero] using hValue
  · change ‖deriv f y‖ ≤ C
    simpa only [hfg.deriv_eq, iteratedDeriv_one] using hDeriv

end QG.Scalar.Scattering
