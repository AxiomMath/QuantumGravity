import QG.Scalar.Measurements.Stations.Variation.StationMomentumCoercive

/-! Stability under a change of the load and of the momentum coefficient. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private longitudinal_sub from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private radialLongitudinal_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumStability

set_option autoImplicit false

private theorem momentum_realize_sub (p q : Auxiliary 2) :
    (realizeAux (p - q)).1.2 = (realizeAux p).1.2 - (realizeAux q).1.2 := by
  funext i x
  change scalarDerivativeBCF [] (by simp) (slot (false, some i) (p - q)) x =
    scalarDerivativeBCF [] (by simp) (slot (false, some i) p) x -
      scalarDerivativeBCF [] (by simp) (slot (false, some i) q) x
  rw [map_sub, map_sub, BoundedContinuousFunction.sub_apply]

private theorem momentum_realize_differentiable (p : Auxiliary 2) (i : Axis) :
    Differentiable ℝ ((realizeAux p).1.2 i) :=
  (scalarDerivativeBCF_contDiff (slot (false, some i) p)).differentiable one_ne_zero

private theorem momentum_realize_memLp (p : Auxiliary 2) (i j : Axis) :
    MemLp (partialD ((realizeAux p).1.2 i) j) 2 volume := by
  change MemLp (partialD (scalarDerivativeBCF [] (by simp) (slot (false, some i) p)) j) 2 volume
  rw [scalarDerivativeBCF_partialD]
  exact (Lp.memLp _).ae_eq (scalarDerivativeBCF_ae_L2 [j] (by simp) (by simp)
    (slot (false, some i) p)).symm

/-- Coercivity on the difference of two realized potentials, with the
coefficient difference paired against the reference longitudinal tensor. -/
theorem stationMomentum_difference {δ B M D E : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (k l : Function3) (hk : Continuous k) (hl : Continuous l)
    (hk' : ∀ x, δ ≤ k x ∧ k x ≤ B) (hd : ∀ x, |k x - l x| ≤ D)
    (p q : Auxiliary 2) :
    let A := radialLongitudinal (realizeAux p).1.2
    let G := radialLongitudinal (realizeAux q).1.2
    (∀ i j, MemLp (fun x => G x i j) 2 volume ∧ lpNorm (fun x => G x i j) 2 volume ≤ E) →
    (∀ i : Axis, ∀ f : Test, HasCompactSupport ⇑f →
      |(∫ x : Space3, ∑ j, partialD f j x * (k x * A x i j)) -
        (∫ x : Space3, ∑ j, partialD f j x * (l x * G x i j))| ≤
          M * ∑ j, lpNorm (partialD f j) 2 volume) →
    ∀ i j, MemLp (fun x => A x i j - G x i j) 2 volume ∧
      lpNorm (fun x => A x i j - G x i j) 2 volume ≤ 18 * (M + D*E) / δ := by
  intro A G hG hTest
  have hLong : radialLongitudinal (realizeAux (p - q)).1.2 = A - G := by
    rw [momentum_realize_sub]
    exact longitudinal_sub (momentum_realize_differentiable p) (momentum_realize_differentiable q)
  have hA (i j : Axis) : MemLp (fun x => A x i j) 2 volume :=
    radialLongitudinal_memLp (momentum_realize_memLp p) i j
  have hkLp : MemLp k ∞ volume := memLp_top_of_bound hk.aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (hδ.trans_le (hk' x).1)]; exact (hk' x).2)
  have hdMeas : AEStronglyMeasurable (k - l) volume := (hk.sub hl).aestronglyMeasurable
  have hdBound : ∀ᵐ x ∂volume, ‖(k - l) x‖ ≤ D :=
    .of_forall fun x => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hd x
  have hdLp : MemLp (k - l) ∞ volume := memLp_top_of_bound hdMeas D hdBound
  have hdNorm : lpNorm (k - l) ∞ volume ≤ D := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hdMeas, ← ENNReal.toReal_ofReal hD]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hdBound)
  have hlLp : MemLp l ∞ volume := by
    convert hkLp.sub hdLp using 1
    funext x
    simp only [Pi.sub_apply, sub_sub_cancel]
  have hBound : ∀ i : Axis, ∀ f : Test, HasCompactSupport ⇑f →
      |∫ x : Space3, ∑ j, partialD f j x * (k x * (A x i j - G x i j))| ≤
        (M + D * E) * ∑ j, lpNorm (partialD f j) 2 volume := by
    intro i f hf
    let P (j : Axis) (x : Space3) := partialD f j x * (k x * A x i j)
    let Q (j : Axis) (x : Space3) := partialD f j x * (l x * G x i j)
    let R (j : Axis) (x : Space3) := partialD f j x * ((k x - l x) * G x i j)
    have hF (j : Axis) : MemLp (partialD f j) 2 volume := (testD j f).memLp 2 volume
    have hPA (j : Axis) : MemLp (fun x => k x * A x i j) 2 volume := hkLp.mul (hA i j)
    have hQG (j : Axis) : MemLp (fun x => l x * G x i j) 2 volume := hlLp.mul (hG i j).1
    have hPInt (j : Axis) : Integrable (P j) := (hF j).integrable_mul (hPA j)
    have hQInt (j : Axis) : Integrable (Q j) := (hF j).integrable_mul (hQG j)
    have hWeighted (j : Axis) : MemLp (fun x => (k x - l x) * G x i j) 2 volume :=
      hdLp.mul (hG i j).1
    have hRInt (j : Axis) : Integrable (R j) := (hF j).integrable_mul (hWeighted j)
    have hREntry (j : Axis) : |∫ x, R j x| ≤ (D * E) * lpNorm (partialD f j) 2 volume := by
      have hMul := spatial_lpNorm_mul (r := 2) hdLp (hG i j).1
      have hK : lpNorm (fun x => (k x - l x) * G x i j) 2 volume ≤ D * E :=
        hMul.trans (mul_le_mul hdNorm (hG i j).2 lpNorm_nonneg hD)
      exact (spatial_holder_pair (hF j) (hWeighted j)).2.trans
        ((mul_le_mul_of_nonneg_left hK lpNorm_nonneg).trans_eq (mul_comm _ _))
    have hR : |∫ x, ∑ j, R j x| ≤ D * E * ∑ j, lpNorm (partialD f j) 2 volume := by
      rw [integral_finsetSum _ (fun j _ => hRInt j), Finset.mul_sum, ← Real.norm_eq_abs]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs]
        exact hREntry j)
    have hEq (x : Space3) :
        (∑ j, partialD f j x * (k x * (A x i j - G x i j))) =
        (∑ j, P j x) - (∑ j, Q j x) - ∑ j, R j x := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp [P,Q,R]; ring
    have hPI := integrable_finsetSum Finset.univ fun j _ => hPInt j
    have hQI := integrable_finsetSum Finset.univ fun j _ => hQInt j
    have hRI := integrable_finsetSum Finset.univ fun j _ => hRInt j
    have hSplit :
        (∫ x, (∑ j, P j x) - (∑ j, Q j x) - ∑ j, R j x) =
          (∫ x, (∑ j, P j x) - ∑ j, Q j x) - ∫ x, ∑ j, R j x :=
      integral_sub (hPI.sub hQI) hRI
    simp_rw [hEq]
    rw [hSplit, integral_sub hPI hQI]
    calc
      _ ≤ |(∫ x, ∑ j, P j x) - ∫ x, ∑ j, Q j x| + |∫ x, ∑ j, R j x| := abs_sub _ _
      _ ≤ M * (∑ j, lpNorm (partialD f j) 2 volume) +
          D * E * (∑ j, lpNorm (partialD f j) 2 volume) := add_le_add (hTest i f hf) hR
      _ = _ := by ring
  have h := stationMomentum_coercive hδ hB (add_nonneg hM (mul_nonneg hD hE)) k hk hk'
    (p - q)
  dsimp only at h
  rw [hLong] at h
  exact h hBound

end QG.Scalar.Measurements.Stations
