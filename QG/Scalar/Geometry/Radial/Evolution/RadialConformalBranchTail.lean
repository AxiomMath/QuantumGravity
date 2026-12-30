import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Uniform ADM and conformal tails from the actual regular chart envelope. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (units jetAux)

open private ordered_spatialDerivative_le_constraintsNorm
  from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

private theorem radialLongitudinal_lpNorm_le {Y : Vector3} {B : ℝ}
    (hY : ∀ i j : Axis, MemLp (partialD (Y i) j) 2 volume ∧
      lpNorm (partialD (Y i) j) 2 volume ≤ B) (i j : Axis) :
    MemLp (fun x => radialLongitudinal Y x i j) 2 volume ∧
      lpNorm (fun x => radialLongitudinal Y x i j) 2 volume ≤ 4 * B := by
  let D (i j : Axis) := partialD (Y i) j
  let T := ∑ k : Axis, D k k
  let c := 2 / 3 * kr i j
  have hT : MemLp T 2 volume := memLp_finsetSum' _ fun k _ => (hY k k).1
  have h₀ : lpNorm T 2 volume ≤ 3 * B := by
    refine (lpNorm_sum_le (fun k (_ : k ∈ Finset.univ) => (hY k k).1) (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun k _ => (hY k k).2).trans_eq ?_
    simp [Axis, Fintype.card_fin]
  have hc : ‖c‖ ≤ 2 / 3 := by
    by_cases h : i = j <;> norm_num [c, kr, h]
  have hEq : (fun x => radialLongitudinal Y x i j) = (D i j + D j i) - c • T := by
    funext x
    simp [radialLongitudinal, D, c, T, Finset.sum_apply]
  rw [hEq]
  have hA := (hY i j).1.add (hY j i).1
  refine ⟨hA.sub (hT.const_smul c), (lpNorm_sub_le hA (by norm_num)).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm]
  calc
    _ ≤ (B + B) + (2 / 3) * (3 * B) := add_le_add
      ((lpNorm_add_le (hY i j).1 (by norm_num)).trans
        (add_le_add (hY i j).2 (hY j i).2))
      (mul_le_mul hc h₀ lpNorm_nonneg (by norm_num))
    _ = _ := by ring

/-- One chart envelope and one order-two energy cap bound the ADM mass
and the exterior squared L² gradients of every selected regular radial
solve, in physical spatial Lebesgue measure. -/
theorem onBranch_radial_conformal_slot_tail (B : ℕ → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {y q : Amp} {a : Aux} {d : ℝ}
      {solve : Amp → Aux} {ψ : ℝ → ℝ},
      QG.Canonical.BH.onBranch y a 6 d B solve →
      xNorm 6 (toEnergy units q - y) < d →
      xNorm 2 (toEnergy units q) ≤ X →
      ScalarOnly (toEnergy units q) →
      regularSolve q (solve (toEnergy units q)) ψ →
      mass ψ ≤ M ∧ ∀ R > (0 : ℝ), ∀ i : Axis,
        let F := partialD (solve (toEnergy units q)).1.1 i
        ∫ x in {x : Space3 | R < ‖x‖}, F x ^ 2 ≤ C / R := by
  obtain ⟨U, hU, hu⟩ := onBranch_radial_conformal_upper B
  let G := max (B 0) 0
  let M := U / 2 * (3 * (2 * X) ^ 2) + 1 / 2 * (2 * X) ^ 2 +
    16 * Real.pi * U * (9 * (4 * G) ^ 2)
  let C := 4 * Real.pi * (2 * U ^ 3 * M) ^ 2
  have hG : 0 ≤ G := le_max_right _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM, C, by dsimp only [C]; positivity, ?_⟩
  intro y q a d solve ψ hbranch hnear hx hscalar hs
  let u := toEnergy units q
  let b := solve u
  have hy := hs.1
  have hcap := hu hbranch hnear hs
  have hjet := ((hbranch.2 u hy hnear).2.2 (0 : Amp) x_zero (by simp) 0).2
  have hj : jetAux (fun s : ℝ => solve (u + s • (0 : Amp))) 0 = b := by
    simp only [b, jetAux, iteratedDeriv_zero, smul_zero, add_zero]
  rw [hj] at hjet
  have hY (i j : Axis) : MemLp (partialD (b.1.2 i) j) 2 volume ∧
      lpNorm (partialD (b.1.2 i) j) 2 volume ≤ G := by
    have hb := (ordered_spatialDerivative_le_constraintsNorm
      (auxiliarySlot_mem b (false, some i)) [j] (by simp) (by simp)).trans hjet
    change eLpNorm (partialD (b.1.2 i) j) 2 volume ≤ ENNReal.ofReal (B 0) at hb
    exact And.intro ((hs.2.1.regular _ (auxiliarySlot_mem b (false, some i))).2.2 j)
      (by simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)
  have hP (i j : Axis) : MemLp (fun x => spatialMomentum units u b x i j) 2 volume ∧
      lpNorm (fun x => spatialMomentum units u b x i j) 2 volume ≤ 4 * G := by
    rw [scalar_momentum_longitudinal units hscalar]
    exact radialLongitudinal_lpNorm_le hY i j
  have hRate {f : Function3} (h : eLpNorm f 2 volume ≤ ENNReal.ofReal (2 * xNorm 2 u)) :
      lpNorm f 2 volume ≤ 2 * X := by
    have hb := h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx (by norm_num)))
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal (show 0 ≤ 2 * X by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hPos (i : Axis) : lpNorm (partialD (position u sc) i) 2 volume ≤ 2 * X :=
    hRate (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hy sc).2
  have hVel : lpNorm (velocity u sc) 2 volume ≤ 2 * X :=
    hRate (velocityDerivative_l2_xNorm_two [] (by simp) hy sc).2
  have hMass := regularSolve_adm_upper_of_physical_rates hs hcap (fun i j => (hP i j).1)
  have hPosSum : (∑ i, lpNorm (partialD (position u sc) i) 2 volume ^ 2) ≤ 3 * (2 * X) ^ 2 := by
    refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hPos i) 2)).trans_eq ?_
    simp [Axis, Fintype.card_fin]
  have hPSum : (∑ i : Axis, ∑ j : Axis, lpNorm (fun x => spatialMomentum units u b x i j) 2 volume ^ 2)
      ≤ 9 * (4 * G) ^ 2 := by
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => pow_le_pow_left₀ lpNorm_nonneg (hP i j).2 2))).trans_eq ?_
    simp [Axis, Fintype.card_fin]
    ring
  have hmass : mass ψ ≤ M := hMass.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hPosSum (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hVel 2) (by norm_num)))
    (mul_le_mul_of_nonneg_left hPSum (by positivity)))
  refine ⟨hmass, fun R hR i => ?_⟩
  let F := partialD b.1.1 i
  let E := {x : Space3 | R < ‖x‖}
  let v (x : Space3) := ψ ‖x‖ ^ 4 - 1
  have hEq : b.1.1 = v := funext fun x => (hs.2.2.1 x).2.1
  have htail := regularSolve_conformal_gradient_tail hs hU hM hmass hcap hR
  have hF (x : Space3) : F x ^ 2 ≤ ‖fderiv ℝ v x‖ ^ 2 := by
    have h := (fderiv ℝ v x).le_opNorm (axis i)
    rw [show ‖axis i‖ = 1 by simp [axis], mul_one] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq' (by simp [F, hEq, partialD, Real.norm_eq_abs])
  have hfa : AEStronglyMeasurable (fun x => F x ^ 2) (volume.restrict E) :=
    ((partialD_continuous ((hs.2.1.regular _ (auxiliarySlot_mem b (false, none))).1 1) i).pow 2).aestronglyMeasurable
  have hDom : ∀ᵐ x ∂volume.restrict E, F x ^ 2 ≤ ‖fderiv ℝ v x‖ ^ 2 := .of_forall hF
  have hFi : IntegrableOn (fun x => F x ^ 2) E := htail.1.mono' hfa
    (hDom.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg (F x))] using hx)
  exact (integral_mono_ae hFi htail.1 hDom).trans htail.2

end QG.Scalar.Geometry
