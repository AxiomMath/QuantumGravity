import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSchedule
import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork

/-! Differentiation in operator norm on the installed finite aperture,
and smoothness of its capped armed control on the full kit. -/

noncomputable section
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}
variable {E : Base x d R} {T : Ports E t}

open private opticalPhase opticalPhase_norm opticalPhase_continuous
  from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private beltRegisterSplit from QG.Scalar.BlackHoles.Records.OpticalTransport.ArmedOpticalLift
open private cutoffRemoveAll referenceSplit referenceHilbert from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

private theorem phase_hasDerivAt (L : Route t) (q : ℝ) :
    HasDerivAt (opticalPhase L)
      (-Complex.I • (opticalPhase L q * opticsTransport L.light)) q := by
  let b := EuclideanSpace.basisFun (Fin L.light.n) ℂ
  let A (j : Fin L.light.n) : (Dits L.light.n).E →L[ℂ] Op (Dits L.light.n) :=
    ContinuousLinearMap.smulRightL ℂ _ _ (innerSL ℂ (b j))
  have hsum (S : Op (Dits L.light.n)) :
      (∑ j : Fin L.light.n, A j (S (b j))) = S := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply]
    change (∑ j : Fin L.light.n, ⟪b j, v⟫_ℂ • S (b j)) = _

    simp_rw [← S.map_smul]
    rw [← map_sum, b.sum_repr']
  have hterm (j : Fin L.light.n) :
      HasDerivAt (fun s => A j (opticalPhase L s (b j)))
        (A j ((-Complex.I • (opticalPhase L q * opticsTransport L.light)) (b j))) q := by
    have hv := spectral_forward_hasDerivAt L.light.Z (opticsTransport_graph L.light (b j)) q
    exact ((A j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q hv
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  rw [hsum] at h
  simpa only [hsum] using h

private theorem phase_contDiff (L : Route t) (n : ℕ) :
    ContDiff ℝ n (opticalPhase L) := by
  induction n with
  | zero => exact contDiff_zero.mpr (opticalPhase_continuous L)
  | succ n ih =>
    have hd : deriv (opticalPhase L) =
        fun q => -Complex.I • (opticalPhase L q * opticsTransport L.light) :=
      funext fun q => (phase_hasDerivAt L q).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
    refine ⟨fun q => (phase_hasDerivAt L q).differentiableAt, by simp, ?_⟩
    exact (show ContDiff ℝ n (fun _ : ℝ => -Complex.I) from contDiff_const).smul
      (ih.mul contDiff_const)

private def adjointReal (K : Hilbert) : Op K →L[ℝ] Op K where
  toFun A := A.adjoint
  map_add' A B := ContinuousLinearMap.adjoint.map_add A B
  map_smul' r A := by
    change (r • A).adjoint = r • A.adjoint
    simp only [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

theorem beltGenerator_contDiff (B : Belt x H L δ) (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n B.generator := by
  have hm := routeMean_contDiff L hR n
  have hd := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((n : ℕ∞ω) + 1) L.m by exact_mod_cast routeMean_contDiff L hR (n+1))).2.2
  have hU := (phase_contDiff L n).comp hm
  have hUA := (adjointReal (Dits L.light.n)).contDiff.comp hU
  rw [funext (beltGenerator_formula B)]
  exact (((hU.mul contDiff_const).mul hUA).add (hd.smul contDiff_const)).sub contDiff_const

private def cappedBeltLift (B : Belt x H L δ) : Op (Dits L.light.n) →L[ℂ] Op x.H :=
  let K := referenceHilbert x.H (BeltIndex L)
  let W := cutoffRemoveAll B.frame (guard d R)
  let C := (ContinuousLinearMap.compL ℂ x.H.E K.E K.E).flip W
  let A := ContinuousLinearMap.compL ℂ x.H.E K.E x.H.E W.adjoint
  A.comp (C.comp ((referenceSplit x.H _).left.pull.comp (beltRegisterSplit L).right.pull))

private theorem cappedBeltLift_norm (B : Belt x H L δ) (S : Op (Dits L.light.n)) :
    ‖cappedBeltLift B S‖ ≤ (guard d R : ℝ) * ‖S‖ := by
  change ‖cappedOccupationLift B.frame (guard d R) ((beltRegisterSplit L).right.pull S)‖ ≤ _
  exact (cappedOccupationLift_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left (pullNorm (beltRegisterSplit L).right.toOperation S)
      (Nat.cast_nonneg _))

theorem cappedBeltGenerator_contDiff (B : Belt x H L δ) (hR : 0 < R) (n : ℕ) :
    ContDiff ℝ n (cappedBeltGenerator B) :=
  ((cappedBeltLift B).restrictScalars ℝ).contDiff.comp (beltGenerator_contDiff B hR n)

theorem armedBeltGenerator_contDiff (B : Belt x H L δ) (Z : PortBank T) (scalar : ℝ)
    (hR : 0 < R) (n : ℕ) {ramp : ℝ → ℝ} (hramp : ContDiff ℝ n ramp) :
    ContDiff ℝ n (armedBeltGenerator B Z scalar ramp) := by
  let J := transportSplit E.kit.split E.placed.symm
  let A := canonicalArmingOperator Z
  let cost := scalar * guard d R * bandwidth R
  change ContDiff ℝ n (fun q => ramp q •
    (A * (J.left.pull (cappedBeltGenerator B q) + cost • (1 : Op E.kit.H)) * A))
  exact hramp.smul ((contDiff_const.mul
    (((J.left.pull.restrictScalars ℝ).contDiff.comp
      (cappedBeltGenerator_contDiff B hR n)).add contDiff_const)).mul contDiff_const)

/-- The two time scales in the operator-norm derivative are the
commutator term quadratic in bandwidth and the causal mean acceleration
term linear in bandwidth. The estimate is uniform in the aperture rank. -/
theorem beltGenerator_deriv_norm_le (B : Belt x H L δ) (hR : 0 < R) (q : ℝ) :
    ‖deriv B.generator q‖ ≤
      180 * bandwidth R ^ 2 * ‖deriv L.m q‖ +
        30 * bandwidth R * ‖deriv (deriv L.m) q‖ := by
  let U := fun s => opticalPhase L (L.m s)
  let D := L.light.H
  let Z := opticsTransport L.light
  let V := deriv L.m q • (-Complex.I • (U q * Z))
  have hm := ((routeMean_contDiff L hR 2).differentiable (by norm_num) q).hasDerivAt
  have hdd := ((routeMean_contDiff L hR 2).differentiable_deriv_two q).hasDerivAt
  have hu : HasDerivAt U V q := (phase_hasDerivAt L (L.m q)).scomp q hm
  have hua : HasDerivAt (fun s => (U s).adjoint) V.adjoint q :=
    (adjointReal (Dits L.light.n)).hasFDerivAt.comp_hasDerivAt q hu
  have hform : B.generator = fun s => U s * D * (U s).adjoint + deriv L.m s • Z - D :=
    funext (beltGenerator_formula B)
  have hv : HasDerivAt B.generator
      ((V * D) * (U q).adjoint + (U q * D) * V.adjoint +
        deriv (deriv L.m) q • Z) q := by
    rw [hform]
    simpa only [Pi.mul_apply, Pi.add_apply, zero_mul, mul_zero, add_zero, sub_zero, zero_smul] using
      ((((hu.mul_const D).mul hua).add (hdd.smul_const Z)).sub_const D)
  have hband : 0 ≤ bandwidth R := div_nonneg (sq_nonneg _) hR.le
  have hU := opticalPhase_norm L (L.m q)
  have hUa : ‖(U q).adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hZ := opticsTransport_norm L.light hR
  have hD := optics_energy_norm L.light hR
  have hV : ‖V‖ ≤ ‖deriv L.m q‖ * (30 * bandwidth R) := by
    dsimp only [V]
    rw [norm_smul, norm_smul]
    simp only [norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU).trans hZ))
      (norm_nonneg _)
  have hVadj : ‖V.adjoint‖ ≤ ‖deriv L.m q‖ * (30 * bandwidth R) := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  rw [hv.deriv]
  calc
    _ ≤ (‖V‖ * ‖D‖ * ‖(U q).adjoint‖ + ‖U q‖ * ‖D‖ * ‖V.adjoint‖) +
        ‖deriv (deriv L.m) q‖ * ‖Z‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      apply add_le_add_left
      apply (norm_add_le _ _).trans
      exact add_le_add
        ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ ≤ (‖deriv L.m q‖ * (30 * bandwidth R) * (3 * bandwidth R) * 1 +
        1 * (3 * bandwidth R) * (‖deriv L.m q‖ * (30 * bandwidth R))) +
        ‖deriv (deriv L.m) q‖ * (30 * bandwidth R) := by
      gcongr
    _ = _ := by ring

theorem cappedBeltGenerator_deriv_norm_le (B : Belt x H L δ) (hR : 0 < R) (q : ℝ) :
    ‖deriv (cappedBeltGenerator B) q‖ ≤
      (guard d R : ℝ) * (180 * bandwidth R ^ 2 * ‖deriv L.m q‖ +
        30 * bandwidth R * ‖deriv (deriv L.m) q‖) := by
  have h := ((beltGenerator_contDiff B hR 1).differentiable (by simp) q).hasDerivAt
  have hcap := ((cappedBeltLift B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q h
  change HasDerivAt (cappedBeltGenerator B) (cappedBeltLift B (deriv B.generator q)) q at hcap
  rw [hcap.deriv]
  exact (cappedBeltLift_norm B _).trans
    (mul_le_mul_of_nonneg_left (beltGenerator_deriv_norm_le B hR q) (Nat.cast_nonneg _))

end QG.Scalar.Records
