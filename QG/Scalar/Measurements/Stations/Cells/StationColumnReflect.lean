import QG.Scalar.Measurements.Stations.Cells.StationColumnGauge
import QG.Scalar.Measurements.Stations.Rays.StationPolarSwitch

/-! Time reversal and rotation of the stationary polar wave operator. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "P" => ℝ × ℝ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => Fin 2 → ℝ

private def reflectTime : P →L[ℝ] P :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private abbrev direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : P) (F : P → E) (p : P) : E := fderiv ℝ F p v

local notation "dt" => direction (1,0)
local notation "dx" => direction (0,1)

private def columnAction : N →L[ℝ] (D →L[ℝ] D) :=
  (show N →ₗ[ℝ] (D →L[ℝ] D) from
    { toFun := fun M => (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := by
        intro M K
        apply ContinuousLinearMap.ext
        exact add_mulVec M K
      map_smul' := by
        intro c M
        apply ContinuousLinearMap.ext
        exact smul_mulVec c M }).toContinuousLinearMap

private theorem reflect_mulVec_contDiffAt {n : ℕ∞ω} {M : P → N} {U : P → D} {p : P}
    (hM : ContDiffAt ℝ n M p) (hU : ContDiffAt ℝ n U p) :
    ContDiffAt ℝ n (fun q => M q *ᵥ U q) p :=
  (columnAction.contDiff.comp_contDiffAt p hM).clm_apply hU

private theorem reflect_mulVec_direction {M : P → N} {U : P → D} {p : P}
    (hM : DifferentiableAt ℝ M p) (hU : DifferentiableAt ℝ U p) (v : P) :
    direction v (fun q => M q *ᵥ U q) p =
      direction v M p *ᵥ U p + M p *ᵥ direction v U p := by
  have h := ((columnAction.hasFDerivAt.comp p hM.hasFDerivAt).clm_apply hU.hasFDerivAt).fderiv
  have hv := congrArg (fun L : P →L[ℝ] D => L v) h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply] at hv
  rw [add_comm] at hv
  exact hv

private theorem reflect_direction_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : P → E} {p : P} (hF : ContDiffAt ℝ 2 F p) (v : P) :
    ContDiffAt ℝ 1 (direction v F) p :=
  (hF.fderiv_right (by decide)).clm_apply contDiffAt_const

private theorem reflect_mulVec_direction_twice {M : P → N} {U : P → D} {p : P}
    (hM : ContDiffAt ℝ 2 M p) (hU : ContDiffAt ℝ 2 U p) (v : P) :
    direction v (direction v (fun q => M q *ᵥ U q)) p =
      (direction v (direction v M) p *ᵥ U p + direction v M p *ᵥ direction v U p) +
        (direction v M p *ᵥ direction v U p + M p *ᵥ direction v (direction v U) p) := by
  have hNear : direction v (fun q => M q *ᵥ U q) =ᶠ[𝓝 p]
      fun q => direction v M q *ᵥ U q + M q *ᵥ direction v U q := by
    filter_upwards [hM.eventually (by decide), hU.eventually (by decide)] with q hMq hUq
    exact reflect_mulVec_direction (hMq.differentiableAt (by decide))
      (hUq.differentiableAt (by decide)) v
  have hMv := reflect_direction_contDiffAt hM v
  have hUv := reflect_direction_contDiffAt hU v
  have hM₁ : ContDiffAt ℝ 1 M p := hM.of_le (by decide)
  have hU₁ : ContDiffAt ℝ 1 U p := hU.of_le (by decide)
  change fderiv ℝ _ p v = _
  rw [hNear.fderiv_eq (𝕜 := ℝ), fderiv_fun_add
    (reflect_mulVec_contDiffAt hMv hU₁).differentiableAt_one
    (reflect_mulVec_contDiffAt hM₁ hUv).differentiableAt_one, _root_.add_apply]
  exact congrArg₂ (· + ·)
    (reflect_mulVec_direction hMv.differentiableAt_one hU₁.differentiableAt_one v)
    (reflect_mulVec_direction hM₁.differentiableAt_one hUv.differentiableAt_one v)

private theorem reflect_direction {F : P → D} {p : P}
    (hF : DifferentiableAt ℝ F (reflectTime p)) (v : P) :
    direction v (F ∘ reflectTime) p = direction (reflectTime v) F (reflectTime p) :=
  congrArg (fun L : P →L[ℝ] D => L v)
    (hF.hasFDerivAt.comp p reflectTime.hasFDerivAt).fderiv

private theorem reflect_direction_twice {F : P → D} {p : P}
    (hF : ContDiffAt ℝ 2 F (reflectTime p)) (v : P) :
    direction v (direction v (F ∘ reflectTime)) p =
      direction (reflectTime v) (direction (reflectTime v) F) (reflectTime p) := by
  have hNear : direction v (F ∘ reflectTime) =ᶠ[𝓝 p]
      direction (reflectTime v) F ∘ reflectTime := by
    filter_upwards [reflectTime.continuous.continuousAt.tendsto.eventually
      (hF.eventually (by decide))] with q hq
    exact reflect_direction (hq.differentiableAt (by decide)) v
  change fderiv ℝ _ p v = _
  rw [hNear.fderiv_eq (𝕜 := ℝ)]
  exact reflect_direction
    (reflect_direction_contDiffAt hF (reflectTime v)).differentiableAt_one v

private theorem reflect_direction_smooth {M : P → N} (hM : ContDiff ℝ ∞ M) (v : P) :
    ContDiff ℝ ∞ (direction v M) :=
  (hM.fderiv_right (by simp)).clm_apply contDiff_const

theorem stationColumnReflect {A Q : P → N} (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q)
    (hSkew : ∀ p, (A p)ᵀ = -A p) :
    ∃ O B R : P → N, ContDiff ℝ ∞ O ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ R ∧
      (∀ p, (O p)ᵀ * O p = 1 ∧ O p * (O p)ᵀ = 1) ∧
      ∀ (Z : P → D) (p : P), ContDiffAt ℝ 2 Z (-p.1,p.2) →
        let Y := fun q : P => O q *ᵥ Z (-q.1,q.2)
        ContDiffAt ℝ 2 Y p ∧
        fderiv ℝ Y p (1,0) = fderiv ℝ O p (1,0) *ᵥ Z (-p.1,p.2) -
          O p *ᵥ fderiv ℝ Z (-p.1,p.2) (1,0) ∧
        ∀ a : ℝ, stationPolarOperator A (fun q => (a/q.2^2) • (1:N) + Q q) Y p =
          O p *ᵥ stationPolarOperator B (fun q => (a/q.2^2) • (1:N) + R q) Z (-p.1,p.2) := by
  obtain ⟨O, hO, hOrth, hGauge⟩ := stationColumnGauge hA hSkew
  let K (p : P) := dt (dt O) p - dx (dx O) p +
    (2 : ℝ) • (A p * (dx O p - dt O p)) + Q p * O p
  let B : P → N := (fun p => (O p)ᵀ * (A p * O p - dx O p)) ∘ reflectTime
  let R : P → N := (fun p => (O p)ᵀ * K p) ∘ reflectTime
  let transposeMap : N →L[ℝ] N :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hTranspose : ContDiff ℝ ∞ (fun p => (O p)ᵀ) := transposeMap.contDiff.comp hO
  have hOt := reflect_direction_smooth hO (1,0)
  have hOx := reflect_direction_smooth hO (0,1)
  have hK : ContDiff ℝ ∞ K :=
    (((reflect_direction_smooth hOt (1,0)).sub (reflect_direction_smooth hOx (0,1))).add
      ((hA.mul (hOx.sub hOt)).const_smul (2 : ℝ))).add (hQ.mul hO)
  have hB : ContDiff ℝ ∞ B :=
    (hTranspose.mul ((hA.mul hO).sub hOx)).comp reflectTime.contDiff
  have hR : ContDiff ℝ ∞ R := (hTranspose.mul hK).comp reflectTime.contDiff
  refine ⟨O, B, R, hO, hB, hR, hOrth, ?_⟩
  intro Z p hZ
  let q := reflectTime p
  let U := Z ∘ reflectTime
  let Y (z : P) := O z *ᵥ U z
  change ContDiffAt ℝ 2 Z q at hZ
  have hU : ContDiffAt ℝ 2 U p := hZ.comp p reflectTime.contDiff.contDiffAt
  have hOp : ContDiffAt ℝ 2 O p := hO.contDiffAt.of_le (by simp)
  have hOd := hOp.differentiableAt (by decide)
  have hUd := hU.differentiableAt (by decide)
  have hZd := hZ.differentiableAt (by decide)
  have hTimeDir : reflectTime (1,0) = -((1,0) : P) := by
    ext <;> norm_num [reflectTime]
  have hSpaceDir : reflectTime (0,1) = ((0,1) : P) := by
    ext <;> norm_num [reflectTime]
  have hUt : dt U p = -dt Z q := by
    simpa only [hTimeDir, direction, map_neg] using reflect_direction hZd (1,0)
  have hUx : dx U p = dx Z q := by
    simpa only [hSpaceDir] using reflect_direction hZd (0,1)
  have hUtt : dt (dt U) p = dt (dt Z) q := by
    have hNeg : direction (-((1,0) : P)) Z = fun z => -dt Z z := by
      funext z
      exact (fderiv ℝ Z z).map_neg _
    have h := reflect_direction_twice hZ (1,0)
    rw [hTimeDir, hNeg] at h
    simpa only [direction, fderiv_fun_neg, _root_.neg_apply, map_neg, neg_neg] using h
  have hUxx : dx (dx U) p = dx (dx Z) q := by
    simpa only [hSpaceDir] using reflect_direction_twice hZ (0,1)
  have hYt : dt Y p = dt O p *ᵥ Z q - O p *ᵥ dt Z q := by
    rw [reflect_mulVec_direction hOd hUd (1,0), hUt, mulVec_neg, ← sub_eq_add_neg]
    rfl
  have hYx : dx Y p = dx O p *ᵥ Z q + O p *ᵥ dx Z q := by
    rw [reflect_mulVec_direction hOd hUd (0,1), hUx]
    rfl
  have hYtt := reflect_mulVec_direction_twice hOp hU (1,0)
  have hYxx := reflect_mulVec_direction_twice hOp hU (0,1)
  rw [hUt, hUtt] at hYtt
  rw [hUx, hUxx] at hYxx
  change ContDiffAt ℝ 2 Y p ∧ dt Y p = _ ∧ _
  refine ⟨reflect_mulVec_contDiffAt hOp hU, hYt, ?_⟩
  intro a
  have hSum : dt O p + dx O p = (2 : ℝ) • (A p * O p) := by
    rw [← hGauge p, ← show ((1,0) : P) + (0,1) = (1,1) by ext <;> norm_num]
    exact ((fderiv ℝ O p).map_add _ _).symm
  have hRev : reflectTime q = p := by
    ext <;> simp [q, reflectTime]
  have hOBx : O p * B q = A p * O p - dx O p := by
    change O p * ((O (reflectTime q))ᵀ * (A (reflectTime q) * O (reflectTime q) -
      dx O (reflectTime q))) = _
    rw [hRev, ← mul_assoc, (hOrth p).2, one_mul]
  have hOBt : O p * B q = dt O p - A p * O p := by
    rw [hOBx]
    have h := congrArg (fun M : N => M - dx O p - A p * O p) hSum
    simp only [two_smul] at h
    abel_nf at h ⊢
    exact h.symm
  have hOR : O p * R q = K p := by
    change O p * ((O (reflectTime q))ᵀ * K (reflectTime q)) = _
    rw [hRev, ← mul_assoc, (hOrth p).2, one_mul]
  let c : ℝ := a/p.2^2
  change stationPolarOperator A (fun z => (a/z.2^2) • (1:N) + Q z) Y p =
    O p *ᵥ stationPolarOperator B (fun z => (a/z.2^2) • (1:N) + R z) Z q
  calc
    _ = O p *ᵥ (dt (dt Z) q - dx (dx Z) q) +
        (2 : ℝ) • ((A p * O p - dx O p) *ᵥ dx Z q - (dt O p - A p * O p) *ᵥ dt Z q) +
        (c • O p + K p) *ᵥ Z q := by
      change QG.Scalar.Laboratory.facePolarWaveAt (A p) (c • (1:N) + Q p)
        (O p *ᵥ Z q) (dt Y p) (dx Y p) (dt (dt Y) p) (dx (dx Y) p) = _
      rw [hYt, hYx, hYtt, hYxx]
      ext i
      simp only [QG.Scalar.Laboratory.facePolarWaveAt, K, U, Function.comp_apply, q,
        mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec, add_mul,
        mul_sub, smul_mul_assoc, one_mul, add_mulVec, sub_mulVec, smul_mulVec,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      change _ = O p *ᵥ QG.Scalar.Laboratory.facePolarWaveAt (B q) (c • (1:N) + R q)
        (Z q) (dt Z q) (dx Z q) (dt (dt Z) q) (dx (dx Z) q)
      rw [← hOBx, ← hOBt, ← hOR]
      simp only [QG.Scalar.Laboratory.facePolarWaveAt, mulVec_add, mulVec_sub, mulVec_smul,
        mulVec_mulVec, mul_one, add_mulVec, smul_mulVec]

end QG.Scalar.Measurements.Stations
