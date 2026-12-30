import QG.Scalar.Geometry.Radial.Evolution.RadialConformalBranchTail
import QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
import QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins
import QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
import Mathlib.MeasureTheory.Integral.Prod

/-! A bound for the actual six-mass symbol in the translated fitted
integral on its active projected orbit. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Boson QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol Dirichlet
open QG.ScalarModel.BH (Schedule units jetAux)
open private radial_ray_hasDerivAt firstAngle radial_deriv_bounds
  from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private regularSolve_laplacian_nonpos from QG.Scalar.Geometry.Radial.Evolution.RadialConformalTail
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private amplitude_sum amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private onBranch_stationary_aux_value_upper from QG.Scalar.Geometry.Radial.Mesh.RadialTransportedStageMargins
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
open private momentum_dilation dilatedEnergy_inv integrate_dilated memLp_dilation
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private radialLongitudinal_lpNorm_le from QG.Scalar.Geometry.Radial.Evolution.RadialConformalBranchTail
open private radial_integral_sq_eq_lpNorm from QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass
open private ordered_spatialDerivative_le_constraintsNorm from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

/-- Positive ADM and the tangential momentum cap bound the original
normalized six-sphere defect, with no extra denominator loss in ADM mass. -/
theorem regularSolve_sixSphere_defect_abs_le {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hScalar : ScalarOnly (toEnergy units q)) (hs : regularSolve q a ψ)
    {M P : ℝ} (hMass : 0 < mass ψ) (hMassCap : mass ψ ≤ M)
    (hMom : ∀ x, |spatialMomentum units (toEnergy units q) a x 1 1| ≤ P) :
    |1 - areaMass q a ψ (sSup (sixSphere ψ)) / mass ψ| ≤ 2 + 3 * (6 * M * |units.gamma| * P) ^ 2 := by
  let ρ := sSup (sixSphere ψ)
  let x := radialPoint ρ
  obtain ⟨hRoot, hSlope⟩ := regularSolve_outerSixSphere hs hMass
  have hρ : 0 < ρ := hRoot.1.1
  have hArea : areaRadius ψ ρ = 6 * mass ψ := hRoot.1.2
  have hx : ‖x‖ = ρ := by simp [x, radialPoint, norm_smul, Real.norm_of_nonneg hρ.le, axis]
  have hψ : 1 ≤ ψ ρ := by simpa only [hx] using regularSolve_conformal_ge_one hs x
  have hψpos : 0 < ψ ρ := zero_lt_one.trans_le hψ
  have hEq := hs.2.2.1
  have hReg := hs.2.2.2.1
  have hInt := hs.2.2.2.2.1
  have hDiff := (radial_ray_hasDerivAt (hReg 1) firstAngle hρ).differentiableAt
  have hD := (hasDerivAt_id ρ).mul (hDiff.hasDerivAt.pow 2)
  have hRad : deriv ψ ρ ≤ 0 := (radial_deriv_bounds (hReg 2) hInt (regularSolve_laplacian_nonpos hs) hρ).2
  have hAreaSlope : deriv (areaRadius ψ) ρ ≤ ψ ρ ^ 2 := by
    change deriv (id * ψ ^ 2) ρ ≤ _
    rw [hD.deriv]
    norm_num [Pi.pow_apply]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ρ * (2 * ψ ρ) by positivity) hRad]
  let E := deriv (areaRadius ψ) ρ / ψ ρ ^ 2
  let N := areaRadius ψ ρ * angularCurvature q a ρ / ψ ρ ^ 4
  have hE₀ : 0 ≤ E := div_nonneg (by linarith only [hSlope]) (sq_nonneg _)
  have hE₁ : E ≤ 1 := (div_le_one₀ (by positivity)).mpr hAreaSlope
  have hGeom := (conformal_stationary_geometry hs.2.1 hScalar
    (fun y => (hEq y).2.1) (fun y => (hEq y).1.le)).1
  have hK : angularCurvature q a ρ = units.gamma * ψ ρ ^ 2 *
      spatialMomentum units (toEnergy units q) a x 1 1 := by
    unfold angularCurvature
    change (CommonDevelopment.cauchyData units a (toEnergy units q)).curvature x 1 1 = _
    rw [conformal_curvature hGeom (hEq x).1 (scalar_momentum_trace units hScalar a x), hx]
    rfl
  have hM : 0 ≤ M := hMass.le.trans hMassCap
  have hN : |N| ≤ 6 * M * |units.gamma| * P := by
    dsimp only [N]
    rw [hArea, hK]
    have heq : 6 * mass ψ * (units.gamma * ψ ρ ^ 2 * spatialMomentum units (toEnergy units q) a x 1 1) /
        ψ ρ ^ 4 = (6 * mass ψ * units.gamma * spatialMomentum units (toEnergy units q) a x 1 1) /
        ψ ρ ^ 2 := by field_simp
    rw [heq]
    simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_pos hMass, abs_of_nonneg (sq_nonneg (ψ ρ))]
    refine (div_le_self (by positivity) (one_le_pow₀ hψ)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMassCap (by norm_num)) (abs_nonneg _))
      (hMom x) (abs_nonneg _) (by positivity)
  have hFormula : 1 - areaMass q a ψ ρ / mass ψ = 1 - 3 * (1 - E^2 + N^2) := by
    unfold areaMass
    change 1 - (areaRadius ψ ρ / 2 * (1 - E ^ 2 + N ^ 2)) / mass ψ = _
    rw [hArea]
    field_simp [hMass.ne']
    ring
  change |1 - areaMass q a ψ ρ / mass ψ| ≤ _
  rw [hFormula, abs_le]
  have hE₂ := pow_le_pow_left₀ hE₀ hE₁ 2
  have hN₂ : N^2 ≤ (6 * M * |units.gamma| * P)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg N) hN 2
  constructor
  · linarith only [hN₂, sq_nonneg E]
  · linarith only [hE₂, sq_nonneg N, sq_nonneg (6 * M * |units.gamma| * P)]

/-- Stage validity, an ADM cap and a tangential momentum cap control
exactly the normalized local symbol on the active portion of its tube. -/
theorem stage_localSymbol_abs_le_of_physical_caps {s : Schedule} {j : ℕ} (S : Stage s j)
    (hValid : S.valid) :
    ∃ D > (0 : ℝ), ∀ {z : Amp}, z ∈ S.tube → S.edge < probePower S.probe z →
      let q := S.radialData z
      let ψ := S.conformal q
      ∀ {M P : ℝ}, mass ψ ≤ M →
      (∀ x, |spatialMomentum units (toEnergy units q) (S.solve q) x 1 1| ≤ P) →
      |S.localSymbol z| ≤ (2 + 3 * (6 * M * |units.gamma| * P) ^ 2) / D := by
  obtain ⟨_, lower, hLower, _, _, hLaw⟩ := hValid
  have hEdge := S.edgePositive
  refine ⟨S.edge ^ 2 * lower, by positivity, ?_⟩
  intro z hz hActive q ψ M P hM hMom
  obtain ⟨_, _, _, hNormalization, hs, hMass, _, _, hSymbol⟩ := hLaw z hz
  let A := probePower S.probe z
  let D := normalization S.probe S.cutoff z
  have hD : 0 < D := hLower.trans_le hNormalization
  have hA : 0 < A := S.edgePositive.trans hActive
  have hCut₀ : 0 ≤ S.cutoff A := stage_cutoff_nonnegative S A
  have hCut₁ : S.cutoff A ≤ 1 := by
    have h := S.cutoffStep.2.2.1 (le_max_left A (2 * S.edge))
    rwa [S.cutoffStep.2.2.2.2 _ (le_max_right A (2 * S.edge))] at h
  have hSix : |S.six z| ≤ 2 + 3 * (6 * M * |units.gamma| * P) ^ 2 :=
    regularSolve_sixSphere_defect_abs_le (scalarOnly_spherical_energy _) hs
      (hLower.trans_le hMass) hM hMom
  rw [hSymbol]
  change |S.cutoff A / A ^ 2 * (S.six z / D)| ≤ _
  rw [abs_mul, abs_div, abs_div, abs_of_nonneg hCut₀, abs_of_nonneg (sq_nonneg A), abs_of_pos hD]
  have hDenom : S.edge ^ 2 * lower ≤ A ^ 2 * D :=
    mul_le_mul (pow_le_pow_left₀ S.edgePositive.le hActive.le 2) hNormalization hLower.le (sq_nonneg A)
  calc
    _ = S.cutoff A * |S.six z| / (A ^ 2 * D) := by ring
    _ ≤ (2 + 3 * (6 * M * |units.gamma| * P) ^ 2) / (A ^ 2 * D) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right hCut₁ (abs_nonneg _)).trans (by simpa only [one_mul] using hSix)
    _ ≤ (2 + 3 * (6 * M * |units.gamma| * P) ^ 2) / (S.edge ^ 2 * lower) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDenom

/-- The exact longitudinal momentum on the scalar part of the selected
stationary chart has common spatial L² and pointwise bounds. -/
theorem onBranch_scalar_momentum_bounds (B : ℕ → ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ {y u : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux},
      Canonical.BH.onBranch y a 6 d B solve → SmoothEnergy u → xNorm 6 (u-y) < d → ScalarOnly u →
      (∀ i j : Axis, MemLp (fun x => spatialMomentum units u (solve u) x i j) 2 volume ∧
        lpNorm (fun x => spatialMomentum units u (solve u) x i j) 2 volume ≤ 4 * max (B 0) 0) ∧
      ∀ x, |spatialMomentum units u (solve u) x 1 1| ≤ K := by
  obtain ⟨C, hC, hRep⟩ := exists_auxiliary_of_stationary
  let Q (i j : Axis) := scalarDerivativeBCF [j] (by simp) ∘L slot (false, some i)
  let F := ∑ i : Axis, ∑ j : Axis, ‖Q i j‖
  let D := (Fintype.card SmallBranch.AuxCoordinate : ℝ) * max (B 0) 0
  let K := F * (C * D)
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (Q i j).opNorm_nonneg
  have hK : 0 ≤ K := by dsimp only [K, D]; positivity
  refine ⟨4 * K, by positivity, ?_⟩
  intro y u a d solve chart hu hNear hScalar
  let b := solve u
  have hStat := (chart.2 u hu hNear).1
  have hC₀ : SmallBranch.auxNorm b ≤ D :=
    (onBranch_auxNorm_le_zeroth_bound chart hu hNear).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  obtain ⟨v, hv, _, hV⟩ := hRep hStat
    ⟨onBranch_memLp_derivative chart hu hNear, lt_add_one (SmallBranch.auxNorm b)⟩
  have hJet := ((chart.2 u hu hNear).2.2 (0 : Amp) x_zero (by simp) 0).2
  have he : jetAux (fun t : ℝ => solve (u + t • (0 : Amp))) 0 = b := by
    simp only [b, jetAux, iteratedDeriv_zero, smul_zero, add_zero]
  rw [he] at hJet
  have hL (i j : Axis) : MemLp (partialD (b.1.2 i) j) 2 volume ∧
      lpNorm (partialD (b.1.2 i) j) 2 volume ≤ max (B 0) 0 := by
    have h := (ordered_spatialDerivative_le_constraintsNorm
      (auxiliarySlot_mem b (false, some i)) [j] (by simp) (by simp)).trans hJet
    change eLpNorm (partialD (b.1.2 i) j) 2 volume ≤ ENNReal.ofReal (B 0) at h
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top,
      by simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h⟩
  have hPoint (i j : Axis) (x : Space3) : |partialD (b.1.2 i) j x| ≤ K := by
    change realizeAux v = b at hv
    change |partialD (auxiliarySlot b (false, some i)) j x| ≤ K
    rw [← hv, auxiliarySlot_realizeAux, scalarDerivativeBCF_partialD]
    change ‖Q i j v x‖ ≤ K
    have hQ : ‖Q i j‖ ≤ F := by
      exact (Finset.single_le_sum (fun k _ => (Q i k).opNorm_nonneg) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => (Q k l).opNorm_nonneg) (Finset.mem_univ i))
    refine ((Q i j v).norm_coe_le_norm x).trans (((Q i j).le_opNorm v).trans ?_)
    exact mul_le_mul hQ (hV.trans (mul_le_mul_of_nonneg_left hC₀ hC.le)) (norm_nonneg _) hF
  rw [scalar_momentum_longitudinal units hScalar]
  refine ⟨fun i j => radialLongitudinal_lpNorm_le hL i j, fun x => ?_⟩
  rw [radialLongitudinal]
  have hkr : kr (1 : Axis) 1 = 1 := by simp [kr]
  simp only [Matrix.of_apply, hkr, mul_one]
  have hT : |∑ k : Axis, partialD (b.1.2 k) k x| ≤ 3 * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun k _ => hPoint k k x).trans_eq (by simp [Axis])
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (hPoint 1 1 x) (hPoint 1 1 x)))
    (mul_le_mul_of_nonneg_left hT (by norm_num))).trans_eq (by ring)

private theorem dilation_memLp_two_and_sq {L : ℝ} (hL : 0 < L) {f : Function3}
    (hf : MemLp f 2 volume) :
    let g (x : Space3) := L⁻¹ * f (L⁻¹ • x)
    MemLp g 2 volume ∧ lpNorm g 2 volume ^ 2 = L * lpNorm f 2 volume ^ 2 := by
  intro g
  have hg : MemLp g 2 volume := (memLp_dilation hf (inv_ne_zero hL.ne')).const_mul _
  refine ⟨hg, ?_⟩
  rw [← radial_integral_sq_eq_lpNorm hg, ← radial_integral_sq_eq_lpNorm hf]
  simp only [g, mul_pow]
  exact integrate_dilated hL (fun x => f x ^ 2)

/-- The transported selected regular radial solve has one ADM upper
bound and one pointwise tangential momentum bound over all active ratios.
The costs use the actual order-six chart envelope and the physical order-two
input cap. -/
theorem transported_selected_fitted_physical_caps (B : ℕ → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ M ≥ (0 : ℝ), ∃ P ≥ (0 : ℝ), ∀ {y q : Amp} {a : Aux} {d : ℝ} {solve : Amp → Aux}
      {L : ℝ} {ψ : ℝ → ℝ}, L ∈ Icc (1 / 4 : ℝ) 4 →
      Canonical.BH.onBranch y a 6 d B solve →
      xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units q) - y) < d →
      xNorm 2 (toEnergy units q) ≤ X → ScalarOnly (toEnergy units q) →
      regularSolve q (dilatedSolve L solve (toEnergy units q)) ψ →
      mass ψ ≤ M ∧ ∀ x, |spatialMomentum units (toEnergy units q)
        (dilatedSolve L solve (toEnergy units q)) x 1 1| ≤ P := by
  obtain ⟨U, hU, hField⟩ := onBranch_stationary_aux_value_upper B
  obtain ⟨K, hK, hMomentum⟩ := onBranch_scalar_momentum_bounds B
  let G := 4 * max (B 0) 0
  let M := U / 2 * (3 * (2*X)^2) + 1 / 2 * (2*X)^2 + 16 * Real.pi * U * (36 * G^2)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  refine ⟨M, by dsimp only [M]; positivity, 4*K, by positivity, ?_⟩
  intro y q a d solve L ψ hL chart hNear hXq hScalar hs
  let e := toEnergy units q
  let u := dilatedEnergy L⁻¹ e
  let b := dilatedSolve L solve e
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 1/4).trans_le hL.1
  have hInv : 0 < L⁻¹ := inv_pos.mpr hLpos
  have hLinv : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hLpos]
      linarith only [hL.2]
    · rw [← one_div, div_le_iff₀ hLpos]
      linarith only [hL.1]
  have hu : SmoothEnergy u := fun m => (dilatedEnergy_X_active hLinv (hs.1 m)).1
  have hScalarU : ScalarOnly u := dilatedEnergy_scalarOnly hInv.ne' hScalar
  obtain ⟨hLp, hPoint⟩ := hMomentum chart hu hNear hScalarU
  have hP : spatialMomentum units e b = fun x => L⁻¹ • spatialMomentum units u (solve u) (L⁻¹ • x) := by
    simpa only [u, b, dilatedSolve, dilatedEnergy_inv hLpos] using momentum_dilation hLpos units u (solve u)
  have hCap (x : Space3) : ψ ‖x‖ ≤ U := by
    have h := hField chart hu hNear (L⁻¹ • x)
    change 1 + b.1.1 x ≤ U at h
    rw [(hs.2.2.1 x).2.1] at h
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hUpos.le
      ((by linarith only [h] : ψ ‖x‖ ^ 4 ≤ U).trans (le_self_pow₀ hU (by decide : 4 ≠ 0)))
  have hPT (i j : Axis) : MemLp (fun x => spatialMomentum units e b x i j) 2 volume ∧
      lpNorm (fun x => spatialMomentum units e b x i j) 2 volume ^ 2 ≤ 4 * G^2 := by
    rw [hP]
    obtain ⟨hM, hEq⟩ := dilation_memLp_two_and_sq hLpos (hLp i j).1
    refine ⟨hM, hEq.trans_le ?_⟩
    exact mul_le_mul hL.2 (pow_le_pow_left₀ lpNorm_nonneg (hLp i j).2 2) (sq_nonneg _) (by norm_num)
  have hPSum : (∑ i : Axis, ∑ j : Axis, lpNorm (fun x => spatialMomentum units e b x i j) 2 volume ^ 2)
      ≤ 36 * G ^ 2 := by
    exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hPT i j).2))).trans_eq (by
      simp [Axis]; ring)
  have hRate {f : Function3} (h : eLpNorm f 2 volume ≤ ENNReal.ofReal (2 * xNorm 2 e)) :
      lpNorm f 2 volume ≤ 2 * X := by
    have hh := h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hXq (by norm_num)))
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal (show 0 ≤ 2 * X by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hPos (i : Axis) : lpNorm (partialD (position e sc) i) 2 volume ≤ 2 * X :=
    hRate (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hs.1 sc).2
  have hVel : lpNorm (velocity e sc) 2 volume ≤ 2 * X :=
    hRate (velocityDerivative_l2_xNorm_two [] (by simp) hs.1 sc).2
  have hPosSum : (∑ i, lpNorm (partialD (position e sc) i) 2 volume ^ 2) ≤ 3 * (2 * X) ^ 2 := by
    exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hPos i) 2)).trans_eq (by simp [Axis])
  refine ⟨(regularSolve_adm_upper_of_physical_rates hs hCap (fun i j => (hPT i j).1)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPosSum (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hVel 2) (by norm_num)))
      (mul_le_mul_of_nonneg_left hPSum (by positivity))), ?_⟩
  intro x
  change |spatialMomentum units e b x 1 1| ≤ _
  rw [hP]
  change |L⁻¹ * spatialMomentum units u (solve u) (L⁻¹ • x) 1 1| ≤ _
  rw [abs_mul, abs_of_pos hInv]
  have hFour : L⁻¹ ≤ 4 := hLinv.2
  exact mul_le_mul hFour (hPoint _) (abs_nonneg _) (by norm_num)

private theorem scalar_translate_project_sum {s : Schedule} {j : ℕ} (S : Stage s j)
    (z : Amp) (y : Space3) :
    scalar (DS.translate y (S.project z)) =
      ∑ i : Fin S.modes.d, (∑ k, S.mesh i k * pairAmp (S.modes.b k) z) •
        DS.translate y (scalar (S.modes.b i)) := by
  unfold Stage.project meshProject Matrix.mulVec dotProduct
  funext k c
  cases c <;> simp [scalar, DS.translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm, mul_comm]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem pair_finset_sum_right {ι : Type*} (T : Finset ι) {f : Amp}
    (hf : Amplitude f) (u : ι → Amp) (hu : ∀ i, Amplitude (u i)) :
    pairAmp f (∑ i ∈ T, u i) = ∑ i ∈ T, pairAmp f (u i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, pair_add_right (hu i) (amplitude_sum u T fun j _ => hu j) hf,
      ih, Finset.sum_insert hi]

/-- Probe normalization along the actual projected translated orbit is
Borel measurable. The proof uses the finite mesh coordinates and retains
the original independent physical integration variable. -/
theorem stage_projected_normalization_measurable {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) :
    Measurable (fun y => normalization S.probe S.cutoff (S.project (DS.translate y z))) := by
  let R (i : Fin S.modes.d) (y : Space3) := ∑ k, S.mesh i k * pairAmp (S.modes.b k) (DS.translate y z)
  let F (i : Fin S.count) (k : Fin S.modes.d) (x : Space3) :=
    pairAmp (S.probe i) (DS.translate x (scalar (S.modes.b k)))
  have hR (i : Fin S.modes.d) : Continuous (R i) :=
    continuous_finsetSum _ fun k _ => (pair_translate_continuous (S.modes.valid k) hz).const_mul _
  have hF (i : Fin S.count) (k : Fin S.modes.d) : Continuous (F i k) :=
    pair_translate_continuous (S.probes i).1.1 (amplitude_scalar_part (S.modes.valid k))
  have hPair (i : Fin S.count) (xy : Space3 × Space3) :
      pairAmp (S.probe i) (scalar (DS.translate xy.2 (S.project (DS.translate xy.1 z)))) =
        ∑ k, R k xy.1 * F i k xy.2 := by
    rw [scalar_translate_project_sum]
    let f (k : Fin S.modes.d) := R k xy.1 • DS.translate xy.2 (scalar (S.modes.b k))
    have hf (k : Fin S.modes.d) : Amplitude (f k) :=
      amplitude_smul _ (amplitude_translated (amplitude_scalar_part (S.modes.valid k)) _)
    change pairAmp (S.probe i) (∑ k, f k) = _
    rw [pair_finset_sum_right Finset.univ (S.probes i).1.1 f hf]
    exact Finset.sum_congr rfl fun _ _ => pair_smul_right _ _ _
  have hPower : Continuous (fun xy : Space3 × Space3 =>
      probePower S.probe (DS.translate xy.2 (S.project (DS.translate xy.1 z)))) := by
    simp only [probePower, hPair]
    exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun k _ =>
      ((hR k).comp continuous_fst).mul ((hF i k).comp continuous_snd)).norm.pow 2
  have hWeight : Continuous (fun xy : Space3 × Space3 =>
      weight S.probe S.cutoff (S.project (DS.translate xy.1 z)) xy.2) :=
    (S.cutoffStep.2.1 0).continuous.comp hPower
  exact (hWeight.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The cutoff, probe power and probe normalization are measurable on
the projected orbit. The remaining measurability input is the physical
six-sphere defect on the active set. -/
theorem stage_projected_localSymbol_aestronglyMeasurable_of_six {s : Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) (hValid : S.valid)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hSix : AEStronglyMeasurable (fun y => S.six (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))})) :
    AEStronglyMeasurable (fun y => S.localSymbol (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))}) := by
  let w (y : Space3) := S.project (DS.translate y z)
  let A (y : Space3) := probePower S.probe (w y)
  let U := {y : Space3 | S.edge < A y}
  have hA : Continuous A := (stage_projected_probePower_continuous_tendsto S hz).1
  have hD : Measurable (fun y => normalization S.probe S.cutoff (w y)) :=
    stage_projected_normalization_measurable S hz
  have hC : Measurable (S.cutoff ∘ A) := (S.cutoffStep.2.1 0).continuous.measurable.comp hA.measurable
  have hFactors : AEMeasurable
      (fun y => S.cutoff (A y) / A y ^ 2 * (S.six (w y) / normalization S.probe S.cutoff (w y)))
      (volume.restrict U) :=
    (hC.aemeasurable.div (hA.pow 2).measurable.aemeasurable).mul (hSix.aemeasurable.div hD.aemeasurable)
  obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
  exact hFactors.aestronglyMeasurable.congr <|
    (ae_restrict_iff' (isOpen_lt continuous_const hA).measurableSet).2
      (.of_forall fun y hy => (hLaw (w y) (hProj y hy)).2.2.2.2.2.2.2.2.symm)

/-- On a valid stage, the physical mass and momentum caps discharge the
boundedness clause of the translated fit. Only restricted measurability
of the actual symbol is needed, along with the two tube memberships. -/
theorem stage_onTube_of_fitted_physical_caps {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) (hValid : S.valid) (hInput : z ∈ S.tube)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hMeas : AEStronglyMeasurable (fun y => S.localSymbol (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))}))
    {M P : ℝ}
    (hCaps : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      let q := S.radialData (S.project (DS.translate y z))
      mass (S.conformal q) ≤ M ∧
        ∀ x, |spatialMomentum units (toEnergy units q) (S.solve q) x 1 1| ≤ P) :
    S.onTube z := by
  obtain ⟨D, _, hBound⟩ := stage_localSymbol_abs_le_of_physical_caps S hValid
  refine stage_onTube_of_active_projected S hz hValid.1 hInput hProj hMeas
    ⟨(2 + 3 * (6 * M * |units.gamma| * P) ^ 2) / D, fun y hy => ?_⟩
  exact hBound (hProj y hy) hy (hCaps y hy).1 (hCaps y hy).2

/-- At the selected date, the order-six aperture supplies the physical
caps throughout the active projected orbit. Once the installed solver
and its physical six-sphere defect are supplied there, the translated
fitted integral satisfies the original tube contract. -/
theorem continuation_stage_onTube_of_fitted_overlap
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    {s : Schedule} {j : ℕ} (S : Stage s j) {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {z : Amp} (hz : Amplitude z) (hValid : S.valid) (hInput : z ∈ S.tube)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hPlaced : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      let q := S.radialData (S.project (DS.translate y z))
      let e := toEnergy units q
      S.solve q = dilatedSolve L (A.solve t) e ∧
      xNorm 6 (e - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
        d / (2 * 4 ^ (6 : ℕ)))
    (hSix : AEStronglyMeasurable (fun y => S.six (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))})) :
    S.onTube z := by
  let Xcap := 2 * 4 ^ (2 : ℕ) * (d + xNorm 2 (A.y t))
  have hXcap : 0 ≤ Xcap := by
    have hn : 0 ≤ xNorm 2 (A.y t) := Real.sqrt_nonneg _
    dsimp only [Xcap]
    positivity
  obtain ⟨M, _, K, _, hCaps⟩ := transported_selected_fitted_physical_caps B hXcap
  refine stage_onTube_of_fitted_physical_caps S hz hValid hInput hProj
    (stage_projected_localSymbol_aestronglyMeasurable_of_six S hz hValid hProj hSix)
    (M := M) (P := K) ?_
  obtain ⟨_, _, _, _, _, hLaw⟩ := hValid
  intro y hy
  let w := S.project (DS.translate y z)
  let q := S.radialData w
  let e := toEnergy units q
  let v := dilatedEnergy L⁻¹ e
  obtain ⟨hSolve, hOverlap⟩ := hPlaced y hy
  have hs : SmoothEnergy e := stage_radialData_smoothEnergy S (stage_project_amplitude S _)
  obtain ⟨hv, hNear⟩ := continuation_inverse_dilated_overlap A t hL hs hOverlap
  have hEntrance := (A.lift t).2.1
  obtain ⟨hDiff, hDiffNorm⟩ := lower_X (by decide : 2 ≤ 6) (x_sub (hv 6) (hEntrance 6))
  have hVcap : xNorm 2 v ≤ d + xNorm 2 (A.y t) := by
    calc
      _ = xNorm 2 ((v - A.y t) + A.y t) := by rw [sub_add_cancel]
      _ ≤ xNorm 2 (v - A.y t) + xNorm 2 (A.y t) := xNorm_add_le hDiff (hEntrance 2)
      _ ≤ _ := add_le_add_left (hDiffNorm.trans hNear.le) _
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hEcap : xNorm 2 e ≤ Xcap := by
    rw [← dilatedEnergy_inv hLpos e]
    exact (dilatedEnergy_X_active hL (hv 2)).2.trans
      (mul_le_mul_of_nonneg_left hVcap (by positivity))
  obtain ⟨_, _, _, _, hRegular, _, _, _, _⟩ := hLaw w (hProj y hy)
  change S.solve q = dilatedSolve L (A.solve t) e at hSolve
  change mass (S.conformal q) ≤ M ∧
    ∀ x, |spatialMomentum units e (S.solve q) x 1 1| ≤ K
  rw [hSolve] at hRegular ⊢
  exact hCaps hL chart hNear hEcap (scalarOnly_spherical_energy _) hRegular

end QG.Scalar.Geometry
