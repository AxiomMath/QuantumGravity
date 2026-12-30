import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFar
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSmoothIdentity
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadSmoothColumns

/-! On a fixed middle column, split the masked row into the unmasked
middle row and the finite smooth difference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy middle_project)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- On a middle column fixed by the common carrier, where each retained
shell output from the masked input is also fixed, the masked middle row has the exact
finite smooth correction. -/
theorem broad_middle_restored
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      let D := c.mass * (16 * r j)
      let S := Z.window.datedShell completedSectors (Y.U D)
      ∀ (stage : ℕ → ℕ) b n (v : completedHilbert.E), finiteCount (base c) n v →
        let M := middle c visible stage j
        M v = v → P v = v →
        (∀ i, newtonRawKeep Z.window.d b j i →
          P (S i (Y.mask j i v)) = S i (Y.mask j i v)) →
        middleRow c visible stage (Y.K b) (Y.A true b) j n v =
          middleRow c visible stage (Y.K b) (Y.A false b) j n v +
            (M * broadSmoothDifference Y b j * M) v := by
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp radialDyad_tendsto
  have hEnergyGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).comp radialDyad_tendsto
  filter_upwards [broad_smooth_identity Y hδ ha,
    hGrow.eventually_ge_atTop (16 : ℝ), hEnergyGrow.eventually_ge_atTop (c.mass * 16),
    radialDyad_tendsto.eventually (broad_far_profile_wave Y hδ ha)]
      with j hIdentity hLarge hEnergyLarge hFar
  intro P hP hWave D S stage b n v hv M hM hPv hFix
  let F (i : ℕ) := newtonGlobalSmooth c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)
  let Q := broadEnergyCut c D
  let J : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let keep := newtonRawKeep Z.window.d b j
  let I := (Finset.range (21*j)).filter keep
  let A₀ := Q * Y.A false b n j * Q
  let A₁ := Q * Y.A true b n j * Q
  let T := broadSmoothDifference Y b j
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  have hCount : J v = v := hv
  have hSum : HasSum (fun i => if keep i then S i v else 0) (A₀ v) := by
    have hEval := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum
      ((Y.unmasked b j).identity_sum hD n)
    apply hEval.congr_fun
    intro i
    change (if keep i then S i v else 0) = (if keep i then S i * J else 0) v
    by_cases hi : keep i
    · simp only [ite_eq_left hi, mul_apply_eq_comp, hCount]
    · simp only [ite_eq_right hi, zero_apply]
  have hEnergy : boundedEnergy (base c) D v := by
    have h := middle_energy c visible stage j v
    change boundedEnergy (base c) D (M v) at h
    rwa [hM] at h
  have hNearInput (i : ℕ) (hi : keep i) : Y.mask j i v = F i v := by
    let s := r (Z.window.d + i)
    have hSquare : 16 * r j ≤ s^2 := calc
      _ ≤ (r j)^(1/3 : ℝ) * r j := mul_le_mul_of_nonneg_right hLarge (radialDyad_pos j).le
      _ = (r j)^(1/3 : ℝ) * (r j)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (r j)^(4/3 : ℝ) := by rw [← Real.rpow_add (radialDyad_pos j)]; norm_num
      _ = ((r j)^(2/3 : ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (radialDyad_pos j).le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (radialDyad_pos j).le _) hi.2 2
    have hCap : D ≤ c.mass*s^2 := mul_le_mul_of_nonneg_left hSquare (mass_pos c).le
    have h := (broad_factor Y j i P hWave (boundedEnergy_mono hCap hEnergy)).2
    change Y.mask j i v = F i (P v) at h
    simpa only [hPv] using h
  have hFarInput (i : ℕ) (hi : 21*j ≤ i) : Y.mask j i v = P v := by
    have hCap : D ≤ (r j)^(201/200 : ℝ) := calc
      _ = (c.mass * 16) * r j := by dsimp only [D]; ring
      _ ≤ (r j)^(1/200 : ℝ) * r j :=
        mul_le_mul_of_nonneg_right hEnergyLarge (radialDyad_pos j).le
      _ = (r j)^(1/200 : ℝ) * (r j)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (radialDyad_pos j)]; norm_num
    have hCap' : D ≤ 2*(r j)^(201/200 : ℝ) := hCap.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (radialDyad_pos j).le _) (by norm_num))
    have hRadius : (r j)^(102/100 : ℝ) ≤ r (Z.window.d + i) := calc
      _ ≤ (r j)^21 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      _ ≤ _ := by
        unfold r
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    apply completedSectors.ext
    intro m
    filter_upwards [hFar (j := j) (i := i) (boundedEnergy_mono hCap' hEnergy) hRadius m,
      hWave m v] with k hk hPk
    exact hk.trans hPk.symm
  have hComm (i : ℕ) (u : completedHilbert.E) : P (F i u) = F i (P u) := by
    apply completedSectors.ext
    intro m
    let s := r (Z.window.d+i)
    let l : ℝ := Z.window.J i
    filter_upwards [hWave m (F i u), hWave m u,
      newton_global_smooth_wave c δ a (r j) s l m (P u),
      newton_global_smooth_wave c δ a (r j) s l m u] with k hpF hp hFp hF
    change completedSectors.wave m (F i (P u)) k = _ at hFp
    change completedSectors.wave m (F i u) k = _ at hF
    rw [hpF, hFp, hp, hF, smul_smul, smul_smul, mul_comm]
  let correction (i : ℕ) : completedHilbert.E :=
    if i ∈ I then F i (S i (F i v)) - S i v else 0
  have hFinite : HasSum correction (T v) := by
    have hPrefix : (∑ i ∈ I, correction i) = T v := by
      have hEq : (∑ i ∈ I, correction i) = ∑ i ∈ I, (F i (S i (F i v)) - S i v) :=
        Finset.sum_congr rfl fun i hi => ite_eq_left hi
      rw [hEq]
      change _ = ((∑ i ∈ I, F i * S i * F i) - ∑ i ∈ I, S i) v
      simp only [Finset.sum_sub_distrib, sub_apply, sum_apply, mul_apply_eq_comp]
    rw [← hPrefix]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  have hCombined := hSum.add hFinite
  have hRestored : P (A₀ v + T v) = A₀ v + T v := by
    refine ((P.hasSum hCombined).congr_fun ?_).unique hCombined
    intro i
    change (if keep i then S i v else 0) + correction i =
      P ((if keep i then S i v else 0) + correction i)
    by_cases hi : i ∈ I
    · have hk := (Finset.mem_filter.mp hi).2
      have hCancel : S i v + (F i (S i (F i v)) - S i v) = F i (S i (F i v)) := by abel
      simp only [ite_eq_left hk, correction, ite_eq_left hi, hCancel]
      rw [hComm i, ← hNearInput i hk, hFix i hk]
    · by_cases hk : keep i
      · have hLate : 21*j ≤ i := by
          by_contra! h
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hk⟩)
        have hMask := (hFarInput i hLate).trans hPv
        have h := hFix i hk
        rw [hMask] at h
        simp only [ite_eq_left hk, correction, ite_eq_right hi, add_zero, h]
      · simp only [ite_eq_right hk, correction, ite_eq_right hi, add_zero, map_zero]
  have hCorrection : A₁ v = A₀ v + T v := by
    have h := hIdentity P hP hWave b n v hv
    change A₁ v = P ((A₀+T) (P v)) at h
    simpa only [hPv, add_apply, hRestored] using h
  have hQM : Q * M = M := ContinuousLinearMap.ext (middle_energy c visible stage j)
  have hMQ : M * Q = M := by
    have hSelfM : IsSelfAdjoint M := (middle_project c visible stage j).1
    have hSelfQ : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
    simpa only [star_mul, hSelfM.star_eq, hSelfQ.star_eq] using congrArg star hQM
  have hSandwich (A : Op completedHilbert) : M * (Q * A * Q) * M = M * A * M := by
    calc
      _ = (M * Q) * A * (Q * M) := by simp only [mul_assoc]
      _ = _ := by rw [hMQ, hQM]
  have hApplied : (M * A₁ * M) v = (M * A₀ * M) v + (M * T * M) v := by
    change M (A₁ (M v)) = M (A₀ (M v)) + M (T (M v))
    rw [hM, hCorrection, map_add]
  change (M * (Q * Y.A true b n j * Q) * M) v =
    (M * (Q * Y.A false b n j * Q) * M) v + (M * T * M) v at hApplied
  rw [hSandwich, hSandwich] at hApplied
  simp only [middleRow, M, mul_sub, sub_mul, sub_apply]
  change (M * Y.A true b n j * M) v - _ = (M * Y.A false b n j * M) v - _ + (M * T * M) v
  rw [hApplied]
  abel

end QG.Scalar.Dynamics.Radiation
