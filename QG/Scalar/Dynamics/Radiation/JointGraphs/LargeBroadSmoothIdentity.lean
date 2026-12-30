import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadColumnSquare
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGlobalPrice
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFactor

/-! The finite global correction with the common carrier outside both terms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

/-- The compressed masked row is the common carrier sandwich of the
compressed unmasked row plus the smooth correction on the finite prefix. -/
theorem broad_smooth_identity
    {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a) (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ (P : Op completedHilbert), NewtonColourMask c P →
      (∀ n v, ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        ((newtonColourExclusion c W Ec (r j)).value n k : ℂ) • completedSectors.wave n v k) →
      let D := c.mass * (16 * r j)
      let Q := broadEnergyCut c D
      let S := Z.window.datedShell completedSectors (Y.U D)
      let F (i : ℕ) := newtonGlobalSmooth c δ a (r j) (r (Z.window.d + i)) (Z.window.J i)
      ∀ b n (v : completedHilbert.E), finiteCount (base c) n v →
        let I := (Finset.range (21 * j)).filter (newtonRawKeep Z.window.d b j)
        let T := (∑ i ∈ I, F i * S i * F i) - ∑ i ∈ I, S i
        (Q * Y.A true b n j * Q) v = (P * (Q * Y.A false b n j * Q + T) * P) v := by
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp radialDyad_tendsto
  filter_upwards [broad_global_carrier_identity Y hδ ha, hGrow.eventually_ge_atTop (16 : ℝ)]
    with j hIdentity hLarge
  intro P hP hWave D Q S F b n v hv I T
  have hD : 0 ≤ D := mul_nonneg (mass_pos c).le (by positivity [radialDyad_pos j])
  have hQ : Q * Q = Q := by
    let E : Spectrum completedHilbert := (base c).F.energy
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hQSelf : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
  have hShell (i : ℕ) (hi : i ∈ I) :
      Y.mask j i * S i * Y.mask j i = P * F i * S i * F i * P := by
    let B := Y.mask j i
    let s := r (Z.window.d + i)
    have hKeep := (Finset.mem_filter.mp hi).2
    have hSquare : 16 * r j ≤ s^2 := calc
      _ ≤ (r j)^(1/3 : ℝ) * r j := mul_le_mul_of_nonneg_right hLarge (radialDyad_pos j).le
      _ = (r j)^(1/3 : ℝ) * (r j)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (r j)^(4/3 : ℝ) := by rw [← Real.rpow_add (radialDyad_pos j)]; norm_num
      _ = ((r j)^(2/3 : ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (radialDyad_pos j).le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (radialDyad_pos j).le _) hKeep.2 2
    have hCap : D ≤ c.mass * s^2 := mul_le_mul_of_nonneg_left hSquare (mass_pos c).le
    have hBQ : B * Q = P * F i * Q := by
      apply ContinuousLinearMap.ext
      intro u
      have hu : boundedEnergy (base c) D (Q u) := by
        change (Q * Q) u = Q u
        rw [hQ]
      exact (broad_factor Y j i P hWave (boundedEnergy_mono hCap hu)).1
    have hQB : Q * B = Q * F i * P := by
      have hB : IsSelfAdjoint B := (Y.masks j i).self
      have hF : IsSelfAdjoint (F i) :=
        (newton_global_smooth_mask c δ a (r j) s (Z.window.J i)).self
      simpa only [star_mul, hQSelf.star_eq, hB.star_eq, hF.star_eq, hP.self.star_eq, mul_assoc]
        using congrArg star hBQ
    have hS : Q * S i * Q = S i := Y.windows.project hD i
    change B * S i * B = _
    calc
      _ = B * (Q * S i * Q) * B := by rw [hS]
      _ = (B * Q) * S i * (Q * B) := by simp only [mul_assoc]
      _ = (P * F i) * (Q * S i * Q) * (F i * P) := by rw [hBQ, hQB]; simp only [mul_assoc]
      _ = _ := by rw [hS]; simp only [mul_assoc]
  have hSum : (∑ i ∈ I, Y.mask j i * S i * Y.mask j i) =
      P * (∑ i ∈ I, F i * S i * F i) * P := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => (hShell i hi).trans (by simp only [mul_assoc])
  rw [hIdentity P hP hWave b n v hv, hSum]
  change (P * (Q * Y.A false b n j * Q) * P) v +
    (P * (∑ i ∈ I, F i * S i * F i) * P) v - (P * (∑ i ∈ I, S i) * P) v =
    (P * (Q * Y.A false b n j * Q + T) * P) v
  simp only [T, mul_add, mul_sub, add_mul, sub_mul, add_apply, sub_apply, add_sub_assoc]

end QG.Scalar.Dynamics.Radiation
