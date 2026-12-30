import QG.Scalar.Laboratory.Communication.Controllers.FrameSpin
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! Rest-rotation covariance of the literal labelled laboratory frame. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open QG.Scalar.Binding (vacancyLorentzRotation vacancyShellIsometry vacancyShellIsometry_apply
  vacancyShellIsometry_measurePreserving)
open QG.Scalar.Binding.BindingSourceRotation (spinMix spinWeight wave_boost_rest)
open private labelSectors splitHigh_pull positionRow_integrable from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

local notation "rot" => vacancyLorentzRotation
local notation "shellRot" => vacancyShellIsometry

private theorem wave_rest_rotated (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n : ℕ) (v : x.H.E) :
    let R := (rot A hA).val
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ,
      x.F.wave n (x.F.boost A v) (shellRot R n k) σ = spinMix R (x.F.wave n v k) σ := by
  let R := (rot A hA).val
  have h := (vacancyShellIsometry_measurePreserving R n).quasiMeasurePreserving.ae
    (wave_boost_rest x.F A hA n v)
  dsimp only
  filter_upwards [h] with k hk σ
  have hInv : shellRot R.symm n (shellRot R n k) = k := by
    funext i
    simp only [vacancyShellIsometry_apply, R.symm_apply_apply]
  have hWave : x.F.wave n (x.F.boost A v) (shellRot R n k) σ =
      spinMix R (x.F.wave n v (shellRot R.symm n (shellRot R n k))) σ := hk σ
  rwa [hInv] at hWave

private theorem selected_wave_rest (D : Labels x j) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (n : ℕ) (v : x.H.E) :
    let R := (rot A hA).val
    ∀ᵐ k ∂(volume : Measure (Shell n)),
      x.F.wave n (D.U (x.F.boost A v)) (shellRot R n k) = spinMix R (x.F.wave n (D.U v) k) := by
  let R := (rot A hA).val
  have h := (vacancyShellIsometry_measurePreserving R n).quasiMeasurePreserving.ae
    (D.selects n (x.F.boost A v))
  dsimp only
  filter_upwards [h, wave_rest_rotated A hA n v, D.selects n v] with k hLeft hWave hRight
  funext σ
  rw [hLeft σ, hWave σ]
  unfold spinMix
  by_cases hσ : multiplier c j (shellRot R n k) σ
  · rw [ite_eq_left hσ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change spinWeight R σ τ * x.F.wave n v k τ = spinWeight R σ τ * x.F.wave n (D.U v) k τ
    by_cases hτ : spinWeight R σ τ = 0
    · simp only [hτ, zero_mul]
    rw [hRight τ, ite_eq_left ((multiplier_rest_spin c j R k hτ).mp hσ)]
  · rw [ite_eq_right hσ]
    symm
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : spinWeight R σ τ = 0
    · rw [hτ, zero_mul]
    rw [hRight τ, ite_eq_right (fun h' => hσ ((multiplier_rest_spin c j R k hτ).mpr h')), mul_zero]

private theorem shellRotation_append (R : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ} (p : Forty) (k : Shell m) :
    Fin.append (shellRot R 40 p) (shellRot R m k) = shellRot R (40 + m) (Fin.append p k) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    simp only [vacancyShellIsometry_apply, Fin.append_left, Fin.append_right]

private theorem momentum_rest (D : Labels x j) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    let R := (rot A hA).val
    ∀ᵐ p ∂(volume : Measure Forty), D.momentum (x.F.boost A v) (shellRot R 40 p) =
      x.F.boost A (D.momentum v p) := by
  let R := (rot A hA).val
  have hSector (m : ℕ) : ∀ᵐ p ∂(volume : Measure Forty),
      x.F.wave m (D.momentum (x.F.boost A v) (shellRot R 40 p)) =ᵐ[volume]
        x.F.wave m (x.F.boost A (D.momentum v p)) := by
    have hSelected := splitHigh_pull (m := m) (selected_wave_rest D A hA (40 + m) v)
    have hRead := (vacancyShellIsometry_measurePreserving R 40).quasiMeasurePreserving.ae
      ((D.reads (x.F.boost A v)).2.2 m)
    filter_upwards [hSelected, hRead, (D.reads v).2.2 m] with p hp hRead' hBase
    have hReadRot := (vacancyShellIsometry_measurePreserving R m).quasiMeasurePreserving.ae hRead'
    have hM : ∀ᵐ k ∂(volume : Measure (Shell m)),
        x.F.wave m (D.momentum (x.F.boost A v) (shellRot R 40 p)) (shellRot R m k) =
          x.F.wave m (x.F.boost A (D.momentum v p)) (shellRot R m k) := by
      filter_upwards [hReadRot, hBase, hp, wave_rest_rotated A hA m (D.momentum v p)]
        with k hReadRot hBase hp hBoost
      funext a
      rw [hReadRot, hBoost a, hBase]
      change splitHigh x j (D.U (x.F.boost A v)) (shellRot R 40 p) m (shellRot R m k) a =
        spinMix R (splitHigh x j (D.U v) p m k) a
      by_cases hHigh : highSupport c j p
      · have hp' : x.F.wave (40 + m) (D.U (x.F.boost A v)) (shellRot R (40 + m) (Fin.append p k)) =
            spinMix R (x.F.wave (40 + m) (D.U v) (Fin.append p k)) := hp
        have hSplit : splitHigh x j (D.U v) p m k = fun b =>
            (Real.sqrt (((40 + m).factorial : ℝ) / m.factorial) : ℂ) *
              x.F.wave (40 + m) (D.U v) (Fin.append p k) (Fin.append (fun _ : Fin 40 => sc) b) := by
          funext b
          simp only [splitHigh, hHigh, ite_true]
        rw [hSplit]
        simp only [splitHigh, highSupport_rest, hHigh, ite_true, shellRotation_append, hp',
          spinMix_scalar_head]
        simp only [spinMix, Finset.mul_sum, mul_left_comm]
      · simp [splitHigh, highSupport_rest, hHigh, spinMix]
    have hBack := (vacancyShellIsometry_measurePreserving R.symm m).quasiMeasurePreserving.ae hM
    filter_upwards [hBack] with k hk
    have hInv : shellRot R m (shellRot R.symm m k) = k := by
      funext i
      simp only [vacancyShellIsometry_apply, R.apply_symm_apply]
    simpa only [hInv] using hk
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

/-- The laboratory frame intertwines a rest Lorentz rotation with rotation of all forty labels. -/
theorem atFrame_rest (D : Labels x j) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v : x.H.E) (X : Forty) :
    D.atFrame (x.F.boost A v) (shellRot (rot A hA).val 40 X) = x.F.boost A (D.atFrame v X) := by
  let R := (rot A hA).val
  let T := shellRot R 40
  let U := x.F.boost A
  have hRow (p : Forty) : positionRow c (physicalS j) (T p) (T X) = positionRow c (physicalS j) p X := by
    simp only [positionRow, T, vacancyShellIsometry_apply, R.inner_map_map]
  calc
    D.atFrame (U v) (T X) = ∫ p, positionRow c (physicalS j) (T p) (T X) • D.momentum (U v) (T p) :=
      ((vacancyShellIsometry_measurePreserving R 40).integral_comp T.toHomeomorph.measurableEmbedding
        (fun p => positionRow c (physicalS j) p (T X) • D.momentum (U v) p)).symm
    _ = ∫ p, U (positionRow c (physicalS j) p X • D.momentum v p) := by
      apply integral_congr_ae
      filter_upwards [momentum_rest D A hA v] with p hp
      rw [hRow, hp, map_smul]
    _ = U (D.atFrame v X) := (unitaryOp U).integral_comp_comm (positionRow_integrable D v X)

end QG.Scalar.Measurements.Laboratory
