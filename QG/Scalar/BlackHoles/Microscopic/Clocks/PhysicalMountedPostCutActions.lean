import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The original travelling and packed-output cuts under the physical actions. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalMountedPostCutActions

open PhysicalPostCut BindingSourceRotation

set_option autoImplicit false

variable {c : Constants} (x : Realized c)

private theorem sign_of_shellCut (P : ∀ n, Shell n → Prop) (D : Op x.H)
    (hD : ∀ v n, ∀ᵐ k ∂volume, x.F.wave n (D v) k = if P n k then x.F.wave n v k else 0)
    (v : x.H.E) : D (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (D v) := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [hD (x.θ.boundary.symmetry.sign v) n, hD v n,
    RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (D v)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (D (x.θ.boundary.symmetry.sign v)) k σ =
    x.F.wave n (x.θ.boundary.symmetry.sign (D v)) k σ
  change ∀ σ, x.F.wave n (x.θ.boundary.symmetry.sign v) k σ =
    RowSign.weight σ * x.F.wave n v k σ at h₃
  change ∀ σ, x.F.wave n (x.θ.boundary.symmetry.sign (D v)) k σ =
    RowSign.weight σ * x.F.wave n (D v) k σ at h₄
  rw [h₁, h₄ σ, h₂]
  by_cases hk : P n k <;> simp [hk, h₃]

private theorem rotation_of_shellCut
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (P : ∀ n, Shell n → Prop) (D : Op x.H)
    (hD : ∀ v n, ∀ᵐ k ∂volume, x.F.wave n (D v) k = if P n k then x.F.wave n v k else 0)
    (hP : ∀ n k, P n (vacancyShellIsometry (vacancyLorentzRotation L hL).val.symm n k) ↔ P n k)
    (v : x.H.E) : D (x.F.boost L v) = x.F.boost L (D v) := by
  let Q := (vacancyLorentzRotation L hL).val
  apply (RowTableSpectrum.sectors x).ext
  intro n
  let pull := vacancyShellIsometry Q.symm n
  have hPull := (vacancyShellIsometry_measurePreserving Q.symm n).quasiMeasurePreserving.ae (hD v n)
  filter_upwards [hD (x.F.boost L v) n, hPull,
    wave_boost_rest x.F L hL n v, wave_boost_rest x.F L hL n (D v)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (D v) (pull k) = if P n (pull k) then x.F.wave n v (pull k) else 0 at h₂
  change x.F.wave n (D (x.F.boost L v)) k σ = x.F.wave n (x.F.boost L (D v)) k σ
  change ∀ σ, x.F.wave n (x.F.boost L v) k σ = spinMix Q (x.F.wave n v (pull k)) σ at h₃
  change ∀ σ, x.F.wave n (x.F.boost L (D v)) k σ = spinMix Q (x.F.wave n (D v) (pull k)) σ at h₄
  have hkPull : P n (pull k) ↔ P n k := hP n k
  rw [h₁, h₄ σ, h₂, hkPull]
  by_cases hk : P n k <;> simp [hk, h₃, spinMix]

private theorem frequency_shellTurn (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (k : Shell n) (j : Fin n) : frequency c (vacancyShellIsometry R n k j) = frequency c (k j) := by
  change frequency c (R (k j)) = frequency c (k j)
  unfold frequency
  rw [R.norm_map]

private theorem travel_shellTurn (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) {n : ℕ} (k : Shell n) :
    PostCut.Travel c s C m (vacancyShellIsometry R n k) ↔ PostCut.Travel c s C m k := by
  simp only [PostCut.Travel, Body.energy, frequency_shellTurn]

private theorem low_shellTurn (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (s : IdleLaw.Setting) {n : ℕ} (k : Shell n) :
    EmissionRest.Low c s (vacancyShellIsometry R n k) ↔ EmissionRest.Low c s k := by
  simp only [EmissionRest.Low, BodyPlacement.lowLegs, Body.energy, roundedSum, sumEnergy, frequency_shellTurn]

theorem beforeCut_sign (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) (v : x.H.E) :
    beforeCut x s C m (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (beforeCut x s C m v) :=
  sign_of_shellCut x (fun _ => PostCut.Travel c s C m) _ (beforeCut_spec x s C m) v

theorem beforeCut_rotation (s : IdleLaw.Setting) (C : ℝ) (m : ℕ)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    beforeCut x s C m (x.F.boost L v) = x.F.boost L (beforeCut x s C m v) :=
  rotation_of_shellCut x L hL (fun _ => PostCut.Travel c s C m) _ (beforeCut_spec x s C m)
    (fun _ => travel_shellTurn (vacancyLorentzRotation L hL).val.symm s C m) v

private theorem afterCut_low_read (s : IdleLaw.Setting) (m : ℕ) (hlow : mass s m ≤ threshold s)
    (v : x.H.E) : ∀ n, ∀ᵐ k ∂volume,
    x.F.wave n (afterCut x s m v) k = if EmissionRest.Low c s k then x.F.wave n v k else 0 := by
  have h := afterCut_spec x s m v
  simpa only [PostCut.After, ite_eq_right (not_lt_of_ge hlow)] using h

theorem afterCut_sign (s : IdleLaw.Setting) (m : ℕ) (v : x.H.E) :
    afterCut x s m (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (afterCut x s m v) := by
  by_cases h : threshold s < mass s m
  · simp [afterCut, h]
  · exact sign_of_shellCut x (fun _ => EmissionRest.Low c s) _ (afterCut_low_read x s m (le_of_not_gt h)) v

theorem afterCut_rotation (s : IdleLaw.Setting) (m : ℕ)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    afterCut x s m (x.F.boost L v) = x.F.boost L (afterCut x s m v) := by
  by_cases h : threshold s < mass s m
  · simp [afterCut, h]
  · exact rotation_of_shellCut x L hL (fun _ => EmissionRest.Low c s) _
      (afterCut_low_read x s m (le_of_not_gt h))
      (fun _ => low_shellTurn (vacancyLorentzRotation L hL).val.symm s) v

end QG.Scalar.Microscopic.PhysicalMountedPostCutActions
