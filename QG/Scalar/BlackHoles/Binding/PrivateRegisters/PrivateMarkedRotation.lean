import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerIsometry
import QG.Canonical.BlackHoles.BodyPlacement

/-! Scalar radial markers preserve rest-Lorentz singlets in the physical Fock space. -/

noncomputable section

open Filter MeasureTheory QG.Canonical
open QG.ScalarModel hiding assemble
open scoped BigOperators Classical

namespace QG.Scalar.Binding.PrivateMarkedRotation

open BindingSourceRotation (spinMix spinWeight wave_boost_rest)
open MovingBlockSymmetrization (assemble)
open ReserveFibre (symmetrization)
open private spinWeight_toScalar spinMix_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
open private oneDate_compose_shell_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerIsometry

private def rotateSector (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (f : Sector n) : Sector n :=
  fun k σ => spinMix R (f (vacancyShellIsometry R.symm n k)) σ

private theorem spinMix_addSlot (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (f : Spins n → ℂ) (g : Spins 3 → ℂ) (σ : Spins (n + 3)) :
    spinMix R (fun η => f (fun i => η (Fin.castAdd 3 i)) *
        g (fun i => η (Fin.natAdd n i))) σ =
      spinMix R f (fun i => σ (Fin.castAdd 3 i)) *
        spinMix R g (fun i => σ (Fin.natAdd n i)) := by
  let e : Spins n × Spins 3 ≃ Spins (n + 3) := Fin.appendEquiv n 3
  unfold spinMix
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [e, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, spinWeight,
    Fin.prod_univ_add]
  ring

private theorem spinMix_marker (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {g : Sector 3} (hscalar : ∀ k σ, g k σ ≠ 0 → σ = (fun _ => sc))
    (k : Shell 3) (σ : Spins 3) : spinMix R (g k) σ = g k σ := by
  unfold spinMix
  rw [Finset.sum_eq_single (fun _ => sc)]
  · rw [spinWeight_toScalar]
    by_cases h : σ = fun _ => sc
    · simp [h]
    · simp [h, (not_ne_iff.mp fun hn => h (hscalar k σ hn))]
  · intro η _ hη
    rw [not_ne_iff.mp (fun hn => hη (hscalar k η hn)), mul_zero]
  · simp

private theorem rotate_addSlot (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (f : Sector n) (g : Sector 3)
    (hscalar : ∀ k σ, g k σ ≠ 0 → σ = (fun _ => sc))
    (hradial : ∀ (S : Space3 ≃ₗᵢ[ℝ] Space3) k σ, g (S ∘ k) σ = g k σ) :
    rotateSector R (addSlot f g) = addSlot (rotateSector R f) g := by
  funext k σ
  let k₁ : Shell n := fun i => k (Fin.castAdd 3 i)
  let k₂ : Shell 3 := fun i => k (Fin.natAdd n i)
  change spinMix R (fun η => f (R.symm ∘ k₁) (fun i => η (Fin.castAdd 3 i)) *
      g (R.symm ∘ k₂) (fun i => η (Fin.natAdd n i))) σ =
    spinMix R (f (R.symm ∘ k₁)) (fun i => σ (Fin.castAdd 3 i)) *
      g k₂ (fun i => σ (Fin.natAdd n i))
  rw [spinMix_addSlot, spinMix_marker R hscalar, hradial]

private theorem assemble_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ}
    (f : Sector (n + 3)) :
    assemble (n := n) (h := 0) (l := 3) (rotateSector R f) =
      rotateSector R (assemble (n := n) (h := 0) (l := 3) f) := by
  funext k σ
  let w (π : Equiv.Perm (Fin (n + 3))) (η : Spins (n + 3)) :=
    f (vacancyShellIsometry R.symm _ k ∘ π) (η ∘ π)
  change (symmetrization n 0 3 : ℂ) *
      ((∑ π : Equiv.Perm (Fin (n + 3)), rotateSector R f (k ∘ π) (σ ∘ π)) / _) =
    spinMix R (fun η => (symmetrization n 0 3 : ℂ) * ((∑ π, w π η) / _)) σ
  have hπ (π : Equiv.Perm (Fin (n + 3))) :
      rotateSector R f (k ∘ π) (σ ∘ π) = spinMix R (w π) σ :=
    spinMix_perm R _ π σ
  simp only [hπ, spinMix, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun π _ => by ring

private theorem assemble_addSlot_congr {n : ℕ} {f f' : Sector n}
    (hf : f =ᵐ[volume] f') (g : Sector 3) :
    assemble (n := n) (h := 0) (l := 3) (addSlot f g) =ᵐ[volume]
      assemble (n := n) (h := 0) (l := 3) (addSlot f' g) := by
  filter_upwards [oneDate_compose_shell_ae hf] with k hk
  funext σ
  simp only [assemble, symmetrize, Pi.smul_apply, smul_eq_mul, addSlot, Function.comp_apply]
  simp_rw [hk]

/-- Appending a scalar radial three-particle marker and symmetrizing its
sector preserves the physical rest-Lorentz singlet property. -/
theorem marked_singlet {c : Constants} (x : Realized c) {n : ℕ} (u w : x.H.E)
    (hu : BodyPlacement.RotationSinglet x u) (g : Sector 3)
    (hscalar : ∀ k σ, g k σ ≠ 0 → σ = (fun _ => sc))
    (hradial : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) k σ, g (R ∘ k) σ = g k σ)
    (hw₀ : ∀ m, m ≠ n + 3 → x.F.wave m w =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) w =ᵐ[volume]
      assemble (n := n) (h := 0) (l := 3) (addSlot (x.F.wave n u) g)) :
    BodyPlacement.RotationSinglet x w := by
  intro A hA
  let R := (vacancyLorentzRotation A hA).val
  have hu' : rotateSector R (x.F.wave n u) =ᵐ[volume] x.F.wave n u := by
    have h := wave_boost_rest x.F A hA n u
    rw [hu A hA] at h
    filter_upwards [h] with k hk
    exact funext fun σ => (hk σ).symm
  apply (RowTableSpectrum.sectors x).ext
  intro m
  change x.F.wave m (x.F.boost A w) =ᵐ[volume] x.F.wave m w
  have hrot := wave_boost_rest x.F A hA m w
  by_cases hm : m = n + 3
  · subst m
    let f := assemble (n := n) (h := 0) (l := 3) (addSlot (x.F.wave n u) g)
    have hmarked : rotateSector R f =ᵐ[volume] f := by
      dsimp only [f]
      rw [← assemble_rotate, rotate_addSlot R _ _ hscalar hradial]
      exact assemble_addSlot_congr hu' g
    have hpull :=
      (vacancyShellIsometry_measurePreserving R.symm (n + 3)).quasiMeasurePreserving.ae hw
    filter_upwards [hrot, hpull, hw, hmarked] with k hr hp hk hmark
    change x.F.wave (n + 3) w (vacancyShellIsometry R.symm (n + 3) k) =
      f (vacancyShellIsometry R.symm (n + 3) k) at hp
    change x.F.wave (n + 3) w k = f k at hk
    rw [hk, ← hmark]
    funext σ
    rw [hr σ, rotateSector, hp]
  · have hpull :=
      (vacancyShellIsometry_measurePreserving R.symm m).quasiMeasurePreserving.ae (hw₀ m hm)
    filter_upwards [hrot, hpull, hw₀ m hm] with k hr hp hk
    change x.F.wave m w (vacancyShellIsometry R.symm m k) = 0 at hp
    rw [hk]
    funext σ
    rw [hr σ, hp]
    simp [spinMix]

end QG.Scalar.Binding.PrivateMarkedRotation
