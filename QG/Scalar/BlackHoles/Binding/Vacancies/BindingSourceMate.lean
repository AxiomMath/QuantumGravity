import QG.Scalar.BlackHoles.Binding.Vacancies.BindingRealInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

/-! Conjugate reflection of the physical Fock momentum cuts and rest rotations,
and the induced anti-linear isometry on any invariant source subspace. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.BindingSourceMate

variable {c : Constants} (x : Realized c)

private theorem shell_neg_measurePreserving (n : ℕ) :
    MeasurePreserving (fun k : Shell n => -k) volume volume :=
  volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
    (fun _ => Measure.measurePreserving_neg _)

private theorem physical_momentum_neg {n : ℕ} (k : Shell n) :
    Body.momentum c (-k) = -Body.momentum c k := by
  simp only [Body.momentum, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- The actual mate sends physical total momentum to its negative, on every
measurable cut and every Fock vector. -/
theorem momentumCut {S : Set Space3} (hS : MeasurableSet S) :
    Function.Semiconj x.θ.boundary.symmetry.mate (RowMomentum.cut x S)
      (RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' S)) := by
  intro v
  let T := x.θ.boundary.symmetry
  let E : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply E.ext
  intro n
  have hneg : MeasurableSet ((fun q : Space3 => -q) ⁻¹' S) := measurable_neg hS
  filter_upwards [vacancyFock_wave_mate x.F T (RowMomentum.cut x S v) n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae (RowMomentum.cut_wave x hS n v),
    RowMomentum.cut_wave x hneg n (T.mate v),
    vacancyFock_wave_mate x.F T v n] with k h₁ h₂ h₃ h₄
  change x.F.wave n (T.mate (RowMomentum.cut x S v)) k =
    x.F.wave n (RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' S) (T.mate v)) k
  change x.F.wave n (RowMomentum.cut x S v) (-k) =
    (if Body.momentum c (-k) ∈ S then x.F.wave n v (-k) else 0) at h₂
  rw [h₁, h₃, h₄]
  funext σ
  simp only [QG.Boson.mateSector, Set.mem_preimage, physical_momentum_neg] at h₂ ⊢
  by_cases hk : -Body.momentum c k ∈ S <;> simp [h₂, hk, QG.Boson.mateSector]

private theorem spinEntry_conj (R : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Component) :
    conj (BindingSourceRotation.spinEntry R a b) = BindingSourceRotation.spinEntry R a b := by
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨r, s⟩ | b <;>
    simp [BindingSourceRotation.spinEntry, map_mul]

private theorem spinWeight_conj (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (σ τ : Spins n) :
    conj (BindingSourceRotation.spinWeight R σ τ) = BindingSourceRotation.spinWeight R σ τ := by
  simp only [BindingSourceRotation.spinWeight, map_prod, spinEntry_conj]

/-- Each rest-fixing Lorentz action has real spin weights and a linear spatial
pullback, so it commutes with the actual Fock mate. -/
theorem rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Function.Commute x.θ.boundary.symmetry.mate (x.F.boost A) := by
  intro v
  let T := x.θ.boundary.symmetry
  let R := (vacancyLorentzRotation A hA).val
  let E : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  apply E.ext
  intro n
  filter_upwards [vacancyFock_wave_mate x.F T (x.F.boost A v) n,
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae
      (BindingSourceRotation.wave_boost_rest x.F A hA n v),
    BindingSourceRotation.wave_boost_rest x.F A hA n (T.mate v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (vacancyFock_wave_mate x.F T v n)] with k h₁ h₂ h₃ h₄
  funext σ
  change x.F.wave n (T.mate (x.F.boost A v)) k σ =
    x.F.wave n (x.F.boost A (T.mate v)) k σ
  have hneg : vacancyShellIsometry R.symm n (-k) = -vacancyShellIsometry R.symm n k :=
    map_neg _ _
  change ∀ τ, x.F.wave n (x.F.boost A v) (-k) τ =
    BindingSourceRotation.spinMix R (x.F.wave n v (vacancyShellIsometry R.symm n (-k))) τ at h₂
  rw [congrFun h₁ σ, QG.Boson.mateSector, h₂ σ, hneg, h₃ σ, h₄]
  simp only [QG.Boson.mateSector, BindingSourceRotation.spinMix, map_sum, map_mul, spinWeight_conj]
  rfl

variable (Q : Submodule ℂ x.H.E)
variable (hQ : MapsTo x.θ.boundary.symmetry.mate (Q : Set x.H.E) Q)

/-- The actual Fock mate restricted to any invariant complex subspace.
Involutivity makes this a bijective isometry without a closure assumption. -/
def restrict : Q ≃ₛₗᵢ[starRingEnd ℂ] Q where
  toFun v := ⟨x.θ.boundary.symmetry.mate v.val, hQ v.property⟩
  invFun v := ⟨x.θ.boundary.symmetry.mate v.val, hQ v.property⟩
  left_inv v := Subtype.ext (x.θ.boundary.symmetry.involutive v.val)
  right_inv v := Subtype.ext (x.θ.boundary.symmetry.involutive v.val)
  map_add' v w := Subtype.ext ((bindingRealFockMate x.θ.boundary.symmetry).map_add v.val w.val)
  map_smul' a v := Subtype.ext ((bindingRealFockMate x.θ.boundary.symmetry).map_smulₛₗ a v.val)
  norm_map' v := (bindingRealFockMate x.θ.boundary.symmetry).norm_map v.val

@[simp] theorem restrict_apply (v : Q) :
    (restrict x Q hQ v).val = x.θ.boundary.symmetry.mate v.val := rfl

theorem restrict_involutive : Function.Involutive (restrict x Q hQ) :=
  fun v => Subtype.ext (x.θ.boundary.symmetry.involutive v.val)

include hQ in
/-- Invariance under one cut gives invariance under its reflected cut on a
mate-invariant subspace. -/
theorem reflected_cut_mapsTo {S : Set Space3} (hS : MeasurableSet S)
    (hcut : MapsTo (RowMomentum.cut x S) (Q : Set x.H.E) Q) :
    MapsTo (RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' S)) (Q : Set x.H.E) Q := by
  intro v hv
  have h := momentumCut x hS (x.θ.boundary.symmetry.mate v)
  rw [x.θ.boundary.symmetry.involutive v] at h
  exact h ▸ hQ (hcut (hQ hv))

/-- The restricted mate conjugates the restricted cut to the reflected cut. -/
theorem restrict_momentumCut {S : Set Space3} (hS : MeasurableSet S)
    (hcut : MapsTo (RowMomentum.cut x S) (Q : Set x.H.E) Q) :
    Function.Semiconj (restrict x Q hQ)
      (fun v : Q => ⟨RowMomentum.cut x S v.val, hcut v.property⟩)
      (fun v : Q => ⟨RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' S) v.val,
        reflected_cut_mapsTo x Q hQ hS hcut v.property⟩) :=
  fun v => Subtype.ext (momentumCut x hS v.val)

/-- The restricted mate commutes with any rest rotation preserving the source. -/
theorem restrict_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hrot : MapsTo (x.F.boost A) (Q : Set x.H.E) Q) :
    Function.Commute (restrict x Q hQ) (fun v : Q => ⟨x.F.boost A v.val, hrot v.property⟩) :=
  fun v => Subtype.ext (rotation x A hA v.val)

end QG.Scalar.Binding.BindingSourceMate
