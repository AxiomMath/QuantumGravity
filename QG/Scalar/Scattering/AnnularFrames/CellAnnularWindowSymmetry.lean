import QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry

/-! Covariance of measurable spatial windows on the original Fock carrier. -/

noncomputable section

open Filter Set MeasureTheory QG.Scalar.Binding
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Recognition
open BindingSourceRotation (spinMix wave_boost_rest)

set_option backward.isDefEq.respectTransparency false

variable {c : Constants} (x : Realized c)

private abbrev spatialWindow (B : Set Space3) : Op x.H :=
  x.F.charge.P (Prod.snd ⁻¹' B)

private theorem spatialWindow_wave (B : Set Space3) (hB : MeasurableSet B) (n : ℕ) (v : x.H.E) :
    x.F.wave n (spatialWindow x B v) =ᵐ[volume] fun k =>
      if (freeTotal c.hbar k).2 ∈ B then x.F.wave n v k else 0 :=
  x.F.particles _ (measurable_snd hB) n v

private theorem spatialWindow_rotation (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (B : Set Space3) (hB : MeasurableSet B) (v : x.H.E) :
    let R := (vacancyLorentzRotation A hA).val
    x.F.boost A (spatialWindow x B v) = spatialWindow x (R.symm ⁻¹' B) (x.F.boost A v) := by
  intro R
  have hRB := R.symm.continuous.measurable hB
  apply wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [wave_boost_rest x.F A hA n (spatialWindow x B v),
    spatialWindow_wave x (R.symm ⁻¹' B) hRB n (x.F.boost A v),
    wave_boost_rest x.F A hA n v, hJ.ae (spatialWindow_wave x B hB n v)]
    with k hL hR hV hW
  change x.F.wave n (spatialWindow x B v) (J k) =
    (if (freeTotal c.hbar (J k)).2 ∈ B then x.F.wave n v (J k) else 0) at hW
  have ht : (freeTotal c.hbar (J k)).2 = R.symm (freeTotal c.hbar k).2 := by
    simp only [Boson.freeTotal_space, J, vacancyShellIsometry_apply, map_sum, map_smul]
  have hl : x.F.wave n (x.F.boost A (spatialWindow x B v)) k =
      spinMix R (x.F.wave n (spatialWindow x B v) (J k)) := funext hL
  have hv : x.F.wave n (x.F.boost A v) k = spinMix R (x.F.wave n v (J k)) := funext hV
  rw [hl, hR, hv, hW, ht]
  change spinMix R (if R.symm (freeTotal c.hbar k).2 ∈ B then x.F.wave n v (J k) else 0) =
    (if R.symm (freeTotal c.hbar k).2 ∈ B then spinMix R (x.F.wave n v (J k)) else 0)
  split
  · rfl
  · funext s
    simp [spinMix]

private theorem spatialWindow_sign (B : Set Space3) (hB : MeasurableSet B) (v : x.H.E) :
    x.θ.boundary.symmetry.sign (spatialWindow x B v) =
      spatialWindow x B (x.θ.boundary.symmetry.sign v) := by
  let U := x.θ.boundary.symmetry.sign
  apply wave_extensionality x.F
  intro n
  filter_upwards [spatialWindow_wave x B hB n (U v), spatialWindow_wave x B hB n v,
    RowSign.wave_sign x.θ.boundary.symmetry n v, RowSign.wave_sign x.θ.boundary.symmetry n (spatialWindow x B v)]
    with k hu hv hU hUv
  funext s
  rw [hUv s, hv, hu]
  split
  · exact (hU s).symm
  · simp

private theorem spatialWindow_mate (B : Set Space3) (hB : MeasurableSet B) (v : x.H.E) :
    x.θ.boundary.symmetry.mate (spatialWindow x B v) =
      spatialWindow x ((Neg.neg : Space3 → Space3) ⁻¹' B) (x.θ.boundary.symmetry.mate v) := by
  let S := x.θ.boundary.symmetry
  apply wave_extensionality x.F
  intro n
  let hN : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [vacancyFock_wave_mate x.F S (spatialWindow x B v) n,
    vacancyFock_wave_mate x.F S v n,
    spatialWindow_wave x _ (measurable_neg hB) n (S.mate v),
    hN.quasiMeasurePreserving.ae (spatialWindow_wave x B hB n v)] with k hL hM hR hV
  have ht : (freeTotal c.hbar (-k)).2 = -(freeTotal c.hbar k).2 := by
    simp only [Boson.freeTotal_space, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  change x.F.wave n (spatialWindow x B v) (-k) =
    (if (freeTotal c.hbar (-k)).2 ∈ B then x.F.wave n v (-k) else 0) at hV
  rw [hL, hR, hM]
  funext s
  change conj (x.F.wave n (spatialWindow x B v) (-k) s) =
    (if -(freeTotal c.hbar k).2 ∈ B then Boson.mateSector (x.F.wave n v) k else 0) s
  rw [hV, ht]
  split
  · rfl
  · simp

end QG.Scalar.Scattering.AnnularFrame
