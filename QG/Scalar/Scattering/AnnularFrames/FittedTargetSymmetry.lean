import QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

/-! Rotation, scalar sign and returning conjugation of the installed fitted
target. The actions are checked on the actual Cartesian shell indicators. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Canonical.UpperClock

open ScalarModel RadialDelay CellFrame CellRegion
open QG.Scalar.Scattering
open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open QG.Scalar.Binding
open BindingSourceRotation (spinMix wave_boost_rest)

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}

private theorem fittedEnergy_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    energy c (R ∘ k) = energy c k := by
  simp [energy, freeTotal, Prod.fst_sum]

private theorem fittedLegEnergy_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    legEnergy c (R k) = legEnergy c k := by simp [legEnergy]

private theorem fittedWeightedEnergy_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (r : ℝ) (f : ℝ → ℝ) {n : ℕ} (k : Shell n) :
    weightedEnergy c r f (R ∘ k) = weightedEnergy c r f k := by
  simp [weightedEnergy, omega, fittedLegEnergy_rotate]

private theorem fittedVectorV_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (F : Profiles) (j : ℕ) (r : ℝ) {n : ℕ} (k : Shell n) :
    vectorV c F j r (R ∘ k) = R (vectorV c F j r k) := by
  simp [vectorV, omega, unitDirection, fittedLegEnergy_rotate, map_sum, map_smul]

theorem fittedRegion_rotate (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    R ∘ k ∈ fittedRegion d V A n ↔ k ∈ fittedRegion d V A n := by
  simp only [fittedRegion, mem_union, mem_ofPred_eq, freeReserve, reserve, activeSet, dyadRegion,
    windowSet, carrier, fastLegs, CellRegion.U, CellRegion.D, CellRegion.V, Function.comp_apply,
    fittedEnergy_rotate, fittedLegEnergy_rotate, fittedWeightedEnergy_rotate, fittedVectorV_rotate, R.norm_map]

private theorem shellSetProjection_rotations (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (hR : ∀ n (k : Shell n), (vacancyLorentzRotation A hA).val.symm ∘ k ∈ S n ↔ k ∈ S n) :
    Commute (shellSetProjection x S hS hσ) (unitaryOp (x.F.boost A)) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := shellSetProjection x S hS hσ
  let R := (vacancyLorentzRotation A hA).val
  change P (x.F.boost A v) = x.F.boost A (P v)
  apply wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [shellSetProjection_wave x S hS hσ n (x.F.boost A v), wave_boost_rest x.F A hA n v,
    wave_boost_rest x.F A hA n (P v), hJ.ae (shellSetProjection_wave x S hS hσ n v)]
    with k hp hv hpv hpre
  have hv' : x.F.wave n (x.F.boost A v) k = spinMix R (x.F.wave n v (J k)) := funext hv
  have hpv' : x.F.wave n (x.F.boost A (P v)) k = spinMix R (x.F.wave n (P v) (J k)) := funext hpv
  change x.F.wave n (P v) (J k) = _ at hpre
  change x.F.wave n (P (x.F.boost A v)) k = _ at hp
  rw [hp, hpv', hv', hpre]
  change (if k ∈ S n then _ else _) = spinMix R (if R.symm ∘ k ∈ S n then _ else _)
  rw [if_congr (hR n k) rfl rfl]
  split
  · rfl
  · funext i
    simp [spinMix]

private theorem shellSetProjection_sign (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n) :
    Commute (shellSetProjection x S hS hσ) (unitaryOp x.θ.boundary.symmetry.sign) := by
  apply ContinuousLinearMap.ext
  intro v
  let P := shellSetProjection x S hS hσ
  let U := x.θ.boundary.symmetry.sign
  change P (U v) = U (P v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [shellSetProjection_wave x S hS hσ n (U v), shellSetProjection_wave x S hS hσ n v,
    RowSign.wave_sign x.θ.boundary.symmetry n v, RowSign.wave_sign x.θ.boundary.symmetry n (P v)]
    with k h₁ h₂ h₃ h₄
  change x.F.wave n (P (U v)) k = _ at h₁
  change x.F.wave n (P v) k = _ at h₂
  funext i
  rw [h₁, h₄ i, h₂]
  split
  · exact h₃ i
  · simp

private theorem shellSetProjection_mate (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, k ∘ σ ∈ S n ↔ k ∈ S n)
    (hneg : ∀ n (k : Shell n), -k ∈ S n ↔ k ∈ S n) (v : x.H.E) :
    shellSetProjection x S hS hσ (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (shellSetProjection x S hS hσ v) := by
  let P := shellSetProjection x S hS hσ
  let J := x.θ.boundary.symmetry
  apply wave_extensionality x.F
  intro n
  let hN : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [shellSetProjection_wave x S hS hσ n (J.mate v),
    hN.quasiMeasurePreserving.ae (shellSetProjection_wave x S hS hσ n v),
    vacancyFock_wave_mate x.F J v n, vacancyFock_wave_mate x.F J (P v) n]
    with k h₁ h₂ h₃ h₄
  change x.F.wave n (P (J.mate v)) k = _ at h₁
  change x.F.wave n (P v) (-k) = _ at h₂
  rw [h₁, h₃, h₄]
  funext i
  change (if k ∈ S n then (Boson.mateSector (x.F.wave n v)) k else 0) i =
    conj (x.F.wave n (P v) (-k) i)
  rw [h₂, if_congr (hneg n k) rfl rfl]
  split
  · rfl
  · simp

/-- The installed target projection intertwines spatial translations,
physical proper rotations, scalar parity, and returning conjugation. -/
theorem fittedProjection_equivariant (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) :
    spatiallyEquivariant x (fittedProjection d V A) := by
  let S := fittedRegion d V A
  have hS := fittedRegion_measurable d V A
  have hσ := fittedRegion_perm d V A
  refine ⟨fun _ h => shellSetProjection_charge x S hS hσ (h.preimage measurable_snd), ?_, ?_, ?_⟩
  · intro L hL
    exact shellSetProjection_rotations S hS hσ L hL (fun _ k =>
      fittedRegion_rotate d V A (vacancyLorentzRotation L hL).val.symm k)
  · exact shellSetProjection_sign S hS hσ
  · exact shellSetProjection_mate S hS hσ
      (fun _ k => fittedRegion_rotate d V A (LinearIsometryEquiv.neg ℝ) k)

end QG.Canonical.UpperClock
