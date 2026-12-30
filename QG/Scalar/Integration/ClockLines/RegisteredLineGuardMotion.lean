import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! Radial motion of the canonical rounded-energy events. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical Fields Scattering
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def lineGuardSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem lineGuard_frequency_isometry (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (k : Space3) : frequency c (R k) = frequency c k :=
  congrArg (fun t : ℝ => c.length * t) (R.norm_map k)

private theorem lineGuard_rounded_isometry (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℕ} (k : Shell n) : Guard.A c (R ∘ k) = Guard.A c k := by
  simp only [Guard.A, sumEnergy, Function.comp_apply, lineGuard_frequency_isometry]

private theorem lineShellEvent_motion (M : RadialMotion) (E : ∀ n, Set (Shell n))
    (hmeas : ∀ n, MeasurableSet (E n))
    (hperm : ∀ n (π : Equiv.Perm (Fin n)) (k : Shell n), k ∘ π ∈ E n ↔ k ∈ E n)
    (hisom : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n), R ∘ k ∈ E n ↔ k ∈ E n)
    (P : Op x.H) (hwave : ∀ v n, ∀ᵐ k ∂volume,
      x.F.wave n (P v) k = if k ∈ E n then x.F.wave n v k else 0) :
    Function.Commute P (M.act x) := by
  have hP : P = CellRegion.shellSetProjection x E hmeas hperm := by
    apply ContinuousLinearMap.ext
    intro v
    apply wave_extensionality x.F
    intro n
    filter_upwards [hwave v n, CellRegion.shellSetProjection_wave x E hmeas hperm n v]
      with k hk hProjection
    exact hk.trans hProjection.symm
  rw [hP]
  exact M.op_commute (shellMask_spatiallyEquivariant x E hmeas hperm hisom)

/-- The rounded-energy resolution of any canonical guard commutes with
each radial motion. -/
theorem lineGuard_rounded_motion {s : Schedule} {J : ℝ} (g : Guard.Cut x s J)
    (M : RadialMotion) {E : Set ℝ} (hE : MeasurableSet E) :
    Function.Commute (g.a.P E) (M.act x) := by
  let A := roundedObservable c
  apply lineShellEvent_motion M (fun n => A.value n ⁻¹' E)
    (fun n => A.measurable n hE) (fun n π k => by rw [mem_preimage, mem_preimage, A.perm])
  · intro R n k
    change Guard.A c (R ∘ k) ∈ E ↔ Guard.A c k ∈ E
    rw [lineGuard_rounded_isometry]
  · intro v n
    filter_upwards [g.roundedSum E hE n v] with k hk
    change x.F.wave n (g.a.P E v) k = if Guard.A c k ∈ E then x.F.wave n v k else 0
    funext l
    by_cases h : Guard.A c k ∈ E <;> simpa [h] using hk l

end QG.Scalar.Integration.RegisteredClockBlocks
