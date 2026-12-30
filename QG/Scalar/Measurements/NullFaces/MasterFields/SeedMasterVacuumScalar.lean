import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
import QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim

/-! The free signed scalar master equation and its original low-mode affine read. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_radial_congr seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private vacuumEnergy_low_read from QG.Scalar.Measurements.NullFaces.Flux.SeedVacuumEnergyRim

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- On one incoming vacuum neighborhood, the scalar harmonics of the chosen
signed move satisfy the free radial wave, with the literal affine read in
both low degrees. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterVacuumScalar
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∃ δ > 0, Ioo (-δ) δ ⊆ P.U ∧
      ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
        Green c D.g D.field D.slab J A false →
        ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
          let v := movePoints D.g D.field (A-R) V.ξ
          let ψ := seedMasterReadScalar D H j v.2
          let Z (q : QuotientPoint) := q.2 * ψ q
          (∀ p ∈ Ioo (-δ) δ ×ˢ (P.S ∩ Ioi 0), ContDiffAt ℝ 2 Z p ∧
            2 * radialSliceDeriv (angularSliceDeriv Z) p =
              radialSliceDeriv (radialSliceDeriv Z) p - angular j * Z p / p.2^2) ∧
          (j.degree < 2 → ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Z (0,r) / Real.sqrt c.hbar) := by
  intro D
  obtain ⟨δ,hδ,hU,hVac,_⟩ := P.vacuum_incoming
  let Ω := Ioo (-δ) δ ×ˢ (P.S ∩ Ioi (0 : ℝ))
  have hOpen : IsOpen Ω := isOpen_Ioo.prod (P.open_s.inter isOpen_Ioi)
  have hBackground (q : QuotientPoint) (hq : q ∈ Ω) :
      D.k q = 1 ∧ D.V q = q.2 ∧ D.φ q = 0 :=
    (hVac q.1 hq.1 q.2 hq.2.1 hq.2.2.le).2
  have hφr (q : QuotientPoint) (hq : q ∈ Ω) : radialSliceDeriv D.φ q = 0 := by
    have hGerm : D.φ =ᶠ[𝓝 q] fun _ => 0 :=
      (hOpen.eventually_mem hq).mono fun q' hq' => (hBackground q' hq').2.2
    exact (seedMasterReduced_radial_congr hGerm).trans (deriv_const _ _)
  refine ⟨δ,hδ,hU,?_⟩
  intro J R A hR hA V H j v ψ Z
  constructor
  · intro p hp
    have hPatch : p ∈ D.patch := ⟨hU hp.1,hp.2.1,hp.2.2⟩
    have hr : p.2 ≠ 0 := hp.2.2.ne'
    have hψ : ContDiffAt ℝ 2 ψ p :=
      (P.signedGreen_seedMasterRegular hχ hz hR hA V.gauge hPatch H j).2.1.of_le (by decide)
    refine ⟨contDiffAt_snd.mul hψ,?_⟩
    let w := seedMasterReadClock D H j v.1
    let U := seedMasterReadShift D H j v.1
    have hWave := (P.signedGreen_seedMasterShape hχ hz hR hA V.gauge V.bondi hPatch H j).1
    change 2 * p.2 * radialSliceDeriv (angularSliceDeriv Z) p =
      radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv ψ q) p -
        angular j * D.k p * ψ p +
        radialSliceDeriv (fun q => q.2 * w q * radialSliceDeriv D.φ q) p +
        angular j * p.2^2 * U p * radialSliceDeriv D.φ p at hWave
    have hVgerm : (fun q => q.2 * D.V q * radialSliceDeriv ψ q) =ᶠ[𝓝 p]
        (fun q => q.2^2 * radialSliceDeriv ψ q) :=
      (hOpen.eventually_mem hp).mono fun q hq => by
        dsimp only
        rw [(hBackground q hq).2.1,pow_two]
    have hφgerm : (fun q => q.2 * w q * radialSliceDeriv D.φ q) =ᶠ[𝓝 p] (fun _ => 0) :=
      (hOpen.eventually_mem hp).mono fun q hq => by
        dsimp only
        rw [hφr q hq,mul_zero]
    have hRadZero : radialSliceDeriv (fun _ => 0 : QuotientPoint → ℝ) p = 0 := deriv_const _ _
    rw [seedMasterReduced_radial_congr hVgerm,(hBackground p hp).1,
      seedMasterReduced_radial_congr hφgerm,hRadZero,hφr p hp,mul_one,add_zero,mul_zero,add_zero] at hWave
    have hRadOne : radialSliceDeriv (fun _ => 1 : QuotientPoint → ℝ) p = 0 := deriv_const _ _
    have hFree : radialSliceDeriv (fun q => q.2^2 * radialSliceDeriv ψ q) p / p.2 =
        radialSliceDeriv (radialSliceDeriv Z) p := by
      simpa only [mul_one,one_mul,hRadOne,zero_mul,sub_zero,Z] using
        seedMasterReduced_radius_wave (D := fun _ => 1) (differentiableAt_const 1) hψ hr
    calc
      _ = (radialSliceDeriv (fun q => q.2^2 * radialSliceDeriv ψ q) p - angular j * ψ p) / p.2 :=
        (eq_div_iff hr).2 (by nlinarith only [hWave])
      _ = _ := by
        rw [sub_div,hFree]
        congr 1
        dsimp only [Z]
        field_simp [hr]
  · intro hj r hr
    have ho : j.type ≠ .odd := fun h => (Nat.not_le_of_lt hj) (j.high (by rw [h]; decide))
    change seedPhysicalAffineRead D H (A-R) v (seedTraceRawEven P V.K V.E H) j (D.affine r) = _
    rw [vacuumEnergy_low_read P hχ hz H (A-R) v (seedTraceRawEven P V.K V.E H) j ho hj r hr]
    rfl

end QG.Scalar.Laboratory
