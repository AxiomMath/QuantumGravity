import QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEntries

/-! Physical wave representatives of the mass-cut sections. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private ae_velocityMassBase_of_occupation
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private fockVelocityLabAmbient_valid
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private velocityFour_future from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private occupationTransport_smul from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

/-- On almost every mass-velocity fibre, the physical representative of the mass-cut
section is the invariant Fock wave with the same normalization in every occupation. -/
theorem ae_massCutRestSections_invariant {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (v : massCutFock x massFloor) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let P := massAt ϑ t.1 • velocityFour t.2
      ∃ hP : P ∈ futureCone,
        let f := fixedTotalOccupationSumUnitary P hP (massCutRestSections x ϑ hFloor v t)
        ∀ n, ∀ᵐ p ∂occupationFibreMeasure n P, ∀ i,
          fixedTotalOccupationSumWave f n p i =
            (velocityMassScale ϑ 0 t.1 : ℂ) * invariant c (x.F.wave (2+n) v.val) p i := by
  have hRest (n : ℕ) := ae_velocityMassBase_of_occupation ϑ (ae_fockVelocityRest x ϑ n v.val)
  have hScreen (n : ℕ) := ae_velocityMassBase_of_occupation ϑ (by
    filter_upwards [(fockVelocityLabAmbient_valid x ϑ n v.val).1,
      ae_fockVelocityLabAmbient x ϑ n v.val] with z hvalid hlab
    rw [hlab] at hvalid
    exact hvalid : ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      SpinScreened (occupationVelocityShell ϑ z)
        (invariant c (x.F.wave (2+n) v.val) (occupationVelocityShell ϑ z)))
  filter_upwards [ae_all_iff.mpr (ae_massCutRestSections x ϑ hFloor v),
    ae_all_iff.mpr hRest, ae_all_iff.mpr hScreen] with t hSection htRest htScreen
  let P := massAt ϑ t.1 • velocityFour t.2
  have hm := massAt_pos ϑ t.1
  have hP : P ∈ futureCone := by
    change ‖massAt ϑ t.1 • (velocityFour t.2).2‖ < massAt ϑ t.1 * (velocityFour t.2).1
    rw [norm_smul, Real.norm_of_nonneg hm.le]
    exact mul_lt_mul_of_pos_left (velocityFour_future t.2) hm
  have hMass : invariantMass P = massAt ϑ t.1 := invariantMass_mass_velocity ϑ t.1 t.2
  have hBoost : (pairBoost P hP).L = (rotationlessBoost t.2).L := by
    apply LinearEquiv.ext
    intro q
    exact boostTo_scale_total hm (velocityFour t.2) (velocityFour_future t.2) q
  refine ⟨hP, ?_⟩
  intro f n
  let u := massCutRestSections x ϑ hFloor v t
  let e := fixedTotalShellEquiv n P hP
  have hPull := quasiMeasurePreserving_fixedTotalShellEquiv_symm n P hP
  have hScale : ((invariantMass P ^ n)⁻¹ : ℝ) * velocityMassScale ϑ n t.1 =
      velocityMassScale ϑ 0 t.1 := by
    rw [hMass, velocityMassScale, velocityMassScale, pow_add, mul_div_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero _ hm.ne')]
  filter_upwards [hPull.ae (hSection n), hPull.ae (htRest n), hPull.ae (htScreen n),
    hPull.ae (ae_fixedTotalOccupationWave_shellEquiv n P hP (u n)),
    hPull.ae (fixedTotalOccupationWave_ae (u n)), ae_occupationFibreMeasure_legs_ne_zero n P]
    with p hsection hrest hscreen htransport hwave hlegs i
  let z : OccupationVelocitySpace n := (t.1, t.2, e.symm p)
  have hShell : occupationVelocityShell ϑ z = p := by
    have he := e.apply_symm_apply p
    change fixedTotalShellEquiv n P hP (e.symm p) = p at he
    rw [fixedTotalShellEquiv_apply, hMass] at he
    simpa only [occupationVelocityShell_formula, z] using he
  have hSpin := congrArg (WithLp.ofLp) <|
    velocitySpinToLab_toRest ϑ z (f := WithLp.toLp 2
      (invariant c (x.F.wave (2+n) v.val) (occupationVelocityShell ϑ z))) (by rwa [hShell]) hscreen
  change transport (rotationlessBoost t.2).L (e.symm p)
    (velocitySpinToRest ϑ z (WithLp.toLp 2
      (invariant c (x.F.wave (2+n) v.val) (occupationVelocityShell ϑ z)))).ofLp =
      invariant c (x.F.wave (2+n) v.val) (occupationVelocityShell ϑ z) at hSpin
  change fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P hP u) n p i = _
  rw [fixedTotalOccupationSumWave, fixedTotalOccupationSumUnitary_apply]
  change fixedTotalOccupationWave (fixedTotalOccupationUnitary n P hP (u n)) (e (e.symm p)) =
    _ at htransport
  rw [MeasurableEquiv.apply_symm_apply, hBoost, hwave, hsection, hrest,
    WithLp.ofLp_smul, occupationTransport_smul (rotationlessBoost t.2), hSpin, hShell,
    smul_smul, ← Complex.ofReal_mul, hScale] at htransport
  exact congrFun htransport i

end QG.Scalar.Scattering.AnnularFrame
