import QG.Scalar.Fields.Flight.Optics.FlightModalDecay
import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularOdd

/-! Uniform angular decay through six radial derivatives of the original odd read. -/

noncomputable section

open Set
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Measurements.Stations QG.Scalar.Laboratory

open private oddMultiplier_bound from QG.Scalar.Measurements.NullFaces.Flux.FaceAngularOdd
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false

theorem flight_odd_modes {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (H : Harmonics) (v : Source) (Y : ModeIndex → ℝ → Duo),
      ∃ M ≥ (0:ℝ), ∀ j, j.type = .odd → ∃ f : ℝ → ℝ,
        EqOn f (fun r => seedPhysicalAffineRead D H (A-R) v Y j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 f r ∧
          ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ M / ((j.degree:ℝ)+1)^9 := by
  intro D J R A hR hA H v Y
  obtain ⟨Z,hZ,_,hRead⟩ := P.signedGreen_oddEnergy_projection hχ hz hR hA
  obtain ⟨g,hg,hCurl⟩ := faceAngular_curl hZ
  obtain ⟨K,hK,hBound⟩ := flight_modal_decay P.rim_pos H hg
  refine ⟨2 / Real.sqrt (c.gamma*c.hbar) * K, by positivity, ?_⟩
  intro j hj
  let C := Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) / angular j
  refine ⟨fun r => C * faceAngularCoefficient H g j r, ?_, ?_⟩
  · intro r hr
    change C * faceAngularCoefficient H g j r = seedPhysicalAffineRead D H (A-R) v Y j (D.affine r)
    rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr, ite_eq_left hj,
      hRead H j hj r hr, hCurl H j r (Ioc_subset_Icc_self hr)]
  · intro r hr
    obtain ⟨hSmooth,hJets⟩ := hBound j r hr
    refine ⟨contDiffAt_const.mul (hSmooth.of_le (by norm_num)), ?_⟩
    intro m hm
    have hm' : m ≤ 7 := hm.trans (by decide)
    have hC : |C| ≤ 2 / Real.sqrt (c.gamma*c.hbar) := by
      simpa only [C, Real.norm_eq_abs] using oddMultiplier_bound c j hj
    rw [iteratedDeriv_const_mul C (hSmooth.of_le (by exact_mod_cast hm')), abs_mul, mul_div_assoc]
    exact mul_le_mul hC (hJets m hm') (abs_nonneg _) (by positivity)

end QG.Scalar.Fields
