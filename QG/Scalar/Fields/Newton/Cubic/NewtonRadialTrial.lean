import QG.Scalar.Fields.Newton.Cubic.NewtonClippedEntry
import QG.Scalar.Fields.Newton.Cubic.NewtonClippedWait
import QG.Scalar.Fields.Newton.Cubic.NewtonRadialEnergy

/-! Opening and propagation costs on the rounded trial before the maximum. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical QG.Spectral

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

/-- A common error bound suffices even on rays close to the light cone.
Use the maximum also at the finite-scale scalar. -/
theorem newton_radial_entry (R : RadialProduct.Data pack collision F) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) (P : Space3) (u y b : x.H.E),
      let v := R.pulse.apply u
      Graph (R.upper.fit.flat.mult fun p => ((p.1 - a : ℝ) : ℂ)) v y →
      Graph (x.F.charge.mult fun p => ((‖p.2 - P‖ : ℝ) : ℂ)) v b →
      ∃ z, Graph x.F.energy.operator (F.radial u) z ∧
        ‖z - max a ‖P‖ • F.radial u‖ ≤ C * ‖u‖ + (‖y‖ + ‖b‖) := by
  obtain ⟨C,hC,hRadial⟩ := newton_radial_energy R 0
  refine ⟨C,hC,?_⟩
  intro a P u y b v hy hb
  let A := R.upper.fit.flat
  let U := R.pulse.apply.symm.trans F.radial
  let d := max a ‖P‖
  obtain ⟨k,hk,hkN⟩ := newton_clipped_entry R.upper.fit a P v y b hy hb
  let g (p : Four) := ((newtonTrialEnergy p - d : ℝ) : ℂ)
  have hg : Measurable g := (measurable_newtonTrialEnergy.sub_const _).complex_ofReal
  have hGraph := graphAdd hg measurable_const hk (graphConst A v (d : ℂ))
  have hsum : g + (fun _ => (d : ℂ)) = fun p => (newtonTrialEnergy p : ℂ) := by
    funext p
    simp only [Pi.add_apply, g, Complex.ofReal_sub, sub_add_cancel]
  rw [hsum] at hGraph
  have hw : Graph (A.mult fun p => ((((1 + newtonTrialEnergy p)^0)⁻¹ : ℝ) : ℂ)) v v := by
    simpa only [pow_zero, inv_one, Complex.ofReal_one, one_smul] using graphConst A v 1
  obtain ⟨z,hz,hzN⟩ := hRadial v _ v hGraph hw
  have hU : U v = F.radial u := by
    simp only [U, v, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  change Graph x.F.energy.operator (U v) z at hz
  change ‖z - U (k + (d : ℂ) • v)‖ ≤ C * ‖v‖ at hzN
  rw [hU] at hz
  rw [map_add, map_smul, hU, Complex.coe_smul, show ‖v‖ = ‖u‖ from R.pulse.apply.norm_map u] at hzN
  refine ⟨z,hz,?_⟩
  calc
    ‖z - d • F.radial u‖ = ‖z - (U k + d • F.radial u) + U k‖ := by congr 1; abel
    _ ≤ ‖z - (U k + d • F.radial u)‖ + ‖U k‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hzN ((U.norm_map _).trans_le hkN)

/-- At positive scalar energy and zero spatial momentum the fourth
moments pay both clipping and all subsequent cell operations. The
comparison column retains its exact pulse and the same radial map. -/
theorem newton_radial_trial (R : RadialProduct.Data pack collision F) :
    ∃ C ≥ (0 : ℝ), ∀ a > (0 : ℝ), ∀ u y b k : x.H.E,
      let v := R.pulse.apply u
      let A := R.upper.fit.flat
      Graph (A.mult fun p => (p.1 : ℂ)) v (R.pulse.apply y) →
      Graph (A.mult fun p => ((p.1 - a : ℝ) : ℂ)^4) v b →
      Graph (x.F.charge.mult fun p => (‖p.2‖ : ℂ)^4) v k →
      ∃ z, Graph x.F.energy.operator (F.radial u) (F.radial z) ∧
        ‖z - y‖ ≤ C * (a^3)⁻¹ * (‖u‖ + ‖b‖ + ‖k‖) := by
  obtain ⟨C,hC,hRadial⟩ := newton_radial_energy R 3
  refine ⟨(C+1)*16,by positivity,?_⟩
  intro a ha u y b k v A hy hb hk
  let U := R.pulse.apply.symm.trans F.radial
  have hk' := (newton_fitted_spatial_graph R.upper.fit
    (f := fun r => (‖r‖ : ℂ)^4) (by fun_prop) v k).mpr hk
  obtain ⟨g,w,hg,hw,hgN,hwN⟩ := newton_clipped_wait A ha v _ b k hy hb hk'
  have hw' : Graph (A.mult fun p => ((((1 + newtonTrialEnergy p)^3)⁻¹ : ℝ) : ℂ)) v w := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow, newtonTrialEnergy] using hw
  obtain ⟨z,hz,hzN⟩ := hRadial v g w hg hw'
  have hU (r : x.H.E) : U (R.pulse.apply r) = F.radial r := by
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  change Graph x.F.energy.operator (U (R.pulse.apply u)) z at hz
  rw [hU] at hz
  refine ⟨F.radial.symm z, by rwa [F.radial.apply_symm_apply], ?_⟩
  rw [← F.radial.norm_map (F.radial.symm z - y), map_sub, F.radial.apply_symm_apply, ← hU y]
  let M := 16 * (a^3)⁻¹ * (‖v‖ + ‖b‖ + ‖k‖)
  calc
    _ ≤ ‖z - U g‖ + ‖U g - U (R.pulse.apply y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * M + M := add_le_add (hzN.trans (mul_le_mul_of_nonneg_left hwN hC)) (by
        rw [← map_sub, U.norm_map]
        exact hgN)
    _ = _ := by
      dsimp only [M, v]
      rw [R.pulse.apply.norm_map]
      ring

end QG.Scalar.Fields
