import QG.Canonical.EnergyDecay
import QG.Canonical.EnergyFlux
import QG.Canonical.EnergyLabels

/-! On weighted labels the two multiplier terms are genuine integrals
of divergences with zero boundary values. The radius below is common
to the labels and to all weighted lapse and shift corrections. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry QG.Geometry.SpatialSimilarity

set_option synthInstance.maxSize 1024

variable {c : Constants} {z : Label} {p m : Potentials}

private theorem weighted_test {V : Vector3} {u f : Function3} {d : ℝ}
    (hd : d ≠ 0) (hu : EndField u) (hV : Current V) (hv : ∀ k, Falls 7 (V k))
    (hf : Integrable f) (h : ∀ x, divergence (fun k y => u y * V k y) x = d * f x) :
    (∫ x, f x) = 0 := by
  have he : divergence (fun k y => u y * V k y) = fun x => d * f x := funext h
  have hu₁ : ContDiff ℝ 1 u := hu.smooth.of_le (by decide)
  have hw : Current (fun k y => u y * V k y) := fun k => hu₁.mul (hV k)
  have hi : Integrable (divergence (fun k y => u y * V k y)) := by
    rw [he]
    exact hf.const_mul d
  have hfall (k) : Falls 10 (fun y => u y * V k y) := by
    simpa only [Nat.reduceAdd] using hu.field.mul (hv k)
  have hz := divergence_zero (v := fun k y => u y * V k y) hw hfall hi
  rw [he, integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd

private theorem smooth_momentum (c : Constants) (z : Label) (hp : PotentialEnd p) :
    MatSmooth 1 (piTensor c z p) := by
  intro i j
  simp only [piTensor, Matrix.of_apply, div_eq_mul_inv]
  exact (((((z.2.1.val i j).smooth 1).mul contDiff_const).add ((hp.vector j).deriv i)).add
    ((hp.vector i).deriv j)).sub (contDiff_const.mul (ContDiff.sum fun k _ => (hp.vector k).deriv k))

theorem weighted (hc : Constraints c z p) (hp : PotentialEnd p)
    (hh : MetricEnd (metric c z p)) (hi : MetricEnd (fun x => (metric c z p x)⁻¹))
    (hv : EndApprox 0 (fun x => Real.sqrt (metric c z p x).det) (fun _ => 1))
    (hL : Integrable (grad2 p.u)) (hb : Integrable (bulkEnergy c z p))
    (hm : PotentialEnd m) :
    finite c (energyData c z) 0 (aux p m) ∧
      action c (energyData c z) 0 (aux p m) = adm c p := by
  have eq : (fields z).AdmEquations c p := fun x => (hc x).2
  have hh₂ : MatSmooth 2 (metric c z p) := metric_smooth₂ c z hp.scalar.smooth
  have hs (x) : (metric c z p x).IsSymm :=
    Matrix.IsSymm.ext fun i j => metric_symmetric c z p x j i
  have hP := smooth_momentum c z hp
  have hS (x) : (piTensor c z p x).IsSymm :=
    Matrix.IsSymm.ext fun i j => piTensor_symmetric c z p x j i
  have hn := lapse_integrable hh hi hv hb hm.scalar
  have hw (i) := shift_integrable hp hh (hm.vector i) i
  have hlapse : (∫ x, lapse c (fields z) p m.u x) = 0 := by
    apply weighted_test (gamma_pos c).ne' hm.scalar (flux_current hh₂ (metric_det_pos hc))
      (flux_falls hh hi hv) hn
    intro x
    rw [lapse_eq c (fields z) p m.u hh₂ hs (metric_det_pos hc)
        (hm.scalar.smooth.of_le (by norm_num)) x, (eq x).1, mul_zero, zero_add]
    exact (mul_div_cancel₀ _ (gamma_pos c).ne').symm
  have hshift (i) : (∫ x, shift c (fields z) p i (m.Y i) x) = 0 := by
    apply weighted_test (by norm_num : (1/2 : ℝ) ≠ 0) (hm.vector i)
      (momentumVector_current (hh₂.of_le (by decide)) hP i) (momentumVector_falls hp hh i) (hw i)
    intro x
    rw [shift_eq c (fields z) p i (m.Y i) hh₂ (metric_det_pos hc) hP hS
      ((hm.vector i).smooth.of_le (by norm_num)) x, (eq x).2 i]
    rw [mul_zero, zero_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
    rfl
  have hz : source c (energyData c z) 0 (aux p m) = 0 :=
    funext fun x => source_off _ _ _ _ _ rfl
  simp only [finite, action, data_energyData, show potentials (aux p m) = p from rfl,
    show multipliers (aux p m) = m from rfl, hz]
  refine ⟨⟨hb, hn, hw, integrable_zero _ _ _⟩, ?_⟩
  rw [functional, hlapse, adm_eq_integral_bulkEnergy hc hp hh hi hv hL hb]
  simp only [hshift, Finset.sum_const_zero, Pi.zero_apply, integral_zero, add_zero]
  rfl

theorem agreement_near (c : Constants) :
    ∃ r > (0 : ℝ), ∀ z, smallData r z → ∀ m, PotentialEnd m →
      let a := aux ((einsteinChart c).solve z) m
      finite c (energyData c z) 0 a ∧
        action c (energyData c z) 0 a = (einsteinChart c).energy z := by
  obtain ⟨_, _, hm⟩ := (Weak.bulk c).integral
  let S := einsteinGerm c 5
  have H := metric_family c
  have h : ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z → ∀ m, PotentialEnd m →
      let a := aux (einsteinSolve c z) m
      finite c (energyData c z) 0 a ∧ action c (energyData c z) 0 a = adm c (einsteinSolve c z) := by
    filter_upwards [hm, S.regular, S.constraints, H.end_estimates,
      H.inverse_germ.end_estimates, H.volume_end] with Z hm' hreg he hh hi hv z hz m hmp
    subst Z
    rw [metric_at_label] at hh hi hv
    have hr : RegularPotential (einsteinSolve c z) := hreg z rfl
    have hc : Constraints c z (einsteinSolve c z) := he z rfl
    have hp := potential_end c z
    have hb := (hm' z rfl (bulkEnergy_continuous hc hr) (quadraticBulk_integral c z _ hp).1).1
    exact weighted hc hp hh hi hv hr.2.2.2.2 hb hmp
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, fun z hz m hm => ?_⟩
  simp only [Chart.energy, (einstein_bounds c).solution]
  exact h (y := includeLabel 5 z) (by rw [dist_zero_right]; exact smallData_include hz) z rfl m hm

end QG.Canonical.Energy
