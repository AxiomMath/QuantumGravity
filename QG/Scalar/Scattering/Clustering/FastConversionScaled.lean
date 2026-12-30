import QG.Scalar.Scattering.Clustering.FastConversionCut
import QG.Scalar.Scattering.Clustering.FastConversionTimed
import QG.Scalar.Scattering.Clustering.FastConversionSpecies
import QG.Scalar.Scattering.Clustering.FastConversionKernel

/-! The physical odd conversion block in dilated momenta and rescaled free time. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical LogMass

variable {c : Constants} {x : Realized c}

private theorem conversion_entry_kernel_mul (p : Packets x) {r s : ℕ} (K : KernelRS r s)
    (b : ℂ) (u : Sector r) (v : Sector s) :
    RadialForms.entry p (fun q l i j => b * K q l i j) u v = b * RadialForms.entry p K u v := by
  unfold RadialForms.entry
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [contraction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem conversion_lift_kernel_mul (p : Packets x) (ϑ : Cutoff) (w : Option ℝ)
    {r s : ℕ} (K : KernelRS r s) (n : ℕ) (b : ℂ) (u v : x.H.E) :
    RadialForms.lifted x (RadialForms.active p ϑ w (fun q l i j => b * K q l i j)) n u v =
      b * RadialForms.lifted x (RadialForms.active p ϑ w K) n u v := by
  have hactive (U : Sector r) (V : Sector s) :
      RadialForms.active p ϑ w (fun q l i j => b * K q l i j) U V =
        b * RadialForms.active p ϑ w K U V := by
    unfold RadialForms.active
    rw [conversion_entry_kernel_mul p K b U (LogMass.transform ϑ w V),
      conversion_entry_kernel_mul p K b (LogMass.transform ϑ w U) V, ← mul_sub, mul_div_assoc]
  simp only [RadialForms.lifted, hactive, integral_const_mul, ← Finset.mul_sum]
  rw [mul_left_comm]

private theorem conversion_scaled_kernel (d : ActiveBands.Data) (A : CollisionData)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (D : ℝ) :
    (fun (p q : Shell 2) (i j : Spins 2) =>
      if allScalar i ∧ (∀ l, j l ≠ sc) then
        if massShell (a • p) ∧ massShell (a • q) ∧ invariantMass (total (a • p)) ≤ a * D then
          ActiveBands.block d A c (2*k+1) 2 2 (a • p) (a • q) i j
        else 0
      else 0) =
      fun p q i j => (a : ℂ)^2 * fastConversionKernel d A c D k a p q i j := by
  funext p q i j
  have hmass : invariantMass (total (a • p)) ≤ a * D ↔ invariantMass (total p) ≤ D := by
    rw [total_smul a ha.le, invariantMass_smul a ha.le, mul_le_mul_iff_right₀ ha]
  have hscale :
      (massShell (a • p) ∧ massShell (a • q) ∧ invariantMass (total (a • p)) ≤ a * D) ↔
        (massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D) := by
    simp only [massShell_dilate a ha, hmass]
  let good := massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D ∧
    allScalar i ∧ (∀ l, j l ≠ sc)
  have hgood : good ↔ (massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D) ∧
      (allScalar i ∧ (∀ l, j l ≠ sc)) := by simp only [good, and_assoc]
  rw [fastConversionKernel]
  by_cases hs : allScalar i ∧ (∀ l, j l ≠ sc)
  · by_cases hm : massShell p ∧ massShell q ∧ invariantMass (total p) ≤ D
    · rw [ite_eq_left hs, ite_eq_left (hscale.mpr hm), ite_eq_left (hgood.mpr ⟨hm, hs⟩),
        ite_eq_left ha, mul_comm ((a : ℂ)^2)]
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha.ne'))).symm
    · rw [ite_eq_left hs, ite_eq_right (hm ∘ hscale.mp),
        ite_eq_right (fun h : good => hm (hgood.mp h).1), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right (fun h : good => hs (hgood.mp h).2), mul_zero]

/-- A physical odd conversion band is the divided kernel at the scaled free
time, with the square of the momentum scale restored. -/
theorem fastConversion_scaled (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (ϑ : Cutoff) (d : ActiveBands.Data) (A : CollisionData)
    (n k : ℕ) {a D : ℝ} (ha : 0 < a) (u v : x.H.E) (t : ℝ) :
    let U := x.F.free t (x.F.scaling a⁻¹ u)
    let V := x.F.free t (x.F.scaling a⁻¹ v)
    boundedEnergy x (a * D) U → boundedEnergy x (a * D) V → fastTwoScalars x U = U →
    (∀ᵐ l ∂volume, ∀ i, x.F.wave (2+n) V l i ≠ 0 → ∀ j, i j ≠ sc) →
    RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
          (ActiveBands.block d A c (2*k+1) 2 2)) n U V =
      (a : ℂ)^2 * RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
          (fastConversionKernel d A c D k a)) n (x.F.free (a*t) u) (x.F.free (a*t) v) := by
  intro U V hU hV hscalar htensor
  let w := ActiveBands.width d (2*k+1)
  have hw : WidthValid (some w) := ActiveBands.width_bounds d (2*k+1)
  let K := ActiveBands.block d A c (2*k+1) 2 2
  let Kcut : KernelRS 2 2 := fun q l i j =>
    if massShell q ∧ massShell l ∧ invariantMass (total q) ≤ a * D then K q l i j else 0
  let M : KernelRS 2 2 := fun q l i j =>
    if allScalar i ∧ (∀ b, j b ≠ sc) then Kcut q l i j else 0
  calc
    _ = RadialForms.lifted x (RadialForms.active p ϑ (some w) Kcut) n U V :=
      fastConversion_mass_cut p ϑ (some w) n K hU hV
    _ = RadialForms.lifted x (RadialForms.active p ϑ (some w) M) n U V :=
      fastConversion_species p ϑ hw n Kcut hscalar htensor
    _ = RadialForms.lifted x (RadialForms.active p ϑ (some w) (fun q l => M (a • q) (a • l))) n
        (x.F.free (a*t) u) (x.F.free (a*t) v) :=
      fastConversion_free_dilate S hF p ϑ hw n M ha u v t
    _ = _ := by
      have hK : (fun q l => M (a • q) (a • l)) =
          fun q l i j => (a : ℂ)^2 * fastConversionKernel d A c D k a q l i j :=
        conversion_scaled_kernel d A k ha D
      rw [hK, conversion_lift_kernel_mul]

end QG.Scalar.Scattering
