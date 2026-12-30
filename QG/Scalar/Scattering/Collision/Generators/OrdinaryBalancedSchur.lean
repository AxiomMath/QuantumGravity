import QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
import QG.Scalar.Scattering.Collision.Generators.OrdinaryLiftBound

/-! The mass balance in asymmetric Schur eliminates all excess dependence
on the choice of incoming and outgoing arities. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private def massBalance (a b : ℕ) (m : ℝ) : ℝ :=
  if 0 < m then m^a / m^b else 1

private theorem positive_massBalance (a b : ℕ) (m : ℝ) : 0 < massBalance a b m := by
  unfold massBalance
  split <;> positivity

private theorem measurable_massBalance (a b : ℕ) : Measurable (massBalance a b) := by
  unfold massBalance
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem massBalance_mul (a b : ℕ) {m : ℝ} (hm : 0 < m) :
    massBalance a b m * m^(2*b) = m^(a+b) := by
  rw [massBalance, ite_eq_left hm, two_mul, pow_add, pow_add]
  field_simp [hm.ne']

private theorem massBalance_inv (a b : ℕ) (m : ℝ) :
    (massBalance a b m)⁻¹ = massBalance b a m := by
  by_cases hm : 0 < m <;> simp [massBalance, hm, inv_div]

private theorem balanced_fibre_constant {a b : ℕ} (P : Four) (hP : P ∈ futureCone) {B : ℝ}
    (hB : 0 ≤ B) {W : Shell (2+b) → ℝ} (hW : ∀ᵐ q ∂occupationFibreMeasure b P,
      W q * invariantMass P^(a+b) ≤ B) :
    (∫⁻ q, ENNReal.ofReal (W q * massBalance a b (invariantMass P)) ∂occupationFibreMeasure b P) ≤
      ENNReal.ofReal B * occupationRestMeasure b univ := by
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  have hm' : 0 < m^(2*b) := pow_pos hm _
  calc
    _ ≤ ∫⁻ _ : Shell (2+b), ENNReal.ofReal (B / m^(2*b)) ∂occupationFibreMeasure b P := by
      apply lintegral_mono_ae
      filter_upwards [hW] with q hq
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hm').2 ?_)
      rwa [mul_assoc, massBalance_mul a b hm]
    _ = _ := by
      rw [lintegral_const, occupationFibreMeasure_univ_eq b hP, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hB hm'.le), div_mul_cancel₀ _ hm'.ne']

def ordinaryMassBalance (a b : ℕ) (z : Shell (2+a) × Shell (2+b)) : ℝ :=
  massBalance a b (invariantMass (total z.1))

theorem measurable_ordinaryMassBalance (a b : ℕ) : Measurable (ordinaryMassBalance a b) := by
  apply (measurable_massBalance a b).comp
  unfold total nullVec invariantMass minkowski
  fun_prop

theorem positive_ordinaryMassBalance (a b : ℕ) (z : Shell (2+a) × Shell (2+b)) :
    0 < ordinaryMassBalance a b z :=
  positive_massBalance a b _

/-- Both absolute Cartesian marginals have the same active-mass power
(a+b=r+s-4) after inserting reciprocal mass weights. -/
theorem activeWeightedMarginals_of_balanced_pointwise {c : Constants} {x : Realized c}
    (p : Packets x) (a b : ℕ) (K : KernelRS (2+a) (2+b))
    (i : Spins (2+a)) (j : Spins (2+b))
    (hK : Measurable (fun z : Shell (2+a) × Shell (2+b) => K z.1 z.2 i j))
    {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ u v, total u = total v →
      ‖K u v i j‖ * invariantMass (total u)^(a+b) ≤ B) :
    ActiveWeightedMarginals p K i j (ordinaryMassBalance a b)
      (ENNReal.ofReal B * occupationRestMeasure b univ)
      (ENNReal.ofReal B * occupationRestMeasure a univ) := by
  constructor
  · let W (z : Shell (2+a) × Shell (2+b)) :=
      ENNReal.ofReal (‖K z.1 z.2 i j‖ * ordinaryMassBalance a b z)
    have hW : Measurable W := (hK.norm.mul (measurable_ordinaryMassBalance a b)).ennreal_ofReal
    have hrow (u : Shell (2+a)) (hu : total u ∈ futureCone) :
        (∫⁻ v, W (u, v) ∂occupationFibreMeasure b (total u)) ≤
          ENNReal.ofReal B * occupationRestMeasure b univ := by
      apply balanced_fibre_constant (total u) hu hB
      filter_upwards [ae_occupationFibreMeasure_total b (total u)] with v hv
      exact hpoint u v hv.symm
    have h := ordinary_cartesian_left_of_fibre_row p a b hW
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hrow
    simpa only [W, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
      (positive_ordinaryMassBalance a b _).le)] using h
  · let W (z : Shell (2+a) × Shell (2+b)) :=
      ENNReal.ofReal (‖K z.1 z.2 i j‖ * (ordinaryMassBalance a b z)⁻¹)
    have hW : Measurable W := (hK.norm.mul (measurable_ordinaryMassBalance a b).inv).ennreal_ofReal
    have hrow (v : Shell (2+b)) (hv : total v ∈ futureCone) :
        (∫⁻ u, W (u, v) ∂occupationFibreMeasure a (total v)) ≤
          ENNReal.ofReal B * occupationRestMeasure a univ := by
      have he : W ∘ (fun u : Shell (2+a) => (u, v)) =ᵐ[occupationFibreMeasure a (total v)]
          fun u => ENNReal.ofReal (‖K u v i j‖ * massBalance b a (invariantMass (total v))) := by
        filter_upwards [ae_occupationFibreMeasure_total a (total v)] with u hu
        simp [W, ordinaryMassBalance, hu, massBalance_inv]
      rw [show (fun u => W (u, v)) = W ∘ (fun u => (u, v)) from rfl, lintegral_congr_ae he]
      apply balanced_fibre_constant (total v) hv hB
      filter_upwards [ae_occupationFibreMeasure_total a (total v)] with u hu
      simpa only [hu, add_comm b a] using hpoint u v hu
    have h := ordinary_cartesian_right_of_fibre_column p a b hW
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hrow
    simpa only [W, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
      (inv_nonneg.mpr (positive_ordinaryMassBalance a b _).le))] using h

/-- The actual lift preserves the geometric-mean mass power at every
spectator count, without introducing an occupation factor. -/
theorem lifted_le_of_balanced_pointwise {c : Constants} {x : Realized c}
    (p : Packets x) (a b : ℕ) (M : BlockLaw) (K : KernelRS (2+a) (2+b))
    (n : ℕ) (u v : x.H.E) {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (hK : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => K z.1 z.2 i j))
    (hMK : ∀ i j, ∀ᵐ z ∂p.measure (2+a) (2+b), M (2+a) (2+b) z.1 z.2 i j =
      K z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ))
    {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ u v i j, total u = total v →
      ‖K u v i j‖ * invariantMass (total u)^(a+b) ≤ B) :
    ‖lifted p M (2+a) (2+b) n u v‖ ≤
      ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
      (Real.sqrt ((occupationRestMeasure a univ).toReal) *
        Real.sqrt ((occupationRestMeasure b univ).toReal) * B * Real.sqrt (D^(2+a+(2+b)))) *
      ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖ := by
  have h := lifted_le_of_activeWeightedMarginals p (by omega) (by omega) M K n u v hD hu hv hK hMK
    (ordinaryMassBalance a b) (measurable_ordinaryMassBalance a b) (positive_ordinaryMassBalance a b)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (fun i j => activeWeightedMarginals_of_balanced_pointwise p a b K i j (hK i j) hB
      (fun u v huv => hpoint u v i j huv))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, Real.sqrt_mul hB] at h
  convert h using 1
  let P := (Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b)) *
    Real.sqrt ((occupationRestMeasure a univ).toReal) * Real.sqrt ((occupationRestMeasure b univ).toReal) *
    Real.sqrt (D^(2+a+(2+b))) * ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ *
    ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖
  calc
    _ = P * B := by unfold P; ring
    _ = P * (Real.sqrt B)^2 := by rw [Real.sq_sqrt hB]
    _ = _ := by unfold P; ring

end QG.Scalar.Scattering
