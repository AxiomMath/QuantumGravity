import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutedPrice

/-! The Fourier price for the full shift strain in the differentiated
metric equation. The trace also lies in the kernel of the Cartesian screen. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Boson.TensorTests QG.Geometry
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private radialScreenWeight_nonneg from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutedPrice

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem radialScreenWeight_one_le (m : ℕ) (k : Space3) :
    1 ≤ radialScreenWeight m k :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

private theorem radial_screen_weighted_input_unweighted {m : ℕ} {u : Space3 → ℂ}
    (hu : Measurable u) (hW : MemLp (fun k => (radialScreenWeight m k : ℂ) * u k) 2 volume) :
    MemLp u 2 volume := by
  refine hW.mono hu.aestronglyMeasurable (.of_forall fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialScreenWeight_nonneg m k)]
  exact le_mul_of_one_le_left (norm_nonneg _) (radialScreenWeight_one_le _ _)

theorem radial_screen_weighted_shift_output_L2 :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (m : ℕ) (d : Space3 → ℂ) (u : Amp)
      (b : Component) (i : Axis), Measurable d → Integrable d →
      (∀ a, Measurable (fun k => u k a)) →
      (∀ k, radialMeshFibreProjection k (u k) b = 0) →
      let w := radialScreenWeight m
      let price := fun q => w q * (‖q‖ * ‖d q‖)
      let input := fun a k => (w k : ℂ) * u k a
      MemLp price 1 volume → (∀ a, MemLp (input a) 2 volume) →
      let H := fun k => (w k : ℂ) * ((Complex.I * (k i : ℂ)) *
        ∑ a, screenCoordinate a k b * ∫ q, d q * u (k - q) a)
      MemLp H 2 volume ∧ eLpNorm H 2 volume ≤
        C * eLpNorm price 1 volume * ∑ a, eLpNorm (input a) 2 volume := by
  obtain ⟨C, _, hC⟩ := radial_screen_commutator_weighted_L2
  refine ⟨‖C‖ₑ, enorm_lt_top, ?_⟩
  intro m d u b i hd hd₁ hu hZero w price input hPrice hInput H
  have hU a := radial_screen_weighted_input_unweighted (hu a) (hInput a)
  have he := radial_screen_commutator_outputDerivative_ae hd hd₁ hu hU b i hZero
  let F (a : Component) (k : Space3) := (w k : ℂ) *
    ∫ q, radialScreenCommutatorKernel true d (fun l => u l a) a b i k q
  have hF (a : Component) := hC m d (fun k => u k a) a b i true hd (hu a) hPrice (hInput a)
  have hEq : (∑ a, F a) =ᵐ[volume] H := by
    filter_upwards [he] with k hk
    simp only [Finset.sum_apply, F, ← Finset.mul_sum, H]
    exact congrArg ((w k : ℂ) * ·) hk
  have hMF : MemLp (∑ a, F a) 2 volume :=
    memLp_finsetSum Finset.univ (fun a _ => (hF a).1)
  refine ⟨hMF.ae_eq hEq, ?_⟩
  rw [← eLpNorm_congr_ae hEq]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (hF a).2

/-- The full symmetric gradient, before subtracting its flat trace.
The scalar entry is zero. -/
def radialNativeShiftStrain (Y : Space3 → Axis → ℂ) : Amp :=
  fun k a => a.elim (fun ij => Complex.I * ((k ij.1 : ℂ) * Y k ij.2 +
    (k ij.2 : ℂ) * Y k ij.1)) (fun _ => 0)

theorem radial_screen_native_shift_strain (Y : Space3 → Axis → ℂ) (k : Space3)
    (b : Component) : radialMeshFibreProjection k (radialNativeShiftStrain Y k) b = 0 := by
  let p := screenCoordinate b k
  have hp : Screen k p := screenCoordinate_screen b k
  have hcol (j : Axis) : ∑ i : Axis, (k i : ℂ) * p (tt i j) = 0 := hp.2.2 j
  have hrow (i : Axis) : ∑ j : Axis, (k j : ℂ) * p (tt i j) = 0 := by
    simpa only [hp.1 i] using hcol i
  have hEntry (i j : Axis) :
      screenCoordinate (tt i j) k b * (Complex.I * ((k i : ℂ) * Y k j +
        (k j : ℂ) * Y k i)) =
      (Complex.I * Y k j) * ((k i : ℂ) * p (tt i j)) +
      (Complex.I * Y k i) * ((k j : ℂ) * p (tt i j)) := by
    rw [screenCoordinate_symmetric (tt i j) b k]
    dsimp only [p]
    ring
  simp only [radialMeshFibreProjection, radialNativeShiftStrain, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  change (∑ i : Axis, ∑ j : Axis, (Complex.I * ((k i : ℂ) * Y k j +
    (k j : ℂ) * Y k i)) * screenCoordinate (tt i j) k b) = 0
  simp_rw [mul_comm (Complex.I * _), hEntry, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (Complex.I * Y k j) * ((k i : ℂ) * p (tt i j)))]
  simp only [← Finset.mul_sum, hcol, hrow, mul_zero, Finset.sum_const_zero, add_zero]


/-- In Cartesian Fourier Lebesgue measure, the order-`m` screened
output costs the order-`m` gradient of the shift and an order-two
higher frequency moment of the conformal coefficient's gradient. The
coefficient spectrum represents the conformal coefficient minus its
constant part. The strain from the constant part vanishes under the
screen. -/
theorem radial_screen_native_shift_output_weighted_L2 :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (m : ℕ) (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ)
      (b : Component) (i : Axis), Measurable d →
      (∀ a, Measurable (fun k => radialNativeShiftStrain Y k a)) →
      let w := radialScreenWeight m
      let price := fun q => (1 + ‖q‖ ^ 2) * (w q * (‖q‖ * ‖d q‖))
      let u := radialNativeShiftStrain Y
      let input := fun a k => (w k : ℂ) * u k a
      MemLp price 2 volume → (∀ a, MemLp (input a) 2 volume) →
      let H := fun k => (w k : ℂ) * ((Complex.I * (k i : ℂ)) *
        ∑ a, screenCoordinate a k b * ∫ q, d q * u (k - q) a)
      MemLp H 2 volume ∧ eLpNorm H 2 volume ≤
        C * eLpNorm price 2 volume * ∑ a, eLpNorm (input a) 2 volume := by
  obtain ⟨C, hC, hOutput⟩ := radial_screen_weighted_shift_output_L2
  obtain ⟨D, hD, hCoeff⟩ := radial_screen_coefficient_integrable
  refine ⟨C * D, ENNReal.mul_lt_top hC hD, ?_⟩
  intro m d Y b i hd hu w price u input hPrice hInput H
  let dW (q : Space3) := (w q : ℂ) * d q
  have hw : Measurable w := by unfold w radialScreenWeight; fun_prop
  have hDw : Measurable dW := (Complex.continuous_ofReal.measurable.comp hw).mul hd
  have hDwNorm (q : Space3) : ‖dW q‖ = w q * ‖d q‖ := by
    change ‖(w q : ℂ) * d q‖ = _
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ w q from radialScreenWeight_nonneg m q)]
  have hPriceEq (q : Space3) : (1 + ‖q‖ ^ 2) * (‖q‖ * ‖dW q‖) = price q := by
    rw [hDwNorm]
    dsimp only [price]
    ring
  obtain ⟨hDW₁, hF₁, hF⟩ := hCoeff hDw (by simpa only [hPriceEq] using hPrice)
  have hd₁ : Integrable d := hDW₁.mono hd.aestronglyMeasurable (.of_forall fun q => by
    rw [hDwNorm]
    exact le_mul_of_one_le_left (norm_nonneg _) (radialScreenWeight_one_le _ _))
  have hFEq (q : Space3) : ‖q‖ * ‖dW q‖ = w q * (‖q‖ * ‖d q‖) := by
    rw [hDwNorm]
    ring
  simp only [hFEq] at hF₁ hF
  have h := hOutput m d u b i hd hd₁ hu (fun k => radial_screen_native_shift_strain Y k b) hF₁ hInput
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ C * (D * eLpNorm price 2 volume) * ∑ a, eLpNorm (input a) 2 volume :=
      mul_le_mul' (mul_le_mul' le_rfl hF) le_rfl
    _ = _ := by rw [← mul_assoc C D]

end QG.Scalar.Geometry
