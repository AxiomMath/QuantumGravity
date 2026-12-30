import QG.Scalar.Integration.Placement.RegisteredPrincipalFibres

/-! Fix the total momentum, the complementary particles and the normalized
shape of the selected block. This single read works for the entry, the
flight tags and scalar hard copies, including reflected patches. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Scattering

set_option autoImplicit false

variable {k : ℕ}

private def width (B : Finset (Fin k)) (q : Shell k) : ℝ :=
  ∑ i ∈ B, ‖q i - (B.card : ℝ)⁻¹ • ∑ j ∈ B, q j‖

/-- Normalize only the selected legs. All other momenta are retained. -/
def reserveCoordinates (c : Constants) (B : Finset (Fin k)) (q : Shell k) : Space3 × Shell k :=
  (Body.momentum c q, fieldCentredDilation B q (width B q)⁻¹)

theorem reserveCoordinates_dilation (c : Constants) (B : Finset (Fin k)) (q : Shell k)
    {r : ℝ} (hr : 0 < r) :
    reserveCoordinates c B (fieldCentredDilation B q r) = reserveCoordinates c B q := by
  have h : width B (fieldCentredDilation B q r) = r * width B q := by
    unfold width
    rw [fieldCentredDilation_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [fieldCentredDilation_apply, ite_eq_left hi, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
  unfold reserveCoordinates
  rw [fieldCentredDilation_momentum, h, mul_inv_rev, ← div_eq_mul_inv,
    fieldCentredDilation_ratio B q hr.ne']

/-- Finitely many radial profiles on each patch. Both the shape and the
complement of the block may carry arbitrary separable multiplicity. -/
def ReserveModes {c : Constants} (x : Realized c) (S : Set x.H.E) (l : Spins k) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (D : ι → Set (Shell k)) (B : ι → Finset (Fin k))
    (rank : ι → ℕ) (W : ∀ i, Fin (rank i) → Shell k → ℂ),
    (∀ i, MeasurableSet (D i)) ∧ (∀ i, 3 ≤ (B i).card) ∧
    (∀ u ∈ S, ∀ᵐ q ∂volume, x.F.wave k u q l ≠ 0 → ∃ i, q ∈ D i) ∧
    ∀ i, ∀ u ∈ S, ∃ A : Fin (rank i) → Space3 × Shell k → ℂ,
      ∀ᵐ q ∂volume, q ∈ D i →
        x.F.wave k u q l = ∑ j, W i j q * A j (reserveCoordinates c (B i) q)

theorem ReserveModes.profiles {c : Constants} {x : Realized c} {S : Set x.H.E} {l : Spins k}
    (modes : ReserveModes x S l) : FieldCutProfiles x S l := by
  obtain ⟨ι, _, D, B, rank, W, meas, size, cover, pieces⟩ := modes
  exact profiles_of_modes S l D B rank W (fun i => reserveCoordinates c (B i))
    meas size cover (fun i z _ h _ => reserveCoordinates_dilation c (B i) z
      (zero_lt_one.trans h.1)) pieces

end QG.Scalar.Integration.RegisteredPrincipalVacancies
