import QG.Scalar.Fields.Slices.ADMCompactWaveSolve

/-! Pointwise local energy for a finite real symmetric wave system. -/

noncomputable section

open Matrix
open scoped ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum)

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean state after conjugation by the spatial frame. -/
def framedWaveEnergy (u : Four → ι → ℝ) (p : Four) : ℝ := ∑ i, (u p i)^2

/-- The flux in a coordinate spatial direction. The principal matrices
are on the derivative side of the equation. -/
def framedWaveFlux (A : Axis → Four → Matrix ι ι ℝ) (u : Four → ι → ℝ)
    (k : Axis) (p : Four) : ℝ := ∑ i, ∑ j, u p i * A k p i j * u p j

/-- The matrix contributing to the local quadratic energy density. -/
def framedWaveBulk (A : Axis → Four → Matrix ι ι ℝ) (B : Four → Matrix ι ι ℝ)
    (p : Four) (i j : ι) : ℝ := 2 * B p i j + ∑ k : Axis, d4 (fun q => A k q i j) k.succ p

/-- Symmetry cancels all derivatives of the solution in the bulk flux
identity. No integrability over the whole spatial slice is needed. -/
theorem framedWave_balance {A : Axis → Four → Matrix ι ι ℝ} {B : Four → Matrix ι ι ℝ}
    {u : Four → ι → ℝ} {p : Four}
    (hu : ∀ i, DifferentiableAt ℝ (fun q => u q i) p)
    (hA : ∀ k i j, DifferentiableAt ℝ (fun q => A k q i j) p)
    (hSymm : ∀ k, (A k p).IsSymm)
    (hEq : ∀ i, d4 (fun q => u q i) 0 p +
      (∑ k : Axis, ∑ j, A k p i j * d4 (fun q => u q j) k.succ p) =
        ∑ j, B p i j * u p j) :
    d4 (framedWaveEnergy u) 0 p + (∑ k : Axis, d4 (framedWaveFlux A u k) k.succ p) =
      ∑ i, ∑ j, framedWaveBulk A B p i j * (u p i * u p j) := by
  have ht : d4 (framedWaveEnergy u) 0 p = ∑ i, 2 * u p i * d4 (fun q => u q i) 0 p := by
    unfold framedWaveEnergy
    rw [d4_sum (f := fun i q => (u q i)^2) Finset.univ (fun i _ => (hu i).pow 2) 0]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [pow_two]
    rw [d4_mul (hu i) (hu i)]
    ring
  have hx (k : Axis) : d4 (framedWaveFlux A u k) k.succ p =
      (∑ i, ∑ j, 2 * u p i * A k p i j * d4 (fun q => u q j) k.succ p) +
        ∑ i, ∑ j, d4 (fun q => A k q i j) k.succ p * (u p i * u p j) := by
    unfold framedWaveFlux
    let f (i j : ι) (q : Four) := u q i * A k q i j * u q j
    have hD (i j : ι) : DifferentiableAt ℝ (f i j) p := ((hu i).mul (hA k i j)).mul (hu j)
    have hD' (i j : ι) : d4 (f i j) k.succ p =
      (d4 (fun q => u q i) k.succ p * A k p i j + u p i * d4 (fun q => A k q i j) k.succ p) *
        u p j + u p i * A k p i j * d4 (fun q => u q j) k.succ p := by
      unfold f
      rw [d4_mul (f := fun q => u q i * A k q i j) ((hu i).mul (hA k i j)) (hu j),
        d4_mul (hu i) (hA k i j)]
    change d4 (fun p => ∑ i, ∑ j, f i j p) k.succ p = _
    rw [d4_sum (f := fun i q => ∑ j, f i j q) Finset.univ
      (fun i _ => DifferentiableAt.fun_sum fun j _ => hD i j) _]
    simp_rw [d4_sum (f := f _) Finset.univ (fun j _ => hD _ j) _, hD']
    have hs : (∑ i, ∑ j, d4 (fun q => u q i) k.succ p * A k p i j * u p j) =
        ∑ i, ∑ j, u p i * A k p i j * d4 (fun q => u q j) k.succ p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [(hSymm k).apply i j]
        ring
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hs]
    have h₁ (i j : ι) :
        u p i * d4 (fun q => A k q i j) k.succ p * u p j =
          d4 (fun q => A k q i j) k.succ p * (u p i * u p j) := by ring
    simp_rw [h₁, two_mul, add_mul, Finset.sum_add_distrib]
    abel
  have he (i : ι) : d4 (fun q => u q i) 0 p = (∑ j, B p i j * u p j) -
      ∑ k : Axis, ∑ j, A k p i j * d4 (fun q => u q j) k.succ p :=
    eq_sub_of_add_eq (hEq i)
  rw [ht]
  simp_rw [he, hx, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hCross :
      (∑ i, ∑ k : Axis, ∑ j, 2 * u p i * (A k p i j * d4 (fun q => u q j) k.succ p)) =
        ∑ k : Axis, ∑ i, ∑ j, 2 * u p i * A k p i j * d4 (fun q => u q j) k.succ p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hCross]
  unfold framedWaveBulk
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hOrder :
      (∑ k : Axis, ∑ i, ∑ j, d4 (fun q => A k q i j) k.succ p * (u p i * u p j)) =
        ∑ i, ∑ j, ∑ k : Axis, d4 (fun q => A k q i j) k.succ p * (u p i * u p j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hOrder]
  have hb :
      (∑ i, ∑ j, 2 * u p i * (B p i j * u p j)) =
        ∑ i, ∑ j, 2 * B p i j * (u p i * u p j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hb]
  abel

/-- A pointwise entry bound controls the bulk term by the energy,
uniformly over all solutions of the fixed finite system. -/
theorem framedWave_bulk_le {A : Axis → Four → Matrix ι ι ℝ} {B : Four → Matrix ι ι ℝ}
    {u : Four → ι → ℝ} {p : Four} {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ i j, |framedWaveBulk A B p i j| ≤ M) :
    (∑ i, ∑ j, framedWaveBulk A B p i j * (u p i * u p j)) ≤
      Fintype.card ι * M * framedWaveEnergy u p := by
  have h (i j : ι) : framedWaveBulk A B p i j * (u p i * u p j) ≤
      M / 2 * ((u p i)^2 + (u p j)^2) := by
    calc
      _ ≤ |framedWaveBulk A B p i j * (u p i * u p j)| := le_abs_self _
      _ ≤ M * |u p i * u p j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hBound i j) (abs_nonneg _)
      _ ≤ _ := by
        rw [abs_mul, ← sq_abs (u p i), ← sq_abs (u p j)]
        have he : |u p i| * |u p j| ≤ (|u p i| ^ 2 + |u p j| ^ 2) / 2 := by
          nlinarith [sq_nonneg (|u p i| - |u p j|)]
        calc
          _ ≤ M * ((|u p i| ^ 2 + |u p j| ^ 2) / 2) := mul_le_mul_of_nonneg_left he hM
          _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Finset.mul_sum, framedWaveEnergy]
  ring

end QG.Scalar.Fields
