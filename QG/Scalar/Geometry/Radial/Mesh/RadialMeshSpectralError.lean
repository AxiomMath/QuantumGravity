import QG.Scalar.Geometry.Radial.Mesh.RadialMeshCompression

/-! Spectral tail bounds for the native log-frequency and angular
resolution, conditional on the exact local Parseval identities. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

variable {s : Schedule} {j : ℕ}

def logAngularOrder {ι : Type*} (frequency : ι → ℤ) (degree : ι → ℕ) (i : ι) : ℕ :=
  max (frequency i).natAbs (degree i)

/-- A discarded mode lies beyond the log-frequency or angular cutoff.
Its squared coefficient is controlled by the spectral moment with
order weight `max |frequency| degree`. -/
theorem logAngular_coefficient_tail_le {ι : Type*} (frequency : ι → ℤ) (degree : ι → ℕ)
    (c : ι → ℂ) (N p : ℕ)
    (hMom : Summable (fun i => (logAngularOrder frequency degree i : ℝ) ^ (2 * p) * ‖c i‖ ^ 2)) :
    (∑' i, if N < logAngularOrder frequency degree i then ‖c i‖ ^ 2 else 0) ≤
      (∑' i, (logAngularOrder frequency degree i : ℝ) ^ (2 * p) * ‖c i‖ ^ 2) /
        ((N : ℝ) + 1) ^ (2 * p) := by
  let b : ℝ := ((N : ℝ) + 1) ^ (2 * p)
  have hb : 0 < b := by dsimp [b]; positivity
  let M (i : ι) : ℝ := (logAngularOrder frequency degree i : ℝ) ^ (2 * p) * ‖c i‖ ^ 2
  let U (i : ι) : ℝ := if N < logAngularOrder frequency degree i then ‖c i‖ ^ 2 else 0
  have hU₀ (i : ι) : 0 ≤ U i := by dsimp [U]; split <;> positivity
  have hUM (i : ι) : U i ≤ M i / b := by
    dsimp only [U]
    split
    · rename_i hi
      apply (le_div_iff₀ hb).mpr
      have hi' : (N : ℝ) + 1 ≤ (logAngularOrder frequency degree i : ℝ) := by exact_mod_cast hi
      calc
        _ = b * ‖c i‖ ^ 2 := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi' _) (sq_nonneg _)
    · dsimp [M]
      positivity
  have hMdiv : Summable (fun i => M i / b) := Summable.div_const hMom _
  have hUSum := Summable.of_nonneg_of_le hU₀ hUM hMdiv
  exact (hUSum.tsum_le_tsum hUM hMdiv).trans_eq (by rw [tsum_div_const])

/-- With the exact local Parseval identities and the actual stage
matrix's window sum, the scalar Fourier Lebesgue L² error is bounded
by the omitted mass plus the joint spectral moment divided by the
resolution to the selected order. -/
theorem stage_project_scalar_logAngular_error {ι κ : Type*} [Fintype ι]
    (S : Stage s j) (z : Amp) (χ : ι → Space3 → ℝ) (u : ι → Space3 → ℂ)
    (f : κ → ℤ) (ell : κ → ℕ) (c : ι → κ → ℂ) (N p : ℕ)
    (hχ : ∀ k, ∑ i, χ i k ^ 2 ≤ 1)
    (hP : (fun k => S.project z k sc) =ᵐ[volume] fun k => ∑ i, χ i k • u i k)
    (hLocal : ∀ i, MemLp (fun k => χ i k • z k sc - u i k) 2 volume)
    (hTail : MemLp (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume)
    (hParseval : ∀ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2 =
      ∑' l, if N < logAngularOrder f ell l then ‖c i l‖ ^ 2 else 0)
    (hMom : ∀ i, Summable (fun l => (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2)) :
    lpNorm (fun k => S.project z k sc - z k sc) 2 volume ≤
      lpNorm (fun k => (1 - ∑ i, χ i k ^ 2) • z k sc) 2 volume +
        Real.sqrt (∑ i, ∑' l, (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2) /
          ((N : ℝ) + 1) ^ p := by
  refine (stage_project_scalar_error_of_windows S z χ u hχ hP hLocal hTail).trans ?_
  apply add_le_add le_rfl
  have hSum : (∑ i, lpNorm (fun k => χ i k • z k sc - u i k) 2 volume ^ 2) ≤
      (∑ i, ∑' l, (logAngularOrder f ell l : ℝ) ^ (2 * p) * ‖c i l‖ ^ 2) /
        ((N : ℝ) + 1) ^ (2 * p) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      (hParseval i).trans_le (logAngular_coefficient_tail_le f ell (c i) N p (hMom i))
  refine (Real.sqrt_le_sqrt hSum).trans_eq ?_
  rw [Real.sqrt_div (Finset.sum_nonneg (fun i _ => tsum_nonneg (fun _ => by positivity))),
    mul_comm 2 p, pow_mul, Real.sqrt_sq (by positivity)]

/-- The choice `N = ceil(b^32)` converts order-`p` spectral control into the inverse
bandwidth power `b^(-32*p)`. -/
theorem logAngular_resolution_error {b D : ℝ} (hb : 0 < b) (hD : 0 ≤ D) (p : ℕ) :
    D / ((⌈b ^ (32 : ℕ)⌉₊ : ℝ) + 1) ^ p ≤ D / b ^ (32 * p) := by
  rw [pow_mul]
  refine div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_left₀ (by positivity) ?_ p)
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

end QG.Scalar.Geometry
