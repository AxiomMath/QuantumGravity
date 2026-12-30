import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)

theorem flight_frame_moment_series (S : ℕ × ℕ → ℝ) (n m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ∀ (g : ℕ → Env) (f : Env),
      (∀ i ≤ n, ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i) ≤ S j) →
      (∀ z, faceFlatComplexFourier f z =
        (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
          ∑ i ∈ Finset.range (n+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i) (l⁻¹ • (z-l^2 • p))) →
      FlightFrameMoment l p m ((faceFlatComplexFourier f).toLp 2 volume) C := by
  obtain ⟨K, hK, hOffset⟩ := flight_frame_offset_price S m
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hN : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine ⟨((n : ℝ) + 1) * K, hK.trans (le_mul_of_one_le_left hK₀ hN), ?_⟩
  intro l hl y p g f hG hF
  classical
  let s := Finset.range (n+1)
  let raw (i : ℕ) (k : Space3) : ℂ :=
    (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) y *
      faceFlatComplexFourier (g i) (l⁻¹ • (k - l^2 • p))
  have hPrice (i : ℕ) (hi : i ∈ s) :
      Measurable (raw i) ∧ MemLp (fun k => (flightFrameOffset l p k)^m • raw i k) 2 volume ∧
        lpNorm (fun k => (flightFrameOffset l p k)^m • raw i k) 2 volume ≤ K :=
    hOffset hl y p (g i) (hG i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hMem (i : ℕ) (hi : i ∈ s) : MemLp (raw i) 2 volume := by
    obtain ⟨hMeas, hWeighted, _⟩ := hPrice i hi
    refine hWeighted.mono hMeas.aestronglyMeasurable (.of_forall fun k => ?_)
    have hOne : 1 ≤ flightFrameOffset l p k := le_add_of_nonneg_right (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hOne) _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hOne)
  let U (i : ℕ) : FourierLp := if hi : i ∈ s then (hMem i hi).toLp (raw i) else 0
  have hRep (i : ℕ) (hi : i ∈ s) : ⇑(U i) =ᵐ[volume] raw i := by
    dsimp only [U]
    rw [dite_eq_left hi]
    exact (hMem i hi).coeFn_toLp
  let a (i : ℕ) : ℂ := ((l⁻¹ : ℝ) : ℂ)^i
  let term (i : ℕ) : FourierLp := a i • U i
  have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans hl)
  have hTerm (i : ℕ) (hi : i ∈ s) : FlightFrameMoment l p m (term i) K := by
    have hU : FlightFrameMoment l p m (U i) K :=
      (FlightFrameMoment.coe_iff (hRep i hi)).mpr (hPrice i hi).2
    refine (hU.smul (a i)).mono ?_
    dsimp only [a]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hInv]
    exact mul_le_of_le_one_left hK₀ (pow_le_one₀ hInv (inv_le_one_of_one_le₀ hl))
  have hSum := FlightFrameMoment.sum s hTerm
  have hBudget : (∑ i ∈ s, K) = ((n : ℝ) + 1) * K := by
    simp only [Finset.sum_const, nsmul_eq_mul, s, Finset.card_range, Nat.cast_add, Nat.cast_one]
  rw [hBudget] at hSum
  have hTermRep (i : ℕ) (hi : i ∈ s) :
      ⇑(term i) =ᵐ[volume] fun k => a i * raw i k :=
    (Lp.coeFn_smul (a i) (U i)).trans ((hRep i hi).mono fun k hk => by
      simp only [Pi.smul_apply, hk, smul_eq_mul])
  have hAll : ∀ᵐ k ∂volume, ∀ i ∈ s, term i k = a i * raw i k :=
    (s.eventually_all).mpr hTermRep
  have hEq : (faceFlatComplexFourier f).toLp 2 volume = ∑ i ∈ s, term i := by
    apply Lp.ext
    filter_upwards [(faceFlatComplexFourier f).coeFn_toLp 2 volume, Lp.coeFn_finsetSum s term, hAll]
      with k hLeft hRight hTerms
    rw [hLeft, hRight, Finset.sum_apply, hF k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hTerms i hi]
    dsimp only [a, raw]
    ring
  rw [hEq]
  exact hSum

end QG.Scalar.Fields
