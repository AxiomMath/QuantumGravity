import QG.Scalar.Dynamics.Einstein.MarkedWords.EndpointColumn

/-! The difference quotient preserves the common row and spectral cutoffs. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false

private theorem clear_smul {c : Constants} {R : ShiftRows c} {A : ℝ}
    {u : completedHilbert.E} (hu : R.Clear A u) (a : ℂ) : R.Clear A (a • u) := by
  constructor
  · intro n
    filter_upwards [hu.1 n, completedSectors.wave_smul n a u] with k hk hw σ hσ
    apply hk σ
    intro hZero
    apply hσ
    have hZero' : completedSectors.wave n u k σ = 0 := hZero
    change completedSectors.wave n (a • u) k σ = 0
    simpa only [Pi.smul_apply, hZero', smul_zero] using congrFun hw σ
  · intro j hj
    by_contra hPrice
    have hZero : R.col u j = 0 := not_ne_iff.mp fun hn => hPrice (hu.2 j hn)
    apply hj
    unfold col responseRetainedVector at hZero ⊢
    erw [map_smul, hZero]
    exact (smul_zero a : a • (0 : completedHilbert.E) = 0)

/-- A secant between two clear capped columns approximates the generator vector. -/
theorem Clear.secant {c : Constants} {R : ShiftRows c} {D A τ M E : ℝ}
    {u v y z w : completedHilbert.E}
    (hu : R.Clear (D*A) u) (hv : R.Clear (D*A) v)
    (hu' : ClippedCaps c D A u) (hv' : ClippedCaps c D A v)
    (hτ : 0 < τ) (hy : ‖y-u‖ ≤ E) (hz : ‖z-v‖ ≤ E)
    (h : ‖y-z-((τ:ℂ)*Complex.I) • w‖ ≤ τ^2*M) :
    ∃ q, R.Clear (D*A) q ∧ ClippedCaps c D A q ∧ ‖w-q‖ ≤ τ*M + 2*E/τ := by
  let a : ℂ := (τ:ℂ)*Complex.I
  let q : completedHilbert.E := a⁻¹ • (u-v)
  have haNorm : ‖a‖ = τ := by
    dsimp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_I, mul_one]
  have ha : a ≠ 0 := by
    intro hZero
    exact hτ.ne' (haNorm.symm.trans (hZero ▸ norm_zero))
  have hDiff : R.Clear (D*A) (u-v) := by
    let f : Fin 2 → completedHilbert.E := Fin.cons u (fun _ => (-1 : ℂ) • v)
    have hf (i : Fin 2) : R.Clear (D*A) (f i) := by
      fin_cases i
      · exact hu
      · exact clear_smul hv (-1)
    simpa only [Fin.sum_univ_two, f, Fin.cons_zero, Fin.cons_one, neg_one_smul, ← sub_eq_add_neg]
      using (Clear.sum (I := Finset.univ) (f := f) (fun i _ => hf i))
  have hFixed (P : Op completedHilbert) (huP : P u = u) (hvP : P v = v) : P q = q := by
    dsimp only [q]
    rw [map_smul, map_sub, huP, hvP]
  have hCaps : ClippedCaps c D A q :=
    ⟨hFixed ((base c).F.energy.P (Iic (D * A^(5/3 : ℝ)))) hu'.1 hv'.1,
      hFixed ((clippedSquareSpectrum completedSectors c.hbar).P (Iic (D * A^(17/12 : ℝ))))
        hu'.2 hv'.2⟩
  refine ⟨q, clear_smul hDiff a⁻¹, hCaps, ?_⟩
  have hq : a • q = u-v := smul_inv_smul₀ ha _
  have hScaled : τ * ‖w-q‖ = ‖(y-z-a • w) - ((y-u)-(z-v))‖ := by
    rw [← haNorm, ← norm_smul, smul_sub, hq]
    rw [show a • w - (u-v) = -((y-z-a • w) - ((y-u)-(z-v))) by abel, norm_neg]
  have hError : ‖(y-z-a • w) - ((y-u)-(z-v))‖ ≤ τ^2*M + (E+E) :=
    (norm_sub_le _ _).trans (add_le_add h ((norm_sub_le _ _).trans (add_le_add hy hz)))
  calc
    ‖w-q‖ ≤ (τ^2*M + (E+E))/τ := (le_div_iff₀ hτ).mpr (by rwa [mul_comm, hScaled])
    _ = τ*M + 2*E/τ := by
      field_simp
      ring

end QG.Scalar.Dynamics.Radiation.ShiftRows
