import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShell

/-! Exact Cartesian phase transfer for a compact input position profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.Boson QG.ScalarModel
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

/-- The position profile enters the input only at the sum frequency.
The physical Fourier normalization, if needed, is absorbed in M or g. -/
def whiteWickSumInput (s : ℝ) (M : Plane → ℂ) (g : Space3 → ℂ) (q : Plane) : ℂ :=
  M q * ∫ z, cis (-⟪q.1 + q.2, s • z⟫_ℝ) * g z

private theorem wick_cis_norm (r : ℝ) : ‖cis r‖ = 1 := by
  rw [cis, Complex.norm_exp_I_mul_ofReal]

private theorem wick_cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The outgoing position of the partial inverse transform and the
position of the original lift enter through x-z. This identity needs
only L¹ in the outgoing momentum slice and L¹ of the spatial lift. -/
theorem oneDate_whiteWick_outgoingPhase (s : ℝ) (M : Plane → ℂ) {g : Space3 → ℂ}
    (hg : Integrable g) (x p : Space3) (hM : Integrable (fun k => M (k,p))) :
    partialPosition (whiteWickSumInput s M g) (x,p) =
      ∫ z, (cis (-⟪p,s • z⟫_ℝ) * g z) * partialPosition M (x-s • z,p) := by
  let F (k z : Space3) :=
    cis ⟪k,x⟫_ℝ * (M (k,p) * (cis (-⟪k+p,s • z⟫_ℝ) * g z))
  have hE (y : Space3) : Continuous (fun k : Space3 => cis ⟪k,y⟫_ℝ) := by
    unfold cis
    fun_prop
  have hE' : Continuous (fun q : Space3 × Space3 => cis (-⟪q.1+p,s • q.2⟫_ℝ)) := by
    unfold cis
    fun_prop
  have hG : Integrable (fun q : Space3 × Space3 => F q.1 q.2)
      ((volume : Measure Space3).prod volume) := by
    apply (hM.norm.mul_prod hg.norm).mono'
    · exact (hE x).aestronglyMeasurable.comp_fst.mul
        (hM.aestronglyMeasurable.comp_fst.mul
          (hE'.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd))
    · exact ae_of_all _ fun q => le_of_eq (by simp only [F, norm_mul, wick_cis_norm, one_mul])
  have hNorm (r : ℝ) : Complex.exp (↑r * Complex.I) = cis r := by
    rw [cis, mul_comm]
  simp_rw [partialPosition_integral, hNorm, whiteWickSumInput]
  have h₁ (k : Space3) :
      cis ⟪k,x⟫_ℝ * (M (k,p) * ∫ z, cis (-⟪k+p,s • z⟫_ℝ) * g z) = ∫ z, F k z := by
    simp only [F, integral_const_mul]
  simp_rw [h₁]
  rw [integral_integral_swap hG, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext k
    have hphase : ⟪k,x⟫_ℝ + -⟪k+p,s • z⟫_ℝ = -⟪p,s • z⟫_ℝ + ⟪k,x-s • z⟫_ℝ := by
      simp only [inner_add_left, inner_sub_right]
      ring
    have he := congrArg cis hphase
    simp only [wick_cis_add] at he
    calc
      _ = (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
          ((cis ⟪k,x⟫_ℝ * cis (-⟪k+p,s • z⟫_ℝ)) * (M (k,p) * g z)) := by
        dsimp only [F]
        ring
      _ = _ := by rw [he]; ring

/-- A separated bound on the symbol kernel gives the same bound on
the contracted wave times the L¹ mass of the original lift. -/
theorem oneDate_whiteWick_outgoingGap (s : ℝ) (M : Plane → ℂ) {g : Space3 → ℂ}
    (hg : Integrable g) (x p : Space3) (hM : Integrable (fun k => M (k,p)))
    {R ρ B : ℝ} (hgap : |s| * R + ρ ≤ ‖x‖)
    (hgR : ∀ᵐ z ∂volume, R < ‖z‖ → g z = 0)
    (hbound : ∀ y : Space3, ρ ≤ ‖y‖ → ‖partialPosition M (y,p)‖ ≤ B) :
    ‖partialPosition (whiteWickSumInput s M g) (x,p)‖ ≤ B * ∫ z, ‖g z‖ := by
  rw [oneDate_whiteWick_outgoingPhase s M hg x p hM, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul B) ?_
  filter_upwards [hgR] with z hz
  by_cases h : R < ‖z‖
  · simp [hz h]
  · have hle : ‖s • z‖ ≤ |s| * R := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (abs_nonneg s)
    have ht : ‖x‖ ≤ ‖x - s • z‖ + ‖s • z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - s • z) (s • z)
    have hsep : ρ ≤ ‖x - s • z‖ := by linarith
    simp only [norm_mul, wick_cis_norm, one_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hbound _ hsep) (norm_nonneg _)

end QG.Scalar.Laboratory
