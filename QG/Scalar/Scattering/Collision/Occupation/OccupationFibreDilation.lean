import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreIntegral
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Radial.RadialLegMeasure

/-! Positive dilation on the canonical fixed-total shell integral. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem smul_mem_futureCone_iff {s : ℝ} (hs : 0 < s) (P : Four) :
    s • P ∈ futureCone ↔ P ∈ futureCone := by
  change ‖s • P.2‖ < s * P.1 ↔ ‖P.2‖ < P.1
  rw [norm_smul, Real.norm_of_nonneg hs.le, mul_lt_mul_iff_right₀ hs]

private theorem nullVec_dilate {s : ℝ} (hs : 0 ≤ s) (k : Space3) :
    nullVec (s • k) = s • nullVec k := by
  exact Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hs]) rfl

private theorem smul_shell_snoc (s : ℝ) {m : ℕ} (p : Shell m) (k : Space3) :
    s • (Fin.snoc p k : Shell (m+1)) = Fin.snoc (s • p) (s • k) := by
  funext i
  cases i using Fin.lastCases <;> simp only [Pi.smul_apply, Fin.snoc_last, Fin.snoc_castSucc]

/-- An occupation with 2 + n null legs has fixed-total phase-space degree 2 * n. -/
theorem occupationFibreIntegral_dilate {s : ℝ} (hs : 0 < s) (n : ℕ) (P : Four)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral n (s • P) F =
      ENNReal.ofReal (s ^ (2*n)) * occupationFibreIntegral n P (fun p => F (s • p)) := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, smul_mem_futureCone_iff hs, hP, ite_true,
        boostedRestPair_smul hs P hP, mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    · simp [occupationFibreIntegral, smul_mem_futureCone_iff hs, hP]
  | succ n ih =>
    let G (k : Space3) :=
      occupationFibreIntegral n (s • P - nullVec k) (fun p => F (Fin.snoc p k))
    have hsnoc : Measurable (fun z : Space3 × Shell (2+n) =>
        (Fin.snoc z.2 z.1 : Shell (2+n+1))) :=
      (measurable_shell_snoc (2+n)).comp (measurable_snd.prodMk measurable_fst)
    have hsub : Measurable (fun k : Space3 => s • P - nullVec k) := by
      unfold nullVec
      fun_prop
    have hG : Measurable G := measurable_occupationFibreIntegral_param n hsub (hF.comp hsnoc)
    have hFk (k : Space3) : Measurable (fun p : Shell (2+n) => F (Fin.snoc p k)) :=
      (hF.comp hsnoc).comp (measurable_const.prodMk measurable_id)
    have hscaled (k : Space3) :
        G (s • k) = ENNReal.ofReal (s ^ (2*n)) *
          occupationFibreIntegral n (P - nullVec k) (fun p => F (s • Fin.snoc p k)) := by
      dsimp only [G]
      rw [nullVec_dilate hs.le, ← smul_sub, ih _ (hFk (s • k))]
      simp only [smul_shell_snoc]
    calc
      _ = ENNReal.ofReal (s ^ 2) * ∫⁻ k, G (s • k) ∂occupationLegMeasure :=
        lintegral_radialLegMeasure_dilate hs hG
      _ = _ := by
        simp only [hscaled, occupationFibreIntegral]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (sq_nonneg s), show 2*(n+1) = 2+2*n by omega, pow_add]

/-- The rest-frame fibre at mass m is obtained by scaling the unit-mass fibre. -/
theorem occupationFibreIntegral_rest_mass {m : ℝ} (hm : 0 < m) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    occupationFibreIntegral n (m, 0) F =
      ENNReal.ofReal (m ^ (2*n)) * occupationFibreIntegral n (1, 0) (fun p => F (m • p)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using
    occupationFibreIntegral_dilate hm n (1, 0) hF

end QG.Scalar.Scattering
