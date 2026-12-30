import QG.Scalar.Fields.Occupation.TripleForm
import QG.Boson.Products
import QG.Boson.AmpSpace

/-! The scalar three-leg product and its norm bounds in Lebesgue shell L². -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Fields Boson

set_option autoImplicit false

private def mixedVector {f : Fin 3 → Amp} (hf : ∀ i, Amplitude (f i)) :
    GuardShellL2 3 :=
  (product_mem hf (fun _ => sc)).toLp _

private theorem mixedVector_ae {f : Fin 3 → Amp} (hf : ∀ i, Amplitude (f i)) :
    (mixedVector hf : Shell 3 → ℂ) =ᵐ[volume] fun k => ∏ i, f i (k i) sc :=
  (product_mem hf (fun _ => sc)).coeFn_toLp

private theorem scalar_integral_le {f : Amp} (hf : Amplitude f) :
    (∫ k, ‖f k sc‖ ^ 2) ≤ normAmp f ^ 2 := by
  have hInt (a : Component) : Integrable (fun k => ‖f k a‖ ^ 2) volume :=
    (hf.1 a).integrable_norm_pow (by decide)
  have hPair : pairAmp f f = ((∫ k, ∑ a, ‖f k a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    exact integral_complex_ofReal
  have hNorm : (∫ k, ∑ a, ‖f k a‖ ^ 2 : ℝ) = normAmp f ^ 2 := by
    rw [pair_norm_sq hf, ← Complex.ofReal_pow] at hPair
    exact (Complex.ofReal_inj.mp hPair).symm
  rw [← hNorm]
  exact integral_mono (hInt sc) (integrable_finsetSum _ fun a _ => hInt a)
    (fun k => Finset.single_le_sum (f := fun a => ‖f k a‖ ^ 2)
      (fun a _ => sq_nonneg ‖f k a‖) (Finset.mem_univ sc))

private theorem shell_norm_sq (v : GuardShellL2 3) :
    ‖v‖ ^ 2 = ∫ k, ‖v k‖ ^ 2 := by
  rw [Lp.norm_def, ← lpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (Lp.memLp v).aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem mixedVector_norm {f : Fin 3 → Amp} (hf : ∀ i, Amplitude (f i)) :
    ‖mixedVector hf‖ ≤ ∏ i, normAmp (f i) := by
  have hNonneg : 0 ≤ ∏ i, normAmp (f i) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) hNonneg).mp
  rw [shell_norm_sq, ← Finset.prod_pow]
  calc
    (∫ k, ‖mixedVector hf k‖ ^ 2) =
        ∫ k : Shell 3, ∏ i, ‖f i (k i) sc‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [mixedVector_ae hf] with k hk
      rw [hk, norm_prod, ← Finset.prod_pow]
    _ = ∏ i, ∫ x, ‖f i x sc‖ ^ 2 :=
      integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => Space3)
        (fun i x => ‖f i x sc‖ ^ 2)
    _ ≤ ∏ i, normAmp (f i) ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (fun i _ => scalar_integral_le (hf i))

/-- The three scalar legs of an amplitude, represented in shell L². -/
def tripleVector {f : Amp} (hf : Amplitude f) : GuardShellL2 3 :=
  mixedVector (f := fun _ : Fin 3 => f) (fun _ => hf)

theorem tripleVector_ae {f : Amp} (hf : Amplitude f) :
    (tripleVector hf : Shell 3 → ℂ) =ᵐ[volume] fun k => ∏ i, f (k i) sc :=
  mixedVector_ae (f := fun _ : Fin 3 => f) (fun _ => hf)

theorem tripleVector_norm {f : Amp} (hf : Amplitude f) :
    ‖tripleVector hf‖ ≤ normAmp f ^ 3 := by
  simpa only [tripleVector, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    mixedVector_norm (f := fun _ : Fin 3 => f) (fun _ => hf)

/-- On an amplitude norm ball of radius C the scalar triple product is 3 C²-Lipschitz. -/
theorem tripleVector_sub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {C : ℝ} (h₁ : normAmp f ≤ C) (h₂ : normAmp g ≤ C) :
    ‖tripleVector hf - tripleVector hg‖ ≤ 3 * C ^ 2 * normAmp (f - g) := by
  let first : Fin 3 → Amp := ![f - g, f, f]
  let second : Fin 3 → Amp := ![g, f - g, f]
  let third : Fin 3 → Amp := ![g, g, f - g]
  have hd : Amplitude (f - g) := amplitude_sub hf hg
  have hFirst : ∀ i, Amplitude (first i) := by
    intro i
    fin_cases i
    · exact hd
    · exact hf
    · exact hf
  have hSecond : ∀ i, Amplitude (second i) := by
    intro i
    fin_cases i
    · exact hg
    · exact hd
    · exact hf
  have hThird : ∀ i, Amplitude (third i) := by
    intro i
    fin_cases i
    · exact hg
    · exact hg
    · exact hd
  let u := mixedVector hFirst
  let v := mixedVector hSecond
  let w := mixedVector hThird
  have hExpand : tripleVector hf - tripleVector hg = (u + v) + w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (tripleVector hf) (tripleVector hg), Lp.coeFn_add (u + v) w,
      Lp.coeFn_add u v, tripleVector_ae hf, tripleVector_ae hg,
      mixedVector_ae hFirst, mixedVector_ae hSecond, mixedVector_ae hThird] with k hs hSum hAdd
        hF hG hu hv hw
    change u k = _ at hu
    change v k = _ at hv
    change w k = _ at hw
    simp only [Pi.sub_apply, Pi.add_apply] at hs hSum hAdd
    rw [hs, hSum, hAdd, hF, hG, hu, hv, hw]
    simp only [Fin.prod_univ_three, first, second, third, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.sub_apply]
    ring
  have hu : ‖u‖ ≤ normAmp (f - g) * normAmp f * normAmp f := by
    have h := mixedVector_norm hFirst
    rw [Fin.prod_univ_three] at h
    exact h
  have hv : ‖v‖ ≤ normAmp g * normAmp (f - g) * normAmp f := by
    have h := mixedVector_norm hSecond
    rw [Fin.prod_univ_three] at h
    exact h
  have hw : ‖w‖ ≤ normAmp g * normAmp g * normAmp (f - g) := by
    have h := mixedVector_norm hThird
    rw [Fin.prod_univ_three] at h
    exact h
  have hf₀ : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hd₀ : 0 ≤ normAmp (f - g) := Real.sqrt_nonneg _
  have hC : 0 ≤ C := hf₀.trans h₁
  rw [hExpand]
  calc
    ‖(u + v) + w‖ ≤ (‖u‖ + ‖v‖) + ‖w‖ :=
      (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
    _ ≤ normAmp (f - g) * normAmp f * normAmp f +
          normAmp g * normAmp (f - g) * normAmp f +
          normAmp g * normAmp g * normAmp (f - g) :=
      add_le_add (add_le_add hu hv) hw
    _ ≤ normAmp (f - g) * C * C + C * normAmp (f - g) * C +
          C * C * normAmp (f - g) := by gcongr
    _ = _ := by ring

end QG.Scalar.Integration.RegisteredQuiet
