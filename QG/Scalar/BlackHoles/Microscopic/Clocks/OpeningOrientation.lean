import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real central orientation kernel of Volume V, on the original proper-frame Haar law.
-/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.ReserveFibre
open QG.Scalar.Binding QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinOrthogonality
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic

open private quaternionMatrix rotationMatrix spinForm spinLength lengthSq
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover
open private diagonalWeight symmetricPower_diagonal continuous_action
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality
open private partnerVacancySO3_embedding from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

private def orientationCharacter : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | j + 2, t => (t - 1) * orientationCharacter (j + 1) t - orientationCharacter j t

private abbrev characterAt (j : ℕ) (g : Mat3) : ℝ := orientationCharacter j g.trace

private theorem characterAt_continuous (j : ℕ) : Continuous (characterAt j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id.matrix_trace
  | more j ih ih' => exact ((continuous_id.matrix_trace.sub continuous_const).mul ih').sub ih

private theorem orientation_cover_trace (g : SU2) :
    (MovingSpinCover.cover g).val.trace = 4 * (g.val 0 0).re ^ 2 - 1 := by
  change (rotationMatrix (g.val 0 0).re (g.val 0 0).im (g.val 0 1).re
    (g.val 0 1).im).trace = _
  simp [rotationMatrix, Matrix.trace, Fin.sum_univ_three]
  have h := spinLength g
  unfold lengthSq at h
  linarith

private theorem orientation_cover_trace_range (g : SU2) :
    (MovingSpinCover.cover g).val.trace ∈ Set.Icc (-1 : ℝ) 3 := by
  rw [orientation_cover_trace]
  have h := spinLength g
  unfold lengthSq at h
  constructor <;> nlinarith [sq_nonneg (g.val 0 0).re, sq_nonneg (g.val 0 0).im,
    sq_nonneg (g.val 0 1).re, sq_nonneg (g.val 0 1).im]

private theorem spin_diagonalize (g : SU2) :
    ∃ (U : unitary SpinMatrix) (z : Fin 2 → ℂ),
      g.val = U.val * Matrix.diagonal z * star U.val := by
  let a := (g.val 0 0).re
  let b := (g.val 0 0).im
  let c := (g.val 0 1).re
  let d := (g.val 0 1).im
  have hg : g.val = quaternionMatrix a b c d := spinForm g
  let B : SpinMatrix := (-Complex.I) • (g.val - (a : ℂ) • 1)
  have hB : B.IsHermitian := by
    change B.conjTranspose = B
    simp only [B, hg]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quaternionMatrix, Matrix.conjTranspose_apply,
        Complex.mul_re, Complex.mul_im]
  let U := hB.eigenvectorUnitary
  let z : Fin 2 → ℂ := fun i => (a : ℂ) + Complex.I * (hB.eigenvalues i : ℂ)
  have hd : B = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) := hB.spectral_theorem
  have hsplit : g.val = (a : ℂ) • (1 : SpinMatrix) + Complex.I • B := by
    rw [show Complex.I • B = g.val - (a : ℂ) • 1 by
      dsimp only [B]
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]]
    abel
  have hz : (a : ℂ) • (1 : SpinMatrix) +
      Complex.I • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) = Matrix.diagonal z := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [z]
    · simp [hij, z]
  refine ⟨U, z, ?_⟩
  calc
    _ = (a : ℂ) • (1 : SpinMatrix) + Complex.I • B := hsplit
    _ = Unitary.conjStarAlgAut ℂ _ U ((a : ℂ) • (1 : SpinMatrix) +
        Complex.I • Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))) := by
      rw [map_add, map_smul, map_smul, map_one, ← hd]
    _ = _ := by rw [hz, Unitary.conjStarAlgAut_apply]

private def pairCharacter (z : Fin 2 → ℂ) (n : ℕ) : ℂ :=
  ∑ k : Fin (n + 1), z 0 ^ k.val * z 1 ^ (n - k.val)

private theorem pairCharacter_succ (z : Fin 2 → ℂ) (n : ℕ) :
    pairCharacter z (n + 1) = z 1 ^ (n + 1) + z 0 * pairCharacter z n := by
  unfold pairCharacter
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Nat.sub_zero, one_mul, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.add_sub_add_right, pow_succ']
  ring

private theorem pairCharacter_recurrence (z : Fin 2 → ℂ) (hz : z 0 * z 1 = 1) (n : ℕ) :
    pairCharacter z (n+2) = (z 0 + z 1) * pairCharacter z (n+1) - pairCharacter z n := by
  have he : z 1 * pairCharacter z (n+1) = z 1^(n+2) + pairCharacter z n := by
    rw [pairCharacter_succ z n, pow_succ' (z 1) (n+1)]
    linear_combination (pairCharacter z n) * hz
  rw [pairCharacter_succ z (n+1), add_mul, he]
  ring

private theorem pairCharacter_even_recurrence (z : Fin 2 → ℂ) (hz : z 0 * z 1 = 1) (j : ℕ) :
    pairCharacter z (2*(j+2)) =
      ((z 0 + z 1)^2 - 2) * pairCharacter z (2*(j+1)) - pairCharacter z (2*j) := by
  rw [show 2*(j+2) = 2*j+2+2 by omega, show 2*(j+1) = 2*j+2 by omega,
    pairCharacter_recurrence z hz (2*j+2), pairCharacter_recurrence z hz (2*j+1)]
  linear_combination pairCharacter_recurrence z hz (2*j)

private theorem orientationCharacter_pairCharacter (z : Fin 2 → ℂ) (hz : z 0 * z 1 = 1)
    {t : ℝ} (ht : (t : ℂ) = (z 0 + z 1)^2 - 1) (j : ℕ) :
    (orientationCharacter j t : ℂ) = pairCharacter z (2*j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [orientationCharacter, pairCharacter]
  | one =>
      simp only [orientationCharacter, mul_one]
      have hzero : pairCharacter z 0 = 1 := by simp [pairCharacter]
      rw [ht, pairCharacter_succ z 1, pairCharacter_succ z 0, hzero]
      linear_combination hz
  | more j ih ih' =>
      rw [orientationCharacter, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, ih', ih, ht, pairCharacter_even_recurrence z hz]
      ring

private theorem orientationCharacter_cover (g : SU2) (j : ℕ) :
    (characterAt j (MovingSpinCover.cover g).val : ℂ) = (action (2*j) g).trace := by
  obtain ⟨U, z, hU⟩ := spin_diagonalize g
  have hz : z 0 * z 1 = 1 := by
    have h := congrArg Matrix.det hU
    have hu := congrArg Matrix.det (Unitary.coe_mul_star_self U)
    rw [Matrix.det_mul, Matrix.det_one] at hu
    change U.val.det * (star U.val).det = 1 at hu
    change g.val.det = _ at h
    rw [show g.val.det = 1 from g.property.2, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Fin.prod_univ_two] at h
    calc
      _ = (U.val.det * (star U.val).det) * (z 0 * z 1) := by rw [hu, one_mul]
      _ = U.val.det * (z 0 * z 1) * (star U.val).det := by ring
      _ = 1 := h.symm
  have htrace : z 0 + z 1 = (2 * (g.val 0 0).re : ℝ) := by
    have h := congrArg Matrix.trace hU
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Fin.sum_univ_two] at h
    change g.val.trace = _ at h
    calc
      _ = g.val.trace := h.symm
      _ = _ := by
        let a := (g.val 0 0).re
        let b := (g.val 0 0).im
        have hf : g.val = quaternionMatrix a b (g.val 0 1).re (g.val 0 1).im := spinForm g
        change _ = ((2*a : ℝ) : ℂ)
        rw [hf]
        apply Complex.ext
        · simp [quaternionMatrix, Matrix.trace, Fin.sum_univ_two]
          ring
        · simp [quaternionMatrix, Matrix.trace, Fin.sum_univ_two]
  have hchar : (characterAt j (MovingSpinCover.cover g).val : ℂ) = pairCharacter z (2*j) :=
    orientationCharacter_pairCharacter z hz (by
      rw [orientation_cover_trace, htrace]
      push_cast
      ring) j
  rw [hchar, MovingSpinOrthogonality.action, hU, symmetricPower_mul, symmetricPower_mul, Matrix.trace_mul_cycle,
    ← symmetricPower_mul, Unitary.coe_star_mul_self, symmetricPower_one, Matrix.one_mul,
    symmetricPower_diagonal, Matrix.trace_diagonal]
  rfl

private theorem spinTrace_gram (j k : ℕ) :
    (∫ g : SU2, (action (2*j) g).trace * star (action (2*k) g).trace ∂haar) =
      if j = k then 1 else 0 := by
  have hInt (i : Weight (2*j)) (l : Weight (2*k)) :
      Integrable (fun g : SU2 => action (2*j) g i i * star (action (2*k) g l l)) haar :=
    (((continuous_action (2*j)).matrix_elem i i).mul
      (((continuous_action (2*k)).matrix_elem l l).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hexpand (g : SU2) :
      (action (2*j) g).trace * star (action (2*k) g).trace =
        ∑ i, ∑ l, action (2*j) g i i * star (action (2*k) g l l) := by
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => hInt i l)]
  simp_rw [integral_finsetSum _ (fun l _ => hInt _ l)]
  by_cases hjk : j = k
  · subst k
    simp only [ite_true, haar_equal, and_self, Finset.sum_ite_eq, Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (2*(j : ℂ)+1) ≠ 0 := by
      exact_mod_cast (show 2*j+1 ≠ 0 by omega)
    push_cast
    exact mul_div_cancel₀ 1 hd
  · rw [ite_eq_right hjk]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro l _
    exact haar_ne hjk i i l l

/-- Exact orthogonality of the central polynomials on the original frame measure. -/
theorem openingOrientation_character_gram {μ : Measure Mat3}
    (hμ : uniformFrames μ) (j k : ℕ) :
    (∫ g, characterAt j g * characterAt k g ∂μ) = if j = k then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, partnerUniformFrames_eq_map hμ, partnerVacancySO3_embedding.integral_map,
    ← MovingSpinCover.map_haar]
  have hm : Continuous (fun g : VacancySO3 =>
      ((characterAt j g.val * characterAt k g.val : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((characterAt_continuous j).mul (characterAt_continuous k)).comp continuous_subtype_val)
  rw [integral_map_of_stronglyMeasurable MovingSpinCover.continuous_cover.measurable hm.stronglyMeasurable]
  have hstar (g : SU2) :
      (characterAt k (MovingSpinCover.cover g).val : ℂ) = star (action (2*k) g).trace := by
    rw [← orientationCharacter_cover g k]
    simp
  simp only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have he :
      (fun g : SU2 => (characterAt j (MovingSpinCover.cover g).val : ℂ) *
        (characterAt k (MovingSpinCover.cover g).val : ℂ)) =
      (fun g : SU2 => (action (2*j) g).trace * star (action (2*k) g).trace) := by
    funext g
    rw [hstar g, orientationCharacter_cover g j]
  rw [he]
  exact spinTrace_gram j k

private theorem orientation_integrable {μ : Measure Mat3}
    (hμ : uniformFrames μ) {f : Mat3 → ℝ} (hf : Continuous f) : Integrable f μ := by
  rw [partnerUniformFrames_eq_map hμ]
  exact (integrable_map_measure hf.aestronglyMeasurable
    partnerVacancySO3_embedding.measurable.aemeasurable).mpr
    ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem orientation_degree_mono {m n : ℕ} (h : m ≤ n) : Driven.degree m ≤ Driven.degree n := by
  apply Submodule.span_mono
  rintro f ⟨k, hk, i, j, rfl⟩
  exact ⟨k, hk.trans h, i, j, rfl⟩

private theorem orientation_degree_one : (1 : Mat3 → ℂ) ∈ Driven.degree 0 :=
  Submodule.subset_span ⟨0, le_rfl, Fin.elim0, Fin.elim0, by ext g; simp⟩

private theorem orientation_entry_degree (i j : Axis) :
    (fun g : Mat3 => (g i j : ℂ)) ∈ Driven.degree 1 :=
  Submodule.subset_span ⟨1, le_rfl, fun _ => i, fun _ => j, by ext g; simp⟩

private theorem orientation_degree_mul {m n : ℕ} {f g : Mat3 → ℂ}
    (hf : f ∈ Driven.degree m) (hg : g ∈ Driven.degree n) : f * g ∈ Driven.degree (m+n) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
      obtain ⟨k, hk, i, j, rfl⟩ := hf
      obtain ⟨l, hl, u, v, rfl⟩ := hg
      refine Submodule.subset_span ⟨k+l, Nat.add_le_add hk hl,
        Fin.addCases i u, Fin.addCases j v, ?_⟩
      ext A
      simp [Fin.prod_univ_add]
  | zero_left g hg => simp
  | zero_right f hf => simp
  | add_left f₁ f₂ g _ _ _ h₁ h₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ h₁ h₂
  | add_right f g₁ g₂ _ _ _ h₁ h₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  | smul_left c f g _ _ h =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c h
  | smul_right c f g _ _ h =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c h

private theorem orientation_trace_degree :
    (fun g : Mat3 => (g.trace : ℂ)) ∈ Driven.degree 1 := by
  have h := (Driven.degree 1).sum_mem (t := Finset.univ) (fun i _ => orientation_entry_degree i i)
  convert h using 1
  funext g
  simp only [Finset.sum_apply, Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]

private theorem orientation_character_degree (j : ℕ) :
    (fun g : Mat3 => (characterAt j g : ℂ)) ∈ Driven.degree j := by
  induction j using Nat.twoStepInduction with
  | zero => exact orientation_degree_one
  | one => exact orientation_trace_degree
  | more j ih ih' =>
      have hT : ((fun g : Mat3 => (g.trace : ℂ)) - 1) ∈ Driven.degree 1 :=
        Submodule.sub_mem _ orientation_trace_degree (orientation_degree_mono (by omega) orientation_degree_one)
      have hm := orientation_degree_mul ih' hT
      have hj : j ≤ j+1+1 := by omega
      have hs := Submodule.sub_mem _ hm (orientation_degree_mono hj ih)
      convert hs using 1
      funext g
      simp only [characterAt, orientationCharacter, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, mul_comm]

private def orientationWeight (α : ℝ) (j : ℕ) : ℝ := Real.sin (((j : ℝ) + 1/2) * α)

private def orientationSum (α : ℝ) (n : ℕ) (g : Mat3) : ℝ :=
  ∑ j ∈ Finset.range (n+1), orientationWeight α j * characterAt j g

private def orientationNormSq (α : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), orientationWeight α j ^ 2

private theorem orientationSum_continuous (α : ℝ) (n : ℕ) : Continuous (orientationSum α n) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (characterAt_continuous j)

private theorem orientationWeight_zero_one (α : ℝ) :
    orientationWeight α 1 = (1 + 2 * Real.cos α) * orientationWeight α 0 := by
  rcases (show (1 + (1/2 : ℝ)) * α = (α/2) + α by ring) with h
  simp only [orientationWeight, Nat.cast_one, Nat.cast_zero, zero_add, h]
  rw [show (1/2 : ℝ) * α = α/2 by ring]
  have hs : Real.sin (α/2 - α) = -Real.sin (α/2) := by
    rw [show α/2-α = -(α/2) by ring, Real.sin_neg]
  rw [Real.sin_sub] at hs
  rw [Real.sin_add]
  linarith

private theorem orientationWeight_recurrence (α : ℝ) (j : ℕ) :
    orientationWeight α (j+2) + orientationWeight α j =
      (2 * Real.cos α) * orientationWeight α (j+1) := by
  let x := (((j : ℝ) + 1) + 1/2) * α
  have h₁ : orientationWeight α (j+2) = Real.sin (x+α) := by
    unfold orientationWeight
    push_cast
    congr 1
    dsimp [x]
    ring
  have h₂ : orientationWeight α j = Real.sin (x-α) := by
    unfold orientationWeight
    congr 1
    dsimp [x]
    ring
  have h₃ : orientationWeight α (j+1) = Real.sin x := by simp [orientationWeight, x]
  rw [h₁, h₂, h₃, Real.sin_add, Real.sin_sub]
  ring

private theorem orientationSum_recurrence (α : ℝ) (n : ℕ) (g : Mat3) :
    (g.trace - (1 + 2 * Real.cos α)) * orientationSum α n g =
      orientationWeight α n * characterAt (n+1) g -
        orientationWeight α (n+1) * characterAt n g := by
  induction n with
  | zero =>
      simp only [orientationSum, zero_add, Finset.sum_range_one, characterAt, orientationCharacter,
        mul_one, orientationWeight_zero_one]
      ring
  | succ n ih =>
      rw [show orientationSum α (n+1) g = orientationSum α n g +
        orientationWeight α (n+1) * characterAt (n+1) g from Finset.sum_range_succ _ _,
        mul_add, ih]
      have hc : characterAt (n+2) g =
          (g.trace - 1) * characterAt (n+1) g - characterAt n g := rfl
      rw [hc]
      linear_combination (characterAt (n+1) g) * (orientationWeight_recurrence α n)

private theorem orientationSum_pairing {μ : Measure Mat3} (hμ : uniformFrames μ)
    (α : ℝ) (n k : ℕ) :
    (∫ g, orientationSum α n g * characterAt k g ∂μ) =
      if k ≤ n then orientationWeight α k else 0 := by
  simp_rw [orientationSum, Finset.sum_mul, mul_assoc]
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      Integrable (fun g => orientationWeight α j * (characterAt j g * characterAt k g)) μ :=
    orientation_integrable hμ (continuous_const.mul ((characterAt_continuous j).mul (characterAt_continuous k)))
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, openingOrientation_character_gram hμ]
  simp [mul_ite]

private theorem orientationSum_norm {μ : Measure Mat3} (hμ : uniformFrames μ) (α : ℝ) (n : ℕ) :
    (∫ g, orientationSum α n g ^ 2 ∂μ) = orientationNormSq α n := by
  have h (g : Mat3) : orientationSum α n g ^ 2 =
      ∑ j ∈ Finset.range (n+1), orientationWeight α j *
        (orientationSum α n g * characterAt j g) := by
    rw [pow_two]
    conv_lhs => rw (occs := .pos [2]) [orientationSum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      Integrable (fun g => orientationWeight α j * (orientationSum α n g * characterAt j g)) μ :=
    orientation_integrable hμ (continuous_const.mul ((orientationSum_continuous α n).mul (characterAt_continuous j)))
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, orientationSum_pairing hμ α n, orientationNormSq]
  exact Finset.sum_congr rfl fun j hj => by
    rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), pow_two]

private def orientationFrequency (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 3/2)

private theorem orientationWeight_end (n : ℕ) :
    orientationWeight (orientationFrequency n) (n+1) = 0 := by
  have hn : (n : ℝ) + 3/2 ≠ 0 := by positivity
  unfold orientationWeight orientationFrequency
  rw [show (((n+1 : ℕ) : ℝ) + 1/2) = (n : ℝ) + 3/2 by push_cast; ring]
  rw [show ((n : ℝ) + 3/2) * (Real.pi / ((n : ℝ) + 3/2)) = Real.pi by field_simp, Real.sin_pi]

private theorem orientationNormSq_pos (n : ℕ) : 0 < orientationNormSq (orientationFrequency n) n := by
  have hπ : 0 < orientationFrequency n := by unfold orientationFrequency; positivity
  have hπ' : orientationFrequency n ≤ Real.pi := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold orientationFrequency
    exact div_le_self Real.pi_pos.le (by linarith only [hn])
  have hz : 0 < (orientationFrequency n) / 2 := by positivity
  have hz' : (orientationFrequency n) / 2 < Real.pi := by linarith [Real.pi_pos]
  have hw : 0 < orientationWeight (orientationFrequency n) 0 := by
    simpa [orientationWeight, div_eq_mul_inv, mul_comm] using Real.sin_pos_of_pos_of_lt_pi hz hz'
  exact (pow_pos hw 2).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

private def normalizedOrientation (n : ℕ) (g : Mat3) : ℝ :=
  (Real.sqrt (orientationNormSq (orientationFrequency n) n))⁻¹ *
    orientationSum (orientationFrequency n) n g

private theorem normalizedOrientation_continuous (n : ℕ) : Continuous (normalizedOrientation n) :=
  continuous_const.mul (orientationSum_continuous _ _)

private theorem orientationSum_energy {μ : Measure Mat3} (hμ : uniformFrames μ) (n : ℕ) :
    (∫ g, (3 - g.trace) * orientationSum (orientationFrequency n) n g ^ 2 ∂μ) =
      2 * (1 - Real.cos (orientationFrequency n)) * orientationNormSq (orientationFrequency n) n := by
  let α := orientationFrequency n
  have h (g : Mat3) : (3 - g.trace) * orientationSum α n g ^ 2 =
      (2 * (1 - Real.cos α)) * orientationSum α n g ^ 2 -
        orientationWeight α n * (orientationSum α n g * characterAt (n+1) g) := by
    have hs := orientationSum_recurrence α n g
    have hzero : orientationWeight α (n+1) = 0 := orientationWeight_end n
    rw [hzero, zero_mul, sub_zero] at hs
    linear_combination - orientationSum α n g * hs
  change (∫ g, (3 - g.trace) * orientationSum α n g ^ 2 ∂μ) =
    2 * (1 - Real.cos α) * orientationNormSq α n
  simp_rw [h]
  rw [integral_sub, integral_const_mul, integral_const_mul, orientationSum_norm hμ,
    orientationSum_pairing hμ, ite_eq_right (Nat.not_succ_le_self n), mul_zero, sub_zero]
  · exact orientation_integrable hμ (continuous_const.mul ((orientationSum_continuous α n).pow 2))
  · exact orientation_integrable hμ (continuous_const.mul
      ((orientationSum_continuous α n).mul (characterAt_continuous (n+1))))

private theorem normalizedOrientation_norm {μ : Measure Mat3} (hμ : uniformFrames μ) (n : ℕ) :
    (∫ g, normalizedOrientation n g ^ 2 ∂μ) = 1 := by
  simp_rw [normalizedOrientation, mul_pow, integral_const_mul, orientationSum_norm hμ]
  rw [inv_pow, Real.sq_sqrt (orientationNormSq_pos n).le, inv_mul_cancel₀ (orientationNormSq_pos n).ne']

private theorem normalizedOrientation_energy {μ : Measure Mat3} (hμ : uniformFrames μ) (n : ℕ) :
    (∫ g, (3 - g.trace) * normalizedOrientation n g ^ 2 ∂μ) =
      2 * (1 - Real.cos (orientationFrequency n)) := by
  have he (g : Mat3) :
      (3 - g.trace) * normalizedOrientation n g ^ 2 =
        (Real.sqrt (orientationNormSq (orientationFrequency n) n))⁻¹ ^ 2 *
          ((3 - g.trace) * orientationSum (orientationFrequency n) n g ^ 2) := by
    unfold normalizedOrientation
    ring
  simp_rw [he, integral_const_mul, orientationSum_energy hμ]
  rw [inv_pow, Real.sq_sqrt (orientationNormSq_pos n).le, mul_left_comm,
    inv_mul_cancel₀ (orientationNormSq_pos n).ne', mul_one]

private theorem frame_angle_sq_le_trace_gap {g : Mat3} (hg : spinFrame g) :
    angle g ^ 2 ≤ (Real.pi ^ 2 / 4) * (3 - g.trace) := by
  let R : VacancySO3 := ⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr hg.1, hg.2⟩⟩
  obtain ⟨q, hq⟩ := MovingSpinCover.cover_surjective R
  have hval : (MovingSpinCover.cover q).val = g := congrArg Subtype.val hq
  have ht : g.trace ∈ Set.Icc (-1 : ℝ) 3 := hval ▸ orientation_cover_trace_range q
  have hc : Real.cos (angle g) = (g.trace - 1)/2 :=
    Real.cos_arccos (by linarith [ht.1]) (by linarith [ht.2])
  have hp : 0 < Real.pi ^ 2 := by positivity
  have ha : |angle g| ≤ Real.pi := by
    have ha₀ : 0 ≤ angle g := Real.arccos_nonneg _
    rw [abs_of_nonneg ha₀]
    exact Real.arccos_le_pi _
  have hcos := Real.cos_le_one_sub_mul_cos_sq ha
  rw [hc] at hcos
  have hgap : 2 / Real.pi ^ 2 * angle g ^ 2 ≤ (3 - g.trace) / 2 := by linarith
  calc
    _ = (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2 * angle g ^ 2) := by field_simp
    _ ≤ (Real.pi ^ 2 / 2) * ((3 - g.trace) / 2) := mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = _ := by ring

/-- The central real opening kernel of spin cutoff `Jp s`. -/
def openingOrientationKernel (s : IdleLaw.Setting) : Mat3 → ℝ :=
  normalizedOrientation (Jp s)

theorem openingOrientationKernel_central (s : IdleLaw.Setting) (g h : Mat3) :
    openingOrientationKernel s (g*h) = openingOrientationKernel s (h*g) := by
  unfold openingOrientationKernel normalizedOrientation orientationSum
  simp_rw [characterAt, Matrix.trace_mul_comm g h]

theorem openingOrientationKernel_spectrum (s : IdleLaw.Setting) :
    (fun g => (openingOrientationKernel s g : ℂ)) ∈ Driven.degree (Jp s) := by
  have hsum : (fun g : Mat3 => (orientationSum (orientationFrequency (Jp s)) (Jp s) g : ℂ)) ∈
      Driven.degree (Jp s) := by
    have h (j : ℕ) (hj : j ∈ Finset.range (Jp s+1)) :
        ((orientationWeight (orientationFrequency (Jp s)) j : ℂ) •
          (fun g : Mat3 => (characterAt j g : ℂ))) ∈ Driven.degree (Jp s) :=
      Submodule.smul_mem _ _ (orientation_degree_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (orientation_character_degree j))
    convert (Driven.degree (Jp s)).sum_mem h using 1
    funext g
    simp only [orientationSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul]
  convert (Driven.degree (Jp s)).smul_mem
      (↑((Real.sqrt (orientationNormSq (orientationFrequency (Jp s)) (Jp s)))⁻¹) : ℂ) hsum using 1
  funext g
  simp only [openingOrientationKernel, normalizedOrientation, Complex.ofReal_mul,
    Pi.smul_apply, smul_eq_mul]

theorem openingOrientationKernel_norm {μ : Measure Mat3} (hμ : uniformFrames μ) (s : IdleLaw.Setting) :
    (∫ g, openingOrientationKernel s g ^ 2 ∂μ) = 1 :=
  normalizedOrientation_norm hμ (Jp s)

theorem openingOrientationKernel_resolution {μ : Measure Mat3} (hμ : uniformFrames μ)
    (s : IdleLaw.Setting) :
    (∫ g, angle g ^ 2 * openingOrientationKernel s g ^ 2 ∂μ) ≤
      (Real.pi ^ 4 / 4) / (Jp s : ℝ) ^ 2 := by
  let n := Jp s
  have hJn : 0 < n := Nat.ceil_pos.mpr (by unfold r; positivity)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hJn
  have hcont : Continuous angle :=
    Real.continuous_arccos.comp ((continuous_id.matrix_trace.sub continuous_const).div_const 2)
  have hK := normalizedOrientation_continuous n
  have hT : Continuous (fun g : Mat3 => 3 - g.trace) :=
    continuous_const.sub continuous_id.matrix_trace
  have hbound (g : Mat3) (hg : spinFrame g) :
      angle g ^ 2 * normalizedOrientation n g ^ 2 ≤
        (Real.pi ^ 2 / 4) * ((3 - g.trace) * normalizedOrientation n g ^ 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (frame_angle_sq_le_trace_gap hg) (sq_nonneg _)
  have hα : orientationFrequency n ≤ Real.pi / (n : ℝ) :=
    div_le_div_of_nonneg_left Real.pi_pos.le hn (by linarith)
  have hα₀ : 0 ≤ orientationFrequency n := by unfold orientationFrequency; positivity
  have hcos : 2 * (1 - Real.cos (orientationFrequency n)) ≤ orientationFrequency n ^ 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := orientationFrequency n)]
  change (∫ g, angle g ^ 2 * normalizedOrientation n g ^ 2 ∂μ) ≤
    (Real.pi^4 / 4) / (n : ℝ)^2
  calc
    _ ≤ ∫ g, (Real.pi ^ 2 / 4) * ((3 - g.trace) * normalizedOrientation n g ^ 2) ∂μ :=
      integral_mono_ae (orientation_integrable hμ ((hcont.pow 2).mul (hK.pow 2)))
        (orientation_integrable hμ (continuous_const.mul (hT.mul (hK.pow 2))))
        (hμ.2.1.mono hbound)
    _ = (Real.pi ^ 2 / 4) * (2 * (1 - Real.cos (orientationFrequency n))) := by
      rw [integral_const_mul, normalizedOrientation_energy hμ]
    _ ≤ (Real.pi ^ 2 / 4) * orientationFrequency n ^ 2 :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ ≤ (Real.pi ^ 2 / 4) * (Real.pi / (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₀ hα 2) (by positivity)
    _ = _ := by ring

end QG.Scalar.Microscopic
