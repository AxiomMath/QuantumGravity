import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearSymbol

/-! Identification of the flat Ward symbols with the signed plane-wave tree. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

def momentumCovector (p : Four) (i : Index) : ℂ := minkowski p (unit4 i)

theorem momentumCovector_eq (p : Four) (i : Index) :
    momentumCovector p i = wardSign i * (at4 p i : ℂ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [momentumCovector, wardSign, minkowski, at4, unit4]
  · simp [momentumCovector, wardSign, minkowski, at4, unit4, axis, PiLp.inner_apply, PiLp.single_apply]

theorem wardDot_momentumCovector (p : Four) (b : Index → ℂ) :
    wardDot (momentumCovector p) b = ∑ i, (at4 p i : ℂ) * b i := by
  unfold wardDot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentumCovector_eq, ← mul_assoc (wardSign i), wardSign_square, one_mul]

theorem waveSquare_momentumCovector (p : Four) :
    waveSquare (momentumCovector p) = minkowski p p := by
  have he (i : Index) :
      wardSign i * momentumCovector p i * momentumCovector p i =
        wardSign i * (at4 p i : ℂ) * (at4 p i : ℂ) := by
    rw [momentumCovector_eq]
    calc
      _ = (wardSign i * wardSign i) * wardSign i * (at4 p i : ℂ) * (at4 p i : ℂ) := by ring
      _ = _ := by simp
  have hm : minkowski p p = -p.1 * p.1 + ∑ i, p.2 i * p.2 i := by
    simp only [minkowski, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, star_trivial]
  have hz : wardSign 0 * (at4 p 0 : ℂ) * (at4 p 0 : ℂ) = -(p.1 : ℂ) * p.1 := by
    simp [wardSign, at4]
  have hs (i : Axis) :
      wardSign i.succ * (at4 p i.succ : ℂ) * (at4 p i.succ : ℂ) =
        (p.2 i : ℂ) * p.2 i := by
    simp [wardSign, at4]
  simp only [waveSquare, he, Fin.sum_univ_succ, hz, hs, hm, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]

theorem waveSquare_I (p : Index → ℂ) :
    waveSquare (fun i => Complex.I * p i) = -waveSquare p := by
  simp only [waveSquare, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (Complex.I * Complex.I) * (wardSign i * p i * p i) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_one_mul]

theorem derivativeMultiplier_momentumCovector {ι : Type} (k : ι → Four) (A : Finset ι) :
    derivativeMultiplier k A = fun i => Complex.I * momentumCovector (∑ j ∈ A, k j) i := rfl

theorem waveSquare_derivativeMultiplier {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι → Four) (A : Finset ι) :
    waveSquare (derivativeMultiplier k A) = -(squareMass k A : ℂ) := by
  rw [derivativeMultiplier_momentumCovector, waveSquare_I, waveSquare_momentumCovector, squareMass]

theorem flatGauge_multiplier_singleton {ι : Type} (k : ι → Four) (a : ι) (b : Index → ℂ) :
    flatGauge (momentumCovector (k a)) b =
      flatGauge (derivativeMultiplier k {a}) (fun i => -Complex.I * b i) := by
  ext i j
  simp only [flatGauge, Matrix.of_apply, derivativeMultiplier, Finset.sum_singleton, momentumCovector]
  have h : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc
    _ = (Complex.I * (-Complex.I)) *
        ((minkowski (k a) (unit4 i) : ℂ) * b j + b i * (minkowski (k a) (unit4 j) : ℂ)) := by
      rw [h, one_mul]
    _ = _ := by ring

theorem flatDivergence_multiplier_singleton {ι : Type} (k : ι → Four) (a : ι) (H : CTensor)
    (j : Index) :
    flatDivergence (derivativeMultiplier k {a}) H j =
      Complex.I * ∑ i, (at4 (k a) i : ℂ) * H i j := by
  simp only [flatDivergence, derivativeMultiplier_momentumCovector, Finset.sum_singleton,
    momentumCovector_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (wardSign i * wardSign i) * (Complex.I * ((at4 (k a) i : ℂ) * H i j)) := by ring
    _ = _ := by simp

theorem flatDivergence_momentumCovector (p : Four) (H : CTensor) (j : Index) :
    flatDivergence (momentumCovector p) H j = ∑ i, (at4 p i : ℂ) * H i j := by
  unfold flatDivergence
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentumCovector_eq, ← mul_assoc (wardSign i), wardSign_square, one_mul]

theorem momentumGauge_screen (p : Four) (b : Index → ℂ) (hn : minkowski p p = 0)
    (hb : (∑ i, (at4 p i : ℂ) * b i) = 0) :
    let H := flatGauge (momentumCovector p) b
    (∀ i j, H i j = H j i) ∧ flatTrace H = 0 ∧
      ∀ j, (∑ i, (at4 p i : ℂ) * H i j) = 0 := by
  have hq : waveSquare (momentumCovector p) = 0 := by rw [waveSquare_momentumCovector, hn, Complex.ofReal_zero]
  have hd : wardDot (momentumCovector p) b = 0 := by rwa [wardDot_momentumCovector]
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · simp only [flatGauge, Matrix.of_apply]
    ring
  · rw [flatTrace_gauge, hd, mul_zero]
  · rw [← flatDivergence_momentumCovector, flatDivergence_gauge, hq, hd, zero_mul, mul_zero, add_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem jetEulerAt_singleton_symbol (c : Constants) (k : ι → Four)
    (u : Finset ι → Mode) (hu : u ∅ = 0) (a : ι)
    (hs : ∀ i j, (u {a}).1 i j = (u {a}).1 j i) :
    jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u {a} = linearEulerSymbol (derivativeMultiplier k {a}) (u {a}) := by
  have hv₀ : 0 < c.vertex :=
    Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity) c.quantum)
  have hv : (c.vertex : ℂ) ≠ 0 := by exact_mod_cast hv₀.ne'
  have h0 (i : Index) : derivativeMultiplier k ∅ i = 0 := by simp [derivativeMultiplier, minkowski]
  rw [jetEulerAt_flat_singleton _ _ _ h0 u hu a hs]
  simp only [linearEulerSymbol, linearRicciSymbol_smul, flatTraceReverse_smul, flatRaise_smul, smul_smul]
  have hc : (-((c.vertex : ℂ)) * (2 / (c.vertex : ℂ) ^ 2)) * (c.vertex : ℂ) = -2 := by
    field_simp [hv]
  rw [hc]

theorem seedEuler_null (c : Constants) (k : ι → Four) (u : ι → Mode) (a : ι)
    (hn : minkowski (k a) (k a) = 0)
    (hs : ∀ i j, (u a).1 i j = (u a).1 j i)
    (ht : flatTrace (u a).1 = 0)
    (htr : ∀ j, (∑ i, (at4 (k a) i : ℂ) * (u a).1 i j) = 0) :
    jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) (jetSeed u) {a} = 0 := by
  rw [jetEulerAt_singleton_symbol c k (jetSeed u) (by simp [jetSeed]) a (by simpa [jetSeed] using hs)]
  have hp : waveSquare (derivativeMultiplier k {a}) = 0 := by
    rw [waveSquare_derivativeMultiplier]
    simp [squareMass, hn]
  have hd : ∀ j, flatDivergence (derivativeMultiplier k {a}) (u a).1 j = 0 := by
    intro j
    rw [flatDivergence_multiplier_singleton, htr, mul_zero]
  have he : jetSeed u {a} = u a := by simp [jetSeed]
  rw [he]
  exact linearEulerSymbol_null (derivativeMultiplier k {a}) (u a) hp ht hd

theorem seedEuler_pureGauge (c : Constants) (k : ι → Four) (u : ι → Mode) (a : ι)
    (b : Index → ℂ) (hu : u a = (flatGauge (momentumCovector (k a)) b, 0)) :
    jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) (jetSeed u) {a} = 0 := by
  have hs (i j : Index) : (u a).1 i j = (u a).1 j i := by
    rw [hu]
    simp only [flatGauge, Matrix.of_apply]
    ring
  rw [jetEulerAt_singleton_symbol c k (jetSeed u) (by simp [jetSeed]) a (by simpa [jetSeed] using hs)]
  have he : jetSeed u {a} = u a := by simp [jetSeed]
  rw [he, hu, flatGauge_multiplier_singleton, linearEulerSymbol_gauge]

theorem linearEulerSymbol_pairWeight (k : ι → Four) (A : Finset ι) (J : Mode)
    (hn : squareMass k A ≠ 0) (hJ : ∀ j, (∑ i, derivativeMultiplier k A i * J.1 i j) = 0) :
    linearEulerSymbol (derivativeMultiplier k A) (jetDeDonder (2 : ℂ)⁻¹
      ((squareMass k A)⁻¹ : ℝ) J) = -J := by
  have hn' : (squareMass k A : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : waveSquare (derivativeMultiplier k A) ≠ 0 := by
    rwa [waveSquare_derivativeMultiplier, neg_ne_zero]
  have hw : (((squareMass k A)⁻¹ : ℝ) : ℂ) = -(waveSquare (derivativeMultiplier k A))⁻¹ := by
    rw [Complex.ofReal_inv, waveSquare_derivativeMultiplier, inv_neg, neg_neg]
  rw [hw, linearEulerSymbol_deDonder_inverse _ _ hp hJ]

end QG.Scalar.Scattering
