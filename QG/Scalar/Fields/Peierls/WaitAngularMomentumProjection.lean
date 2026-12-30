import QG.Scalar.Fields.Peierls.PeierlsBoundaryForm

/-! The angular York decomposition of a symmetric trace-free momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry
open private trace_longitudinalSpectrum from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm

private def unitFrequency (k : Space3) (i : Axis) : ℂ := ((k i / ‖k‖ : ℝ) : ℂ)

private theorem unitFrequency_bound (k : Space3) (i : Axis) : ‖unitFrequency k i‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk, unitFrequency]
  · simpa only [unitFrequency, Complex.norm_real, norm_div, Real.norm_of_nonneg (norm_nonneg k)]
      using (div_le_one (norm_pos_iff.mpr hk)).mpr (PiLp.norm_apply_le k i)

private theorem unitFrequency_sq {k : Space3} (hk : k ≠ 0) : ∑ i, unitFrequency k i ^ 2 = 1 := by
  have h : ∑ i, (k i / ‖k‖ : ℝ) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div]
    have hn : (∑ i : Axis, (k i)^2) = ‖k‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hn, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
  unfold unitFrequency
  exact_mod_cast h

private theorem unitFrequency_neg (k : Space3) (i : Axis) :
    conj (unitFrequency (-k) i) = -unitFrequency k i := by
  simp [unitFrequency, PiLp.neg_apply, neg_div]

private def normalizedMomentumDivergence (p : Amp) (k : Space3) (j : Axis) : ℂ :=
  ∑ i, unitFrequency k i * p k (tt i j)

private def normalizedLongitudinalVector (p : Amp) (k : Space3) (j : Axis) : ℂ :=
  normalizedMomentumDivergence p k j - unitFrequency k j / 4 *
    ∑ l, unitFrequency k l * normalizedMomentumDivergence p k l

private def normalizedLongitudinalMomentum (p : Amp) (k : Space3) (i j : Axis) : ℂ :=
  let Y := normalizedLongitudinalVector p k
  unitFrequency k i * Y j + unitFrequency k j * Y i -
    (2 / 3 : ℂ) * kr i j * ∑ l, unitFrequency k l * Y l

/-- Remove the longitudinal tensor slot and preserve the scalar momentum. -/
def transverseMomentum (p : Amp) : Amp := fun k =>
  Sum.elim (fun ij => p k (tt ij.1 ij.2) - normalizedLongitudinalMomentum p k ij.1 ij.2)
    (fun _ => p k sc)

/-- The exact longitudinal potential in the angular Fourier convention.
The factors at zero frequency are defined by totalized division. -/
def angularMomentumPotential (p : Amp) (j : Axis) (k : Space3) : ℂ :=
  -Complex.I * normalizedLongitudinalVector p k j / (‖k‖ : ℂ)

private theorem normalizedLongitudinal_eq {p : Amp} {k : Space3} (i j : Axis) :
    normalizedLongitudinalMomentum p k i j =
      boundaryLongitudinalSpectrum (angularMomentumPotential p) k i j := by
  let B := normalizedLongitudinalVector p k
  have hterm (l r : Axis) : (k l : ℂ) * angularMomentumPotential p r k =
      -Complex.I * (unitFrequency k l * B r) := by
    simp only [angularMomentumPotential, unitFrequency, Complex.ofReal_div, B]
    ring
  change unitFrequency k i * B j + unitFrequency k j * B i -
      (2 / 3 : ℂ) * kr i j * (∑ l, unitFrequency k l * B l) = _
  simp only [boundaryLongitudinalSpectrum, hterm, ← Finset.mul_sum]
  have hI : Complex.I * -Complex.I = 1 := by simp
  calc
    _ = (Complex.I * -Complex.I) * (unitFrequency k i * B j + unitFrequency k j * B i -
      (2 / 3 : ℂ) * kr i j * (∑ l, unitFrequency k l * B l)) := by rw [hI, one_mul]
    _ = _ := by ring

private theorem normalizedLongitudinal_symmetric (p : Amp) (k : Space3) (i j : Axis) :
    normalizedLongitudinalMomentum p k i j = normalizedLongitudinalMomentum p k j i := by
  unfold normalizedLongitudinalMomentum
  rw [show kr i j = kr j i by by_cases h : i = j <;> simp [kr, h, Ne.symm]]
  ring

private theorem normalizedLongitudinal_divergence {p : Amp} {k : Space3} (hk : k ≠ 0)
    (j : Axis) :
    (∑ i, unitFrequency k i * normalizedLongitudinalMomentum p k i j) =
      normalizedMomentumDivergence p k j := by
  let n := unitFrequency k
  let m := normalizedMomentumDivergence p k
  let Y := normalizedLongitudinalVector p k
  let S := ∑ l, n l * m l
  have hunit : ∑ i, n i ^ 2 = 1 := unitFrequency_sq hk
  have hδ : ∑ i, n i * (kr i j : ℂ) = n j := by
    simp [kr, apply_ite Complex.ofReal, mul_ite]
  have hDot : ∑ l, n l * Y l = (3 / 4 : ℂ) * S := by
    have he (l : Axis) : n l * Y l = n l * m l - n l ^ 2 * (S / 4) := by
      change n l * (m l - n l / 4 * S) = _
      ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, hunit]
    change S - 1 * (S / 4) = _
    ring
  have he (i : Axis) : n i * normalizedLongitudinalMomentum p k i j =
      n i ^ 2 * Y j + (n i * Y i) * n j -
      (n i * (kr i j : ℂ)) * ((2 / 3 : ℂ) * (∑ l, n l * Y l)) := by
    change n i * (n i * Y j + n j * Y i - (2 / 3 : ℂ) * kr i j * (∑ l, n l * Y l)) = _
    ring
  change (∑ i, n i * normalizedLongitudinalMomentum p k i j) = m j
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hδ, hunit, hDot]
  change 1 * (m j - n j / 4 * S) + ((3 / 4 : ℂ) * S) * n j -
    n j * ((2 / 3 : ℂ) * ((3 / 4 : ℂ) * S)) = m j
  ring

/-- The transverse part is screened at nonzero angular frequency. -/
theorem transverseMomentum_screen {p : Amp} {k : Space3} (hk : k ≠ 0)
    (hs : ∀ i j, p k (tt i j) = p k (tt j i)) (ht : ∑ i, p k (tt i i) = 0) :
    Screen k (transverseMomentum p k) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    change p k (tt i j) - _ = p k (tt j i) - _
    rw [hs i j, normalizedLongitudinal_symmetric]
  · change (∑ i, (p k (tt i i) - normalizedLongitudinalMomentum p k i i)) = 0
    simp only [Finset.sum_sub_distrib, ht, normalizedLongitudinal_eq,
      trace_longitudinalSpectrum, sub_zero]
  · intro j
    have hz : (∑ i, unitFrequency k i * transverseMomentum p k (tt i j)) = 0 := by
      change (∑ i, unitFrequency k i * (p k (tt i j) - normalizedLongitudinalMomentum p k i j)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib, normalizedLongitudinal_divergence hk, normalizedMomentumDivergence,
        sub_self]
    have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have he (i : Axis) : (k i : ℂ) = (‖k‖ : ℂ) * unitFrequency k i := by
      rw [unitFrequency, Complex.ofReal_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]
    simp only [he, mul_assoc, ← Finset.mul_sum, hz, mul_zero]

/-- The exact full momentum is recovered from its screened part and the
longitudinal potential, with the canonical tensor scaling. -/
theorem transverseMomentum_decomposition (c : Constants) {p : Amp} {k : Space3} :
    p k = boundaryADMMomentumSpectrum c
      (fun k => Sum.elim (fun ij => (c.kappa : ℂ) * transverseMomentum p k (tt ij.1 ij.2))
        (fun _ => p k sc)) (angularMomentumPotential p) k := by
  have hκ : (c.kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos c).ne'
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · change p k (tt i j) = (c.kappa : ℂ)⁻¹ * ((c.kappa : ℂ) *
      (p k (tt i j) - normalizedLongitudinalMomentum p k i j)) +
      boundaryLongitudinalSpectrum (angularMomentumPotential p) k i j
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul, ← normalizedLongitudinal_eq, sub_add_cancel]
  · rfl

private theorem unitFrequency_memLp_top (i : Axis) : MemLp (fun k => unitFrequency k i) ∞ volume := by
  apply memLp_top_of_bound _ 1 (.of_forall fun k => unitFrequency_bound k i)
  have hCoord : Measurable fun k : Space3 => k i := (PiLp.continuous_apply 2 _ i).measurable
  exact (Complex.continuous_ofReal.measurable.comp (hCoord.div measurable_norm)).aestronglyMeasurable

/-- The projection is bounded entrywise in any shared scalar L² weight.
The singular longitudinal potential itself is absent from this estimate. -/
theorem transverseMomentum_weight_memLp {p : Amp} {w : Space3 → ℝ}
    (hp : ∀ a, MemLp (fun k => w k • p k a) 2 volume) (a : Component) :
    MemLp (fun k => w k • transverseMomentum p k a) 2 volume := by
  have hMul {f : Space3 → ℂ} (hf : MemLp (fun k => w k • f k) 2 volume) (i : Axis) :
      MemLp (fun k => w k • (unitFrequency k i * f k)) 2 volume := by
    have h : MemLp (fun k => unitFrequency k i * (w k • f k)) 2 volume :=
      (unitFrequency_memLp_top i).fun_mul hf
    exact h.ae_eq (.of_forall fun k => mul_smul_comm (w k) (unitFrequency k i) (f k))
  have hdiv (j : Axis) : MemLp (fun k => w k • normalizedMomentumDivergence p k j) 2 volume := by
    simpa only [normalizedMomentumDivergence, Finset.smul_sum] using
      (memLp_finsetSum Finset.univ fun i _ => hMul (hp (tt i j)) i)
  have hDot : MemLp (fun k => w k • (∑ l, unitFrequency k l * normalizedMomentumDivergence p k l)) 2 volume := by
    simpa only [Finset.smul_sum] using (memLp_finsetSum Finset.univ fun l _ => hMul (hdiv l) l)
  have hvec (j : Axis) : MemLp (fun k => w k • normalizedLongitudinalVector p k j) 2 volume := by
    have he (k : Space3) : w k • normalizedLongitudinalVector p k j =
        w k • normalizedMomentumDivergence p k j - (1 / 4 : ℂ) *
          (w k • (unitFrequency k j * ∑ l, unitFrequency k l * normalizedMomentumDivergence p k l)) := by
      simp only [normalizedLongitudinalVector, Complex.real_smul]
      ring
    simpa only [he, Pi.sub_def] using (hdiv j).sub ((hMul hDot j).const_mul (1 / 4 : ℂ))
  rcases a with ⟨i,j⟩ | ⟨⟩
  · have hs : MemLp (fun k => w k • (∑ l, unitFrequency k l * normalizedLongitudinalVector p k l)) 2 volume := by
      simpa only [Finset.smul_sum] using (memLp_finsetSum Finset.univ fun l _ => hMul (hvec l) l)
    have hlong : MemLp (fun k => w k • normalizedLongitudinalMomentum p k i j) 2 volume := by
      apply (((hMul (hvec j) i).add (hMul (hvec i) j)).sub
        (hs.const_mul ((2 / 3 : ℂ) * kr i j))).ae_eq
      apply Eventually.of_forall
      intro k
      simp only [Pi.add_apply, Pi.sub_apply, normalizedLongitudinalMomentum, Complex.real_smul]
      ring
    simpa only [transverseMomentum, tt, Sum.elim_inl, smul_sub, Pi.sub_def] using (hp (tt i j)).sub hlong
  · exact hp sc

/-- The transverse projection preserves reality under conjugate reflection. -/
theorem transverseMomentum_reality {p : Amp} {k : Space3}
    (hp : ∀ a, conj (p (-k) a) = p k a) (a : Component) :
    conj (transverseMomentum p (-k) a) = transverseMomentum p k a := by
  have hdiv (j : Axis) : conj (normalizedMomentumDivergence p (-k) j) =
      -normalizedMomentumDivergence p k j := by
    simp only [normalizedMomentumDivergence, map_sum, map_mul, unitFrequency_neg, hp,
      neg_mul, Finset.sum_neg_distrib]
  have hdot : conj (∑ l, unitFrequency (-k) l * normalizedMomentumDivergence p (-k) l) =
      ∑ l, unitFrequency k l * normalizedMomentumDivergence p k l := by
    simp only [map_sum, map_mul, unitFrequency_neg, hdiv, neg_mul_neg]
  have hvec (j : Axis) : conj (normalizedLongitudinalVector p (-k) j) =
      -normalizedLongitudinalVector p k j := by
    simp only [normalizedLongitudinalVector, map_sub, hdiv, map_mul, map_div₀, unitFrequency_neg,
      map_ofNat, hdot]
    ring
  rcases a with ⟨i,j⟩ | ⟨⟩
  · simp only [transverseMomentum, tt, Sum.elim_inl, map_sub, hp, normalizedLongitudinalMomentum,
      map_add, map_mul, unitFrequency_neg, hvec, neg_mul_neg, map_div₀, map_ofNat,
      Complex.conj_ofReal, map_sum]
  · exact hp sc

end QG.Scalar.Fields
