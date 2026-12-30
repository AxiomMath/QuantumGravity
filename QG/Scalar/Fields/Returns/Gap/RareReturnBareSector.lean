import QG.Scalar.Fields.Returns.Gap.RareReturnBareIdentification
import QG.Scalar.Fields.Operators.Plane

/-! The bare shear opening as an actual two-particle sector. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private tensorScalarSector tensorScalarValue tensorScalarSector_perm tensorScalarValue_memLp
  pairMomenta_preserving tensorFibre from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private pairProduct pairProduct_mem from QG.Scalar.Fields.Operators.Plane
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

private def bareCoefficient (c : Constants) (cut : ShearCut) (z : Space3 × Space3)
    (i j : Axis) : ℝ :=
  let l := z.1 + z.2
  let s := ‖z.1‖ + ‖z.2‖ + ‖l‖
  let d := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let q := TTproject z.1 (Matrix.of fun a b => l a * l b) i j
  cut.weight (planeTriple z) * ((-c.kappa * Real.sqrt c.hbar) / d) * q /
    (Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖) * s)

private theorem bareCoefficient_measurable (c : Constants) (cut : ShearCut) (i j : Axis) :
    Measurable (fun z => bareCoefficient c cut z i j) := by
  have hw : Measurable (fun z => cut.weight (planeTriple z)) := by
    simpa only [rareShearFilter, inv_one, one_smul] using
      (show Measurable (fun z => rareShearFilter cut 1 z) from rareShearFilter_measurable cut 1)
  have hq := tt_component_measurable i j
  unfold bareCoefficient
  dsimp only
  fun_prop

private theorem bareCoefficient_bound (c : Constants) (cut : ShearCut) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z i j, |bareCoefficient c cut z i j| ≤
      C * shellMajorant cut.first z.1 := by
  obtain ⟨C, hC, hdyadic⟩ := dyadic_bound
  let a := (-c.kappa * Real.sqrt c.hbar) / (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ))
  refine ⟨|a| * 2 * C, by positivity, fun z i j => ?_⟩
  let w := cut.weight (planeTriple z)
  let s := ‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖
  let d := Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1+z.2‖)
  let q := TTproject z.1 (Matrix.of fun a b => (z.1+z.2) a * (z.1+z.2) b) i j
  have hw := (weight_bounds cut (planeTriple z)).1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  change |w * a * q / (d * s)| ≤ _
  by_cases h : w = 0
  · rw [h, zero_mul, zero_mul, zero_div, abs_zero]
    exact mul_nonneg (by positivity) (shellMajorant_nonneg cut.first z.1)
  have hk : z.1 ≠ 0 := (weight_small cut (planeTriple z) h).2 0
  have hs' : s ≠ 0 := (show 0 < s by dsimp [s]; positivity).ne'
  have hq : |q| ≤ 2 * s ^ 2 := by
    apply (rare_tt_abs_le z.1 (z.1+z.2) hk i j).trans
    gcongr
    dsimp [s]
    linarith [norm_nonneg z.1, norm_nonneg z.2]
  have hdy := hdyadic cut (planeTriple z) 0
  rw [Fin.sum_univ_three, Fin.prod_univ_three] at hdy
  change w * (‖z.1‖ + ‖z.2‖ + ‖-z.1-z.2‖) /
    Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖-z.1-z.2‖) ≤ _ at hdy
  rw [show -z.1-z.2 = -(z.1+z.2) by abel, norm_neg] at hdy
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (mul_nonneg hd hs)]
  calc
    _ ≤ w * |a| * (2 * s ^ 2) / (d * s) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_nonneg hd hs)
    _ = (|a| * 2) * (w * s / d) := by
      simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
      calc
        _ = (s * s⁻¹) * (|a| * 2 * (w * s * d⁻¹)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hs', one_mul]
    _ ≤ _ := by
      rw [mul_assoc (|a| * 2) C]
      exact mul_le_mul_of_nonneg_left hdy (by positivity)

private theorem bareKernel_lab_mem (c : Constants) (cut : ShearCut) {f : Amp} (hf : Amplitude f)
    (i j : Axis) : MemLp (fun z => rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z i j)
      2 volume := by
  let b (k : Space3) := f (-k) sc + conj (f k sc)
  have hb : MemLp b 2 volume :=
    ((hf.1 sc).comp_measurePreserving (Measure.measurePreserving_neg volume)).add (hf.1 sc).star
  obtain ⟨C, hC, hbound⟩ := bareCoefficient_bound c cut
  have hprod := (pairProduct_mem (i := 0) (j := 2) (by decide)
    (shellMajorant_mem cut.first) hb.norm).const_mul C
  have he (z : Space3 × Space3) :
      rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f z i j =
        (bareCoefficient c cut z i j : ℂ) * b (planeTriple z 2) := by
    have hneg : -z.1-z.2 = -(z.1+z.2) := by abel
    change _ = _ * b (-z.1-z.2)
    rw [hneg]
    simp only [rareReturn_openingPairKernel, rarePairPrefactor, rareShearFilter, inv_one, one_smul,
      Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, b, neg_neg, bareCoefficient,
      Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
    push_cast
    ring
  simp_rw [he]
  refine hprod.mono' (((bareCoefficient_measurable c cut i j).complex_ofReal.aestronglyMeasurable).mul
    (hb.aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2))) ?_
  refine ae_of_all _ fun z => ?_
  change ‖(bareCoefficient c cut z i j : ℂ) * b (planeTriple z 2)‖ ≤
    C * (shellMajorant cut.first z.1 * ‖b (planeTriple z 2)‖)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  exact hbound z i j

private theorem bareKernel_mem (c : Constants) (cut : ShearCut) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (i j : Axis) :
    MemLp (fun z => rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f z i j) 2 volume := by
  let g := L • dilate L f
  let F (z : Space3 × Space3) := rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 g z i j
  let _ : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hF : MemLp F 2 volume := bareKernel_lab_mem c cut (line_valid (dilate_valid hL hf) L) i j
  have hscale : MemLp (fun z : Space3 × Space3 => F (L⁻¹ • z)) 2 volume := by
    change MemLp (F ∘ fun z : Space3 × Space3 => L⁻¹ • z) 2 volume
    apply MemLp.comp_of_map _ (measurable_const_smul L⁻¹).aemeasurable
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne')]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  refine (hscale.const_mul ((L ^ 3 : ℝ) : ℂ)⁻¹).ae_eq (ae_of_all _ fun z => ?_)
  change ((L ^ 3 : ℝ) : ℂ)⁻¹ * F (L⁻¹ • z) = _
  rw [show F (L⁻¹ • z) = _ from rareReturn_bare_opening_scale c cut hL f (L⁻¹ • z) i j,
    smul_smul, mul_inv_cancel₀ hL.ne', one_smul, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hL.ne'))]

private theorem bareTensorFibre_screen (c : Constants) (cut : ShearCut) (L : ℝ)
    (f : Amp) (z : Space3 × Space3) :
    Screen z.1 (tensorFibre (rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f) z) := by
  by_cases hk : z.1 = 0
  · have hz : tensorFibre (rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f) z = 0 := by
      funext a
      rcases a with ⟨i, j⟩ | a <;>
        simp [tensorFibre, rareReturn_openingPairKernel, rarePairPrefactor, hk]
    rw [hz]
    exact screen_zero _
  let l := z.1 + z.2
  let s := ‖z.1‖ + ‖z.2‖ + ‖l‖
  let d := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
    Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖)
  let b := ((-c.kappa * Real.sqrt c.hbar / d : ℝ) : ℂ) *
    ((rareShearFilter cut L z : ℂ) * ((f l sc + conj (f (-l) sc)) / (s : ℂ))) /
      (Real.sqrt 2 : ℂ)
  let R (a : Component) : ℂ := match a with
    | .inl (i, j) => TTproject z.1 (Matrix.of fun a b => l a * l b) i j
    | .inr _ => 0
  have he : tensorFibre (rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f) z = b • R := by
    funext a
    rcases a with ⟨i, j⟩ | a
    · simp only [tensorFibre, rareReturn_openingPairKernel, rarePairPrefactor, Pi.zero_apply,
        Complex.ofReal_zero, zero_mul, add_zero, b, d, s, l, R, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, div_eq_mul_inv]
      ring
    · simp [tensorFibre, R]
  rw [he]
  exact screen_smul b (rankOne_projected_screen z.1 l hk)

/-- At every positive scale the ordered shear kernel yields a square-integrable,
screened symmetric two-particle sector. -/
theorem rareReturn_bare_opening_sector_valid (c : Constants) (cut : ShearCut)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    SymmetricSector (rareReturn_openingPairSector c (rareShearFilter cut L) 0 f) := by
  let K := rareReturn_openingPairKernel c (rareShearFilter cut L) 0 f
  change SymmetricSector (tensorScalarSector K)
  refine ⟨fun s => ?_, fun σ => ae_of_all _ fun k s => tensorScalarSector_perm _ σ k s,
    ae_of_all _ fun k s t => ?_⟩
  · exact (tensorScalarValue_memLp (bareKernel_mem c cut hL hf) (s 0) (s 1)).comp_measurePreserving
      pairMomenta_preserving
  · by_cases ht : t = 0
    · subst t
      rcases h : s 1 with ⟨i, j⟩ | a
      · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
      · have he : (fun b => tensorScalarSector K k (Function.update s 0 b)) = tensorFibre K (k 0, k 1) := by
          funext b
          rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
        rw [he]
        exact bareTensorFibre_screen c cut L f _
    · rw [Fin.eq_one_of_ne_zero _ ht]
      rcases h : s 0 with ⟨i, j⟩ | a
      · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
      · have he : (fun b => tensorScalarSector K k (Function.update s 1 b)) = tensorFibre K (k 1, k 0) := by
          funext b
          rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
        rw [he]
        exact bareTensorFibre_screen c cut L f _

/-- The actual comoving Stone derivative has the canonical Lebesgue two-particle
wavefunction. Every other occupation vanishes. -/
theorem rareReturn_bare_opening_wave {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hs : ScalarOnly f) {q : H.E}
    (hq : Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S B).operator S.vac q) :
    let v := (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q)
    (S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 f) ∧
      ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 := by
  obtain ⟨v, hv, hv₀⟩ := single_sector S (rareReturn_bare_opening_sector_valid c A.cut hL hf)
  rw [rareReturn_bare_opening_eq A S B hL hf hs hq hv hv₀]
  exact ⟨hv, hv₀⟩

/-- The vacuum lies in the quadratic Stone domain, and its actual bare
derivative realizes the normalized comoving shear opening on the same carrier. -/
theorem rareReturn_exists_bare_opening {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hs : ScalarOnly f) :
    let Q := (A.form (shift (L • dilate L f))).quadraticPart
    ∃ q : H.E, Graph (Q.stoneSpectrum S B).operator S.vac q ∧
      let v := (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q)
      (S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 f) ∧
        ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 := by
  intro Q
  obtain ⟨q, hq, _, _⟩ := quadratic_vacuum_graph_two S B Q rfl rfl
  exact ⟨q, hq, rareReturn_bare_opening_wave A S B hL hf hs hq⟩

end QG.Scalar.Fields
