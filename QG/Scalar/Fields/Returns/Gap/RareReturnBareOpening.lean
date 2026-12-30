import QG.Scalar.Fields.Returns.Gap.RareReturnBareColumn
import QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
import QG.Scalar.Fields.Returns.Gap.RareReturnBareProjection

/-! The sign and normalization of the physical shear creation row. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral
open private barePlacement scalarIncident from QG.Scalar.Fields.Returns.Gap.RareReturnBareColumn
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private matterFactor from QG.Scalar.Fields.Returns.Gap.RareReturnBareSymbol
open private legScale from QG.Boson.WhiteSymbol.Scaling

private def whitePairScalar (c : Constants) (cut : ShearCut) (f : Amp) (p : Space3 × Space3) : ℂ :=
  let k := planeTriple p
  (cut.weight k : ℂ) * (c.kappa : ℂ) * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) * (legScale c k : ℂ) /
    (2 * (∏ i, ‖k i‖ : ℝ)) / (∑ i, ‖k i‖ : ℝ) *
    (f (-p.1-p.2) sc + conj (f (p.1+p.2) sc))

private theorem barePlacement_factor (c : Constants) (cut : ShearCut) (f g : Amp)
    (p : Space3 × Space3) :
    barePlacement c cut (white c.hbar g) (scalarIncident c f) p =
      whitePairScalar c cut f p *
        (∑ i, ∑ j, g p.1 (tt i j) * (p.2 i * (-p.1-p.2) j : ℝ)) * g p.2 sc := by
  simp only [barePlacement, scalarIncident, matterFactor, whitePairScalar, white, legScale,
    Fin.prod_univ_three, Complex.ofReal_mul, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul,
    show planeTriple p 0 = p.1 from rfl, show planeTriple p 1 = p.2 from rfl,
    show planeTriple p 2 = -p.1-p.2 from rfl,
    show -(-p.1-p.2) = p.1+p.2 by abel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem planeTriple_neg (p : Space3 × Space3) :
    planeTriple (-p.1, -p.2) = fun i => -planeTriple p i := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(-p.1) - -p.2 = -(-p.1-p.2)
    abel

private theorem cutoff_weight_neg (cut : ShearCut) (k : Shell 3) :
    cut.weight (fun i => -k i) = cut.weight k := by
  simp [ShearCut.weight]

private theorem screen_at_neg {k : Space3} {v : Fibre} (h : Screen (-k) v) : Screen k v := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    neg_eq_zero] using h.2.2 j

private theorem whitePairScalar_reflect (c : Constants) (cut : ShearCut) (f : Amp)
    (p : Space3 × Space3) :
    (2 / (c.hbar : ℂ)) * whitePairScalar c cut f (-p.1,-p.2) =
      (cut.weight (planeTriple p) : ℂ) * (c.kappa : ℂ) *
        ((Real.sqrt c.hbar / (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
          Real.sqrt (‖p.1‖ * ‖p.2‖ * ‖p.1+p.2‖)) : ℝ) : ℂ) /
        ((‖p.1‖ + ‖p.2‖ + ‖p.1+p.2‖ : ℝ) : ℂ) *
        (f (p.1+p.2) sc + conj (f (-(p.1+p.2)) sc)) := by
  have hn : -(-p.1) - -p.2 = p.1+p.2 := by abel
  have hp := congrArg Complex.ofReal (rareReturn_white_pair_prefactor c (planeTriple p))
  rw [whitePairScalar, planeTriple_neg, cutoff_weight_neg]
  simp only [legScale, norm_neg, hn, ← neg_add] at *
  have hP : (∏ i, ‖planeTriple p i‖) = ‖p.1‖ * ‖p.2‖ * ‖p.1+p.2‖ := by
    rw [Fin.prod_univ_three]
    change ‖p.1‖ * ‖p.2‖ * ‖-p.1-p.2‖ = _
    rw [show -p.1-p.2 = -(p.1+p.2) by abel, norm_neg]
  have hS : (∑ i, ‖planeTriple p i‖) = ‖p.1‖ + ‖p.2‖ + ‖p.1+p.2‖ := by
    rw [Fin.sum_univ_three]
    change ‖p.1‖ + ‖p.2‖ + ‖-p.1-p.2‖ = _
    rw [show -p.1-p.2 = -(p.1+p.2) by abel, norm_neg]
  rw [← hS, ← hP, ← hp]
  push_cast
  rw [mul_comm (2 : ℂ), ← mul_div_assoc]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem whitePairNumerator_reflect (p : Space3 × Space3) (g : Amp) (hk : p.1 ≠ 0)
    (hg : Screen (-p.1) (g (-p.1))) :
    (∑ i, ∑ j, g (-p.1) (tt i j) * ((-p.2) i * (-(-p.1)-(-p.2)) j : ℝ)) =
      -(∑ i, ∑ j, g (-p.1) (tt i j) *
        (TTproject p.1 (Matrix.of fun a b => (p.1+p.2) a * (p.1+p.2) b) i j : ℂ)) := by
  rw [rareReturn_screened_rankOne p.1 (p.1+p.2) hk (screen_at_neg hg),
    ← rareReturn_screened_matterNumerator p.1 p.2 (g (-p.1)) (screen_at_neg hg)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.neg_apply, PiLp.sub_apply, neg_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

set_option maxHeartbeats 1000000 in
/-- The two-creation test of the actual shear coefficient has the canonical
opening sign. The momentum reflection accounts for the complex conjugate
in each coherent test leg. -/
theorem rareReturn_bare_integrand_reflect (c : Constants) (cut : ShearCut) (u : realFrameSpace)
    (f : Amp) : ∀ᵐ p ∂volume,
    orderedPairTest (configuration u) (rareReturn_openingPairKernel c (rareShearFilter cut 1) 0 f) p =
      (2 / (c.hbar : ℂ)) * Complex.I *
        barePlacement c cut (white c.hbar (frameRep u)) (scalarIncident c f) (-p.1,-p.2) := by
  have ht (a : Component) : ∀ᵐ k ∂volume, legPhase true a * conj (configuration u k a) =
      frameRep u (-k) a := by
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
      (legPhase_config true u a)] with k hk
    simpa [reflectLeg] using hk
  have htest := ae_all_iff.mpr ht
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
    (frameRep_real u).1.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae htest,
    Measure.quasiMeasurePreserving_snd.ae htest, Measure.quasiMeasurePreserving_fst.ae hneg,
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne (volume : Measure Space3) 0)]
    with p h₁ h₂ hs hk
  rw [barePlacement_factor, whitePairNumerator_reflect p (frameRep u) hk hs]
  let Q := TTproject p.1 (Matrix.of fun a b => (p.1 + p.2) a * (p.1 + p.2) b)
  let T := -(∑ i, ∑ j, frameRep u (-p.1) (tt i j) * (Q i j : ℂ))
  change _ = (2 / (c.hbar : ℂ)) * Complex.I *
    (whitePairScalar c cut f (-p.1,-p.2) * T * frameRep u (-p.2) sc)
  rw [show (2 / (c.hbar : ℂ)) * Complex.I *
      (whitePairScalar c cut f (-p.1,-p.2) * T * frameRep u (-p.2) sc) =
      ((2 / (c.hbar : ℂ)) * whitePairScalar c cut f (-p.1,-p.2)) * Complex.I * T *
        frameRep u (-p.2) sc by ring, whitePairScalar_reflect]
  have hSc : frameRep u (-p.2) sc = -Complex.I * conj (configuration u p.2 sc) := by
    simpa only [legPhase, ite_true] using (h₂ sc).symm
  have hTT (i j : Axis) : frameRep u (-p.1) (tt i j) = conj (configuration u p.1 (tt i j)) := by
    simpa [legPhase, tt, sc] using (h₁ (tt i j)).symm
  simp only [T, Q, orderedPairTest, rareReturn_openingPairKernel, rarePairPrefactor, rareShearFilter,
    inv_one, one_smul, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, hSc, hTT,
    Complex.ofReal_mul, Complex.ofReal_neg, div_eq_mul_inv,
    mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [neg_neg]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  simp only [Complex.I_sq, mul_neg_one, sub_eq_add_neg]

private theorem barePlacement_reflect_conj (c : Constants) (cut : ShearCut) (u : realFrameSpace)
    (f : Amp) : ∀ᵐ p ∂volume,
    conj (barePlacement c cut (white c.hbar (frameRep u)) (scalarIncident c f) (-p.1,-p.2)) =
      barePlacement c cut (white c.hbar (frameRep u)) (scalarIncident c f) p := by
  have hm (k : Space3) (h : realMate (frameRep u) k = frameRep u k) (s : Component) :
      conj (frameRep u (-k) s) = frameRep u k s := congrFun h s
  have hframe := (frameRep_real u).2.mono fun k hk => hm k hk
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hframe,
    Measure.quasiMeasurePreserving_snd.ae hframe] with p hp hq
  have hp' (s : Component) : conj (frameRep u (-p.1) s) = frameRep u p.1 s := hp s
  have hq' (s : Component) : conj (frameRep u (-p.2) s) = frameRep u p.2 s := hq s
  rw [barePlacement_factor, barePlacement_factor]
  have he : -(-p.1) - -p.2 = p.1 + p.2 := by abel
  have hneg : -p.1 + -p.2 = -p.1-p.2 := by abel
  have hProd (i j : Axis) : (-p.2) i * (-(-p.1)-(-p.2)) j = p.2 i * (-p.1-p.2) j := by
    simp only [he, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hg : conj (whitePairScalar c cut f (-p.1,-p.2)) = whitePairScalar c cut f p := by
    unfold whitePairScalar
    rw [planeTriple_neg]
    dsimp only
    rw [cutoff_weight_neg]
    simp only [legScale, norm_neg, he, hneg, map_mul, map_div₀, map_add, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat, add_comm (conj (f (p.1+p.2) sc))]
  simp only [map_mul, map_sum, Complex.conj_ofReal, hp', hq', hProd, hg]

private theorem barePlacement_real (c : Constants) (cut : ShearCut) (u : realFrameSpace)
    (f : Amp) :
    let F := barePlacement c cut (white c.hbar (frameRep u)) (scalarIncident c f)
    ∫ p, F p = ((∫ p, F p).re : ℂ) := by
  intro F
  let M := MeasurableEquiv.prodCongr (reflectLeg true) (reflectLeg true)
  have hM : MeasurePreserving M volume volume := reflectPair_preserving true true
  have hconj : conj (∫ p, F p) = ∫ p, F p := by
    rw [← integral_conj, ← hM.integral_comp' (fun p => conj (F p))]
    exact integral_congr_ae (barePlacement_reflect_conj c cut u f)
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im]
    linarith

set_option maxHeartbeats 800000 in
/-- In laboratory momentum coordinates the derivative of the actual bare
Stone column has precisely the normalized shear opening kernel. The test
vector is taken at the exact dilation into those coordinates. -/
theorem rareReturn_bare_opening_coherent_lab {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) {q : H.E}
    (hq : Graph (((A.form (shift f)).quadraticPart).stoneSpectrum S B).operator S.vac q)
    (u : realFrameSpace) :
    ⟪S.expVec (configuration u), (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q)⟫_ℂ =
      ∫ p, orderedPairTest (configuration (dilationFrame hL u))
        (rareReturn_openingPairKernel c (rareShearFilter A.cut 1) 0 f) p := by
  let v := dilationFrame hL u
  let F := barePlacement c A.cut (white c.hbar (frameRep v)) (scalarIncident c f)
  let M := MeasurableEquiv.prodCongr (reflectLeg true) (reflectLeg true)
  have hM : MeasurePreserving M volume volume := reflectPair_preserving true true
  have hInt : (∫ p, orderedPairTest (configuration v)
      (rareReturn_openingPairKernel c (rareShearFilter A.cut 1) 0 f) p) =
      (2 / (c.hbar : ℂ)) * Complex.I * ∫ p, F p := by
    rw [integral_congr_ae (rareReturn_bare_integrand_reflect c A.cut v f), integral_const_mul]
    exact congrArg (fun w : ℂ => (2 / (c.hbar : ℂ)) * Complex.I * w) (hM.integral_comp' F)
  rw [map_smul, inner_smul_right, rareReturn_scalar_bare_column_coherent A S B hL hf hs hq,
    hInt]
  change (-1 / (c.hbar : ℂ)) * Complex.I * -((2 * ∫ p, F p).re : ℂ) = _
  have hTwo (w : ℂ) : (2 * w).re = 2 * w.re := by norm_num [Complex.mul_re]
  rw [hTwo, barePlacement_real c A.cut v f]
  push_cast
  simp only [Complex.ofReal_re]
  ring

end QG.Scalar.Fields
