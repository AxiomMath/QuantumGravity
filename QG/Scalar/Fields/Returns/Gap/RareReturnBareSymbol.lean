import QG.Scalar.Fields.Returns.Gap.RareReturnGapTransport
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSupportedSymbol

/-! Scalar differentiation of the physical cut cubic in the white coordinate. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private plane_flip from QG.Boson.PlaneSquare.Geometry
open private cutoff_weight_permute from QG.Scalar.Fields.Returns.Sharp.SharpReturnSupportedSymbol

/-- The scalar white shift contains both frequency signs, with equal sign
after the scalar phase rotation. -/
theorem rareReturn_scalar_whiteShift {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k ∂volume, frameRep (shift f) k sc = f k sc + conj (f (-k) sc) := by
  filter_upwards [shift_rep hf] with k hk
  rw [hk]
  simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate]
  ring_nf
  simp [Complex.I_sq]

/-- An incident scalar shift leaves every tensor coordinate of the white
input unchanged. -/
theorem rareReturn_scalar_whiteShift_tensor {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) :
    ∀ᵐ k ∂volume, ∀ i j, frameRep (shift f) k (tt i j) = 0 := by
  filter_upwards [shift_rep hf, hs, (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hs]
    with k hk h₁ h₂
  intro i j
  rw [hk]
  have hts : tt i j ≠ sc := by simp [tt, sc]
  simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hts, h₁ i j, h₂ i j]

private def scalarPerturb (v : Amp) (b : Space3 → ℂ) (t : ℝ) : Amp :=
  fun k i => if i = sc then v k sc + (t : ℂ) * b k else v k i

private def matterFactor (c : Constants) (v : Amp) (k : Shell 3) : ℂ :=
  ((c.kappa : ℂ) * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
    (∑ i, ∑ j, v (k 0) (tt i j) * (k 1 i * k 2 j : ℝ)) /
    (2 * (∏ j, ‖k j‖ : ℝ))) / (∑ j, ‖k j‖ : ℝ)

private theorem cubicKernel_scalarPerturb (c : Constants) (v : Amp) (b : Space3 → ℂ)
    (t : ℝ) (k : Shell 3) :
    cubicKernel c (scalarPerturb v b t) k =
      cubicKernel c v k + (t : ℂ) * matterFactor c v k *
        (b (k 1) * v (k 2) sc + v (k 1) sc * b (k 2)) +
      (t : ℂ)^2 * matterFactor c v k * (b (k 1) * b (k 2)) := by
  have hTensor (l : Space3) : waveTensor (scalarPerturb v b t) l = waveTensor v l := by
    funext x i j
    simp [waveTensor, scalarPerturb, tt, sc]
  unfold cubicKernel matterFactor
  simp only [hTensor, scalarPerturb, tt, sc, Sum.inl_ne_inr, ite_false, ite_true, div_eq_mul_inv]
  ring

/-- At fixed physical plane momenta, the directional derivative of the
actual cut cubic has exactly two scalar placements and one unchanged tensor
slot. The same cutoff multiplier appears in both terms. -/
theorem rareReturn_cutCubic_scalarDerivative (c : Constants) (cut : ShearCut)
    (v : Amp) (b : Space3 → ℂ) (q : Space3 × Space3) :
    let k := planeTriple q
    HasDerivAt (fun t : ℝ => cutDensity c cut (scalarPerturb v b t) q)
      ((cut.weight k : ℂ) * matterFactor c v k *
        (b (k 1) * v (k 2) sc + v (k 1) sc * b (k 2))) 0 := by
  let k := planeTriple q
  let m := matterFactor c v k * (b (k 1) * v (k 2) sc + v (k 1) sc * b (k 2))
  let n := matterFactor c v k * (b (k 1) * b (k 2))
  have h := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have hm := (h.mul_const m).const_add (cubicKernel c v k)
  have hn := (h.pow 2).mul_const n
  convert (hm.add hn).const_mul (cut.weight k : ℂ) using 1
  · funext t
    change (cut.weight k : ℂ) * cubicKernel c (scalarPerturb v b t) k =
      (cut.weight k : ℂ) * (cubicKernel c v k + (t : ℂ) * m + (t : ℂ)^2 * n)
    rw [cubicKernel_scalarPerturb]
    dsimp only [m, n]
    ring
  · change (cut.weight k : ℂ) * matterFactor c v k *
        (b (k 1) * v (k 2) sc + v (k 1) sc * b (k 2)) = _
    simp [m, mul_assoc]

private def swapScalarLegs : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem planeTriple_swapScalar (q : Space3 × Space3) :
    planeTriple (q.1, -q.1 - q.2) = planeTriple q ∘ swapScalarLegs := by
  funext j
  fin_cases j
  · rfl
  · rfl
  · change -q.1 - (-q.1 - q.2) = q.2
    abel

private theorem matterFactor_swapScalar (c : Constants) (v : Amp) (k : Shell 3)
    (hv : ∀ i j, v (k 0) (tt i j) = v (k 0) (tt j i)) :
    matterFactor c v (k ∘ swapScalarLegs) = matterFactor c v k := by
  have hsum : (∑ i, ∑ j, v (k 0) (tt i j) * (k 2 i * k 1 j : ℝ)) =
      ∑ i, ∑ j, v (k 0) (tt i j) * (k 1 i * k 2 j : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j i, mul_comm (k 2 j)]
  have hprod : (∏ i, ‖(k ∘ swapScalarLegs) i‖) = ∏ i, ‖k i‖ :=
    Equiv.prod_comp swapScalarLegs (fun i => ‖k i‖)
  have htotal : (∑ i, ‖(k ∘ swapScalarLegs) i‖) = ∑ i, ‖k i‖ :=
    Equiv.sum_comp swapScalarLegs (fun i => ‖k i‖)
  unfold matterFactor
  rw [hprod, htotal]
  change (c.kappa : ℂ) * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
      (∑ i, ∑ j, v (k 0) (tt i j) * (k 2 i * k 1 j : ℝ)) / _ / _ = _
  rw [hsum]

/-- On the Lebesgue momentum plane the two scalar placements have equal
integrals. Their multiplicity two uses the actual cutoff symmetry and the
screened tensor's index symmetry. -/
theorem rareReturn_cutCubic_scalarPlacements (c : Constants) (cut : ShearCut)
    (v : Amp) (b : Space3 → ℂ)
    (hv : ∀ᵐ k ∂volume, ∀ i j, v k (tt i j) = v k (tt j i))
    (hI : Integrable (fun q : Space3 × Space3 =>
      let k := planeTriple q
      (cut.weight k : ℂ) * matterFactor c v k * (b (k 1) * v (k 2) sc))) :
    (∫ q : Space3 × Space3, let k := planeTriple q
      (cut.weight k : ℂ) * matterFactor c v k *
        (b (k 1) * v (k 2) sc + v (k 1) sc * b (k 2))) =
      2 * ∫ q : Space3 × Space3, let k := planeTriple q
        (cut.weight k : ℂ) * matterFactor c v k * (b (k 1) * v (k 2) sc) := by
  let F (q : Space3 × Space3) : ℂ :=
    (cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
      (b (planeTriple q 1) * v (planeTriple q 2) sc)
  let G (q : Space3 × Space3) : ℂ :=
    (cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
      (v (planeTriple q 1) sc * b (planeTriple q 2))
  let flip (q : Space3 × Space3) := (q.1, -q.1 - q.2)
  have hflip : MeasurePreserving flip volume volume := plane_flip
  have hFG : (fun q => F (flip q)) =ᵐ[volume] G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv] with q hq
    dsimp only [F, G, flip]
    rw [planeTriple_swapScalar, cutoff_weight_permute, matterFactor_swapScalar c v _ hq]
    change _ * (b (planeTriple q 2) * v (planeTriple q 1) sc) =
      _ * (v (planeTriple q 1) sc * b (planeTriple q 2))
    rw [mul_comm (b (planeTriple q 2))]
  have hIF : Integrable F := hI
  have hIFcomp : Integrable (F ∘ flip) := hflip.integrable_comp_of_integrable hIF
  have hIG : Integrable G := hIFcomp.congr (show F ∘ flip =ᵐ[volume] G from hFG)
  have hEq : (∫ q, G q) = ∫ q, F q := by
    rw [← integral_congr_ae hFG]
    have hm := integral_map hflip.measurable.aemeasurable
      (hflip.map_eq.symm ▸ hI.aestronglyMeasurable)
    rw [hflip.map_eq] at hm
    exact hm.symm
  change (∫ q, (cut.weight (planeTriple q) : ℂ) * matterFactor c v (planeTriple q) *
    (b (planeTriple q 1) * v (planeTriple q 2) sc + v (planeTriple q 1) sc * b (planeTriple q 2))) =
      2 * ∫ q, F q
  simp_rw [mul_add]
  change (∫ q, F q + G q) = _
  rw [integral_add hI hIG, hEq, two_mul]

/-- In the screened tensor pairing the scalar momentum in the numerator
can be moved to the total incident momentum, retaining the minus sign
from the opposite oriented scalar leg. -/
theorem rareReturn_screened_matterNumerator (k p : Space3) (v : Fibre) (hv : Screen k v) :
    (∑ i, ∑ j, v (tt i j) * (p i * (-k-p) j : ℝ)) =
      -(∑ i, ∑ j, v (tt i j) * ((k+p) i * (k+p) j : ℝ)) := by
  have hzero : (∑ i, ∑ j, v (tt i j) * (k i * (k+p) j : ℝ)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [Complex.ofReal_mul, ← mul_assoc, ← Finset.sum_mul]
    have hj : (∑ i, v (tt i j) * (k i : ℂ)) = 0 := by
      simpa only [mul_comm] using hv.2.2 j
    rw [hj, zero_mul]
  have hsign (i j : Axis) :
      v (tt i j) * (p i * (-k-p) j : ℝ) =
        v (tt i j) * (k i * (k+p) j : ℝ) -
        v (tt i j) * ((k+p) i * (k+p) j : ℝ) := by
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  simp_rw [hsign, Finset.sum_sub_distrib]
  rw [hzero, zero_sub]

end QG.Scalar.Fields
