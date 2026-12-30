import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
import QG.Scalar.Measurements.Area.Synthesis.PhysicalWhiteColumn

/-! The physical mixed vertex, in the two free momentum coordinates.
The tensor has momentum k, the other scalar l and the marked scalar
−k−l. Both scalar placements have the same integral. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock
open ScalarModel Boson Boson.Removal Fields Synthesis
open QG.Scalar.Binding.ReceiptWickExteriorSlice
open private tensor_mem tensor from QG.Boson.PlaneSquare
open private mixedNormalization screenedRatio_smul scalarPart tensorPart
  part_sum dilation_congr_components scalarPart_rep tensorPart_rep from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private signFrame_of_tensor signFrame_of_scalar sign_cubic from QG.Scalar.BlackHoles.Binding.Receipts.AxialWickParity

set_option maxHeartbeats 900000

variable {c : Constants} {L : ℝ}

def labWeight (cut : ShearCut) (L : ℝ) (p : MomentumPair) :=
  cut.weight (fun j => L⁻¹ • planeTriple (p.1,-p.1-p.2) j)

def markedEntry (c : Constants) (cut : ShearCut) (L : ℝ) (d : Amp)
    (i j : Axis) (p : MomentumPair) : ℂ :=
  ((2 * mixedNormalization c * labWeight cut L p * screenedRatio (-p.1-p.2) p.2 i j : ℝ) : ℂ) *
    d (-p.1-p.2) sc

def placement (c : Constants) (cut : ShearCut) (L : ℝ) (d e s : Amp) (p : MomentumPair) : ℂ :=
  ∑ i, ∑ j, markedEntry c cut L d i j p * e p.1 (tt i j) * s p.2 sc

private theorem labWeight_scaled (cut : ShearCut) (hL : 0 < L) (p : MomentumPair) :
    labWeight cut L (L • p) = cut.weight (planeTriple (p.1,-p.1-p.2)) := by
  unfold labWeight
  congr 1
  funext j
  have ht := show -(L • p.1) - L • p.2 = L • (-p.1-p.2) by rw [smul_sub,smul_neg]
  fin_cases j
  · exact inv_smul_smul₀ hL.ne' p.1
  · change L⁻¹ • (-(L • p.1) - L • p.2) = _
    rw [ht,inv_smul_smul₀ hL.ne']
    rfl
  · change L⁻¹ • (-(L • p.1) - (-(L • p.1) - L • p.2)) = -p.1 - (-p.1-p.2)
    rw [sub_sub_cancel,sub_sub_cancel,inv_smul_smul₀ hL.ne']

private def flip (p : MomentumPair) : MomentumPair := (p.1,-p.1-p.2)

private theorem flip_flip (p : MomentumPair) : flip (flip p) = p :=
  Prod.ext rfl (show -p.1 - (-p.1-p.2) = p.2 by abel)

private theorem flip_preserving : MeasurePreserving flip volume volume :=
  plane_pair 0 2 (by decide)

private def orderedLab (a : Shear c) (d e s : realFrameSpace) :=
  rawMixedPlacement c a.cut (white c.hbar (frameRep e)) (white c.hbar (frameRep d))
    (white c.hbar (frameRep s))

private theorem placement_scaled (a : Shear c) (hL : 0 < L) (d e s : realFrameSpace) :
    (fun p => (2*L : ℝ) • orderedLab a (dilationFrame hL d) (dilationFrame hL e)
      (dilationFrame hL s) (flip p)) =ᵐ[volume]
      fun p => (L^6 : ℝ) • placement c a.cut L (frameRep d) (frameRep e) (frameRep s) (L • p) := by
  have hg : Measure.QuasiMeasurePreserving (fun p : MomentumPair => -p.1-p.2) volume volume :=
    plane_leg_quasiMeasurePreserving 2
  have hf := (frameRep_real (dilationFrame hL e)).1.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_fst.ae (dilationFrame_rep hL e),
    Measure.quasiMeasurePreserving_snd.ae (dilationFrame_rep hL s),
    hg.ae (dilationFrame_rep hL d)] with p hp he hs hd
  dsimp only [orderedLab,flip]
  rw [white_mixedPlacement_screened c a.cut _ _ _ _ _ hp]
  have h₁ : -p.1 - (-p.1-p.2) = p.2 := by abel
  have h₂ : -(L • p.1) - L • p.2 = L • (-p.1-p.2) := by rw [smul_sub,smul_neg]
  simp only [placement,markedEntry,labWeight_scaled _ hL,Finset.smul_sum,Prod.smul_fst,Prod.smul_snd,
    h₁,h₂,he,hs,hd,dilate,screenedRatio_smul hL,Complex.real_smul]
  have hr : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hpow : L ^ (3/2 : ℝ) = L * Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hL,
      Real.rpow_one]
  have heq : (Real.sqrt L : ℂ)^2 = L := by exact_mod_cast Real.sq_sqrt hL.le
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hpow]
  push_cast
  field_simp [hr.ne']
  ring_nf
  simp only [show (Real.sqrt L : ℂ)^4 = (L : ℂ)^2 by rw [← heq, ← pow_mul]]
  ring

private theorem dilation_scalar (hL : 0 < L) {d : realFrameSpace}
    (hd : ScalarOnly (frameRep d)) : ScalarOnly (frameRep (dilationFrame hL d)) := by
  filter_upwards [dilationFrame_rep hL d,
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hd] with k hk h
  intro i j
  rw [hk]
  simp [dilate,h i j]

theorem scaledShear_placement (a : Shear c) (hL : 0 < L)
    {d e s : realFrameSpace} (hd : ScalarOnly (frameRep d)) (hs : ScalarOnly (frameRep s))
    (hi : Integrable (placement c a.cut L (frameRep d) (frameRep e) (frameRep s))) :
    scaledShear a hL d e s =
      (∫ p, placement c a.cut L (frameRep d) (frameRep e) (frameRep s) p).re := by
  let D := dilationFrame hL
  let F := orderedLab a (D d) (D e) (D s)
  let G := placement c a.cut L (frameRep d) (frameRep e) (frameRep s)
  let : (volume : Measure MomentumPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDim : Module.finrank ℝ MomentumPair = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  have hG : Integrable (fun p : MomentumPair => G (L • p)) :=
    (integrable_comp_smul_iff volume G hL.ne').mpr hi
  have he : (fun p => (2*L : ℝ) • F (flip p)) =ᵐ[volume] fun p => (L^6 : ℝ) • G (L • p) :=
    placement_scaled a hL d e s
  have hf : Integrable (fun p => F (flip p)) := by
    apply (((hG.smul (L^6 : ℝ)).congr he.symm).smul (2*L)⁻¹).congr
    exact ae_of_all _ fun p => inv_smul_smul₀ (by positivity : (2*L : ℝ) ≠ 0) _
  have hF : Integrable F := (flip_preserving.integrable_comp_of_integrable hf).congr
    (ae_of_all _ fun p => congrArg F (flip_flip p))
  have hEq : (2*L : ℝ) • (∫ p, F p) = ∫ p, G p := by
    rw [← plane_integral_comp flip_preserving hF.aestronglyMeasurable,← integral_smul,
      integral_congr_ae he,integral_smul,
      Measure.integral_comp_smul_of_nonneg volume G L (hR := hL.le),hDim,smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hL.ne'),one_smul]
  have h₀ : 3*a.A (D d) (D e) (D s) = (∫ p,F p).re :=
    installed_shear_ordered a (D d) (D e) (D s) (dilation_scalar hL hd) (dilation_scalar hL hs) hF
  change (6*L)*a.A (D d) (D e) (D s) = (∫ p,G p).re
  rw [← hEq,Complex.real_smul,Complex.re_ofReal_mul,← h₀]
  ring

theorem placement_integrable (cut : ShearCut) (L : ℝ) (d e s : realFrameSpace)
    (hK : ∀ i j, MemLp (markedEntry c cut L (frameRep d) i j) 2 volume) :
    Integrable (placement c cut L (frameRep d) (frameRep e) (frameRep s)) := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  simpa only [tensor,Pi.mul_def,Function.comp_apply,mul_assoc] using
    (hK i j).integrable_mul
      (tensor_mem ((frameRep_real e).1.1 (tt i j)) ((frameRep_real s).1.1 sc))

private theorem mixedPart (a : Shear c) (hL : 0 < L) {d : realFrameSpace}
    (hd : ScalarOnly (frameRep d))
    (hK : ∀ i j, MemLp (markedEntry c a.cut L (frameRep d) i j) 2 volume)
    (u v : realFrameSpace) :
    scaledShear a hL d (tensorPart u) (scalarPart v) =
      (∫ p, placement c a.cut L (frameRep d) (frameRep u) (frameRep v) p).re := by
  have hS : ScalarOnly (frameRep (scalarPart v)) := by
    filter_upwards [scalarPart_rep v] with k hk
    intro i j
    rw [hk]
    simp [tt, sc]
  rw [scaledShear_placement a hL hd hS (placement_integrable _ _ _ _ _ hK)]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (tensorPart_rep u),
    Measure.quasiMeasurePreserving_snd.ae (scalarPart_rep v)] with p hu hv
  simp [placement,hu,hv,tt,sc]

set_option maxHeartbeats 2600000 in
/-- One marked scalar differentiates only the two mixed placements.
In each integral the first free leg carries the Cartesian tensor. -/
theorem scaledShear_mixed (a : Shear c) (hL : 0 < L) {d : realFrameSpace}
    (hd : ScalarOnly (frameRep d))
    (hK : ∀ i j, MemLp (markedEntry c a.cut L (frameRep d) i j) 2 volume)
    (u v : realFrameSpace) :
    scaledShear a hL d u v =
      (∫ p, placement c a.cut L (frameRep d) (frameRep u) (frameRep v) p).re +
      (∫ p, placement c a.cut L (frameRep d) (frameRep v) (frameRep u) p).re := by
  let D := dilationFrame hL
  have hD := dilation_scalar hL hd
  have hS (z : realFrameSpace) : ScalarOnly (frameRep (D (scalarPart z))) := by
    filter_upwards [dilation_congr_components hL _ (scalarPart_rep z)] with k hk
    intro i j
    rw [hk]
    simp [tt, sc]
  have hT (z : realFrameSpace) : TensorOnly (frameRep (D (tensorPart z))) := by
    filter_upwards [dilation_congr_components hL _ (tensorPart_rep z)] with k hk
    rw [hk]
    simp
  have hSS := sign_cubic a (D d) (D (scalarPart u)) (D (scalarPart v))
  have hTT := sign_cubic a (D d) (D (tensorPart u)) (D (tensorPart v))
  rw [signFrame_of_scalar hD, signFrame_of_scalar (hS u), signFrame_of_scalar (hS v)] at hSS
  rw [signFrame_of_scalar hD, signFrame_of_tensor (hT u), signFrame_of_tensor (hT v)] at hTT
  simp only [map_neg, _root_.neg_apply] at hSS hTT
  have hSS₀ : a.A (D d) (D (scalarPart u)) (D (scalarPart v)) = 0 := by linarith only [hSS]
  have hTT₀ : a.A (D d) (D (tensorPart u)) (D (tensorPart v)) = 0 := by linarith only [hTT]
  rw [← mixedPart a hL hd hK u v,← mixedPart a hL hd hK v u]
  change 6 * L * a.A (D d) (D u) (D v) =
    6 * L * a.A (D d) (D (tensorPart u)) (D (scalarPart v)) +
    6 * L * a.A (D d) (D (tensorPart v)) (D (scalarPart u))
  conv_lhs => rw [← part_sum u, ← part_sum v]
  simp only [map_add, _root_.add_apply, hSS₀, hTT₀, zero_add, add_zero]
  rw [a.swap₂ (D d) (D (tensorPart v)) (D (scalarPart u))]
  ring

end QG.Scalar.Measurements.Area.LowBlock
