import QG.ScalarModel.LabPilots
import QG.Boson.Joint
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Laboratory.Resets.FiniteResetPhase
import QG.Scalar.Laboratory.Controls.WorkingCorrection
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Joint ordinary and physical spectral meters for the original pilot axes. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Witness
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

variable {H : Hilbert} {n : ℕ}

private def pilotCombination (F : Fin n → Amp) (a : Fin n → ℝ) : Amp :=
  ∑ i, (a i : ℂ) • F i

private theorem pilotCombination_valid {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (a : Fin n → ℝ) : Amplitude (pilotCombination F a) :=
  amplitude_finset_sum _ _ fun i _ => amplitude_smul (a i : ℂ) (hF i)

private theorem pilotCombination_add (F : Fin n → Amp) (a b : Fin n → ℝ) :
    pilotCombination F (a + b) = pilotCombination F a + pilotCombination F b := by
  simp only [pilotCombination, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

private theorem pilotCombination_single (F : Fin n → Amp) (i : Fin n) (t : ℝ) :
    pilotCombination F (Pi.single i t) = t • F i := by
  simp only [pilotCombination, Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.coe_smul]

private theorem pair_pilotCombination_right {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (a : Fin n → ℝ) {g : Amp} (hg : Amplitude g) :
    pairAmp g (pilotCombination F a) = ∑ i, (a i : ℂ) * pairAmp g (F i) := by
  unfold pilotCombination
  rw [pair_finset_sum _ _ hg (fun i _ => amplitude_smul _ (hF i))]
  simp only [pair_smul_right]

private theorem pair_pilotCombination_left {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (a : Fin n → ℝ) {g : Amp} (hg : Amplitude g) :
    pairAmp (pilotCombination F a) g = ∑ i, (a i : ℂ) * pairAmp (F i) g := by
  rw [← pair_conj g, pair_pilotCombination_right hF a hg, map_sum]
  simp only [map_mul, Complex.conj_ofReal, pair_conj]

/-- The covariance of the original amplitudes, retaining all mixed
entries and the exact normalization of the diagonal. -/
def labPilotCovariance (F : Fin n → Amp) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (pairAmp (F i) (F j)).re

private theorem pilotCombination_pair_re {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (a : Fin n → ℝ) :
    (pairAmp (pilotCombination F a) (pilotCombination F a)).re =
      a ⬝ᵥ labPilotCovariance F *ᵥ a := by
  rw [pair_pilotCombination_left hF _ (pilotCombination_valid hF a)]
  simp_rw [pair_pilotCombination_right hF a (hF _)]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    dotProduct, Matrix.mulVec, labPilotCovariance]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem labPilotCovariance_posSemidef {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i)) :
    (labPilotCovariance F).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change (pairAmp (F j) (F i)).re = (pairAmp (F i) (F j)).re
    rw [← pair_conj (F i) (F j), Complex.conj_re]
  · intro a
    rw [show star a = a from rfl, ← pilotCombination_pair_re hF a,
      pair_norm_sq (pilotCombination_valid hF a), ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _

/-- The complete coherent pilot law on the product Borel space. The
mean is the Weyl displacement and the covariance is the original Gram. -/
def labPilotCoherentLaw (F : Fin n → Amp) (g : Amp) : Measure (Fin n → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 (fun i => 2 * (pairAmp g (F i)).im))
    (labPilotCovariance F)).map WithLp.ofLp

private theorem pilotCoherent_integral {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (g : Amp) (a : Fin n → ℝ) :
    (∫ y, gaussChar a y ∂labPilotCoherentLaw F g) =
      Complex.exp (-Complex.I * (∑ i, a i * (2 * (pairAmp g (F i)).im) : ℝ) -
        (a ⬝ᵥ labPilotCovariance F *ᵥ a : ℝ) / 2) := by
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => 2 * (pairAmp g (F i)).im)
  let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-a)
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable
  rw [labPilotCoherentLaw, integral_map hm.aemeasurable (gaussBB a).1.aestronglyMeasurable]
  have h (y : EuclideanSpace ℝ (Fin n)) :
      gaussChar a y.ofLp = Complex.exp ((⟪y,b⟫_ℝ : ℂ) * Complex.I) := by
    rw [gaussChar, PiLp.inner_apply]
    congr 1
    simp only [RCLike.inner_apply', RCLike.conj_to_real]
    have hsum : (∑ i, y i * b i) = -(∑ i, a i * y i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        change y i * (-a i) = -(a i * y i)
        ring
    rw [hsum]
    push_cast
    ring
  simp_rw [h]
  change charFun (multivariateGaussian m (labPilotCovariance F)) b = _
  rw [charFun_multivariateGaussian (labPilotCovariance_posSemidef hF)]
  have hmean : ⟪b,m⟫_ℝ = -(∑ i, a i * (2 * (pairAmp g (F i)).im)) := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    simp only [RCLike.inner_apply', RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ => by
      change (-a i) * (2 * (pairAmp g (F i)).im) = -(a i * (2 * (pairAmp g (F i)).im))
      ring
  rw [hmean, Complex.ofReal_neg]
  change Complex.exp (_ - (↑((-a) ⬝ᵥ labPilotCovariance F *ᵥ (-a)) : ℂ) / 2) = _
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  congr 1
  ring

private theorem pair_pilotCombination_im {F : Fin n → Amp} (hF : ∀ i, Amplitude (F i))
    (a : Fin n → ℝ) {g : Amp} (hg : Amplitude g) :
    (pairAmp g (pilotCombination F a)).im = ∑ i, a i * (pairAmp g (F i)).im := by
  rw [pair_pilotCombination_right hF a hg]
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- The ordinary joint meter on an isotropic family uses the exact
displacement representation and has the coherent Gaussian law. -/
theorem labOrdinaryPilotMeter_exists (S : Sectors H) {F : Fin n → Amp}
    (hF : ∀ i, Amplitude (F i)) (hIso : ∀ i j, (pairAmp (F i) (F j)).im = 0) :
    ∃ M : Spectral H (Fin n → ℝ),
      (∀ g : ValidAmp, M.law (S.displacement g S.vac) = labPilotCoherentLaw F g) ∧
      ∀ a v, M.bounded (gaussChar a) v = S.displacement (∑ i, ((-a i : ℝ) : ℂ) • F i) v := by
  let U (a : Fin n → ℝ) := S.displacement (pilotCombination F (-a))
  have hU (a b : Fin n → ℝ) (v : H.E) : U a (U b v) = U (a + b) v := by
    have hpair : (pairAmp (pilotCombination F (-a)) (pilotCombination F (-b))).im = 0 := by
      rw [pair_pilotCombination_im hF _ (pilotCombination_valid hF _)]
      have hji (i : Fin n) : (pairAmp (pilotCombination F (-a)) (F i)).im = 0 := by
        rw [← pair_conj (F i), Complex.conj_im, pair_pilotCombination_im hF _ (hF i)]
        simp [hIso]
      simp only [hji, mul_zero, Finset.sum_const_zero]
    dsimp only [U]
    rw [S.displacement_mul (pilotCombination_valid hF _) (pilotCombination_valid hF _),
      ordinaryPhase, hpair, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      neg_add, pilotCombination_add]
  have hFinite (g : ValidAmp) : IsFiniteMeasure (labPilotCoherentLaw F g) := by
    unfold labPilotCoherentLaw
    infer_instance
  have hChar (g : ValidAmp) (a : Fin n → ℝ) :
      ⟪S.displacement g S.vac, U a (S.displacement g S.vac)⟫_ℂ =
        ∫ y, gaussChar a y ∂labPilotCoherentLaw F g := by
    let f := pilotCombination F (-a)
    have hf : Amplitude f := pilotCombination_valid hF _
    have hpair : (pairAmp f g).im = ∑ i, a i * (pairAmp g (F i)).im := by
      rw [← pair_conj (g : Amp) f, Complex.conj_im, pair_pilotCombination_im hF _ g.property]
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have hQuad : pairAmp f f = (a ⬝ᵥ labPilotCovariance F *ᵥ a : ℝ) := by
      have hRe : (pairAmp f f).re = a ⬝ᵥ labPilotCovariance F *ᵥ a := by
        change (pairAmp (pilotCombination F (-a)) (pilotCombination F (-a))).re = _
        rw [pilotCombination_pair_re hF (-a), Matrix.mulVec_neg, neg_dotProduct_neg]
      rw [← hRe, pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
    change ⟪S.displacement g S.vac, S.displacement f (S.displacement g S.vac)⟫_ℂ = _
    rw [S.displacement_swap hf g.property, inner_smul_right, LinearIsometryEquiv.inner_map_map,
      Sectors.vac, S.displacement_expect hf, ← Complex.exp_add, hpair, hQuad,
      pilotCoherent_integral hF]
    congr 1
    simp only [mul_left_comm (a := a _), ← Finset.mul_sum, Complex.ofReal_mul]
    push_cast
    ring
  obtain ⟨M, hLaw, hEval⟩ := spectralOfCharacters gaussChar gaussBB gaussZero gaussAdd gaussNeg
    (gaussDetermines n) U hU S.translate_total hFinite hChar
  exact ⟨M, hLaw, fun a v => (hEval a v).symm⟩

private theorem ordinaryPilot_coordinate {S : Sectors H} {F : Fin n → Amp}
    (M : Spectral H (Fin n → ℝ))
    (hM : ∀ a v, M.bounded (gaussChar a) v = S.displacement (pilotCombination F (-a)) v)
    (i : Fin n) {B : Spectrum H} (hB : Stone B (fun t => S.displacement (t • F i)))
    {s : Set ℝ} (hs : MeasurableSet s) : M.P {y | y i ∈ s} = B.P s := by
  let C := (marginal M (measurable_pi_apply i)).spectral
  have hWave (t : ℝ) : C.bounded (wave t) = B.bounded (wave t) := by
    have hChar : gaussChar (Pi.single i (-t)) = wave t ∘ (fun y => y i) := by
      funext y
      simp only [gaussChar, wave, Function.comp_apply, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul, Complex.ofReal_neg]
      congr 1
      ring
    have hNeg : -(Pi.single i (-t) : Fin n → ℝ) = Pi.single i t := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    apply ContinuousLinearMap.ext
    intro v
    change (marginal M (measurable_pi_apply i)).spectral.bounded (wave t) v = _
    rw [marginalBounded M (measurable_pi_apply i) (waveBB t), ← hChar, hM,
      hNeg, pilotCombination_single, hB.1]
    rfl
  have hLaw (v : H.E) : C.law v = B.law v := by
    let := C.finite v
    let := B.finite v
    apply waveDetermines
    intro t
    rw [← boundedDiag C (waveBB t), ← boundedDiag B (waveBB t), hWave]
  change C.P s = B.P s
  rw [← boundedInd C hs, ← boundedInd B hs]
  apply operatorDiag
  intro v
  rw [boundedDiag C (indBB hs), boundedDiag B (indBB hs), hLaw v]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L : Pilot ι}

/-- The pair of joint meters on the original carrier, with both native
coordinate laws and a common unitary for the joint spectral transport. -/
structure LabJointPilotMeters (A : OscFrame w ι) (L : Pilot ι) where
  ordinary : Spectral x.H Values
  ordinary_axes : ∀ i s, MeasurableSet s →
    ordinary.P {y | y i ∈ s} = (w.freeΦ (A.q (L i))).P s
  physical : Dials A L
  coupling : Unitary x.H x.H
  transport : Transported ordinary physical.joint coupling
  lines : ∀ (i : Fin 10) (t : ℝ) (v : x.H.E),
    w.W (t • A.q (L i)) (coupling v) = coupling (x.F.D (t • A.q (L i)) v)

/-- An exact intertwiner of the native pilot lines transports any
ordinary joint meter to physical dials on the same pilot axes. -/
def labDials_carried (M : Spectral x.H Values)
    (hM : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (w.freeΦ (A.q (L i))).P s)
    (J : Unitary x.H x.H)
    (hJ : ∀ (i : Fin 10) (t : ℝ) (v : x.H.E), w.W (t • A.q (L i)) (J v) = J (x.F.D (t • A.q (L i)) v)) :
    Dials A L where
  joint := (carriedPVM J M).spectral
  read i s hs := by
    change carry J (M.P {y | y i ∈ s}) = (w.Φ (A.q (L i))).P s
    rw [hM i s hs]
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := J.surjective y
    rw [carryAt, ← boundedInd _ hs, ← boundedInd _ hs]
    have hA := (A.skew.1 (L i)).1
    exact (transferBounded (Fields.stone_law (w.ordinary _ hA) (w.physical _ hA) J (hJ i))
      (indBB hs) v).symm

/-- The ordinary meter on the original pilot axes has their exact
ordinary spectral projections and the coherent Gaussian law. -/
theorem labOrdinaryPilotDials_exists (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι) (L : Pilot ι) :
    ∃ M : Spectral x.H Values,
      (∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (w.freeΦ (A.q (L i))).P s) ∧
      ∀ g : ValidAmp, M.law (S.displacement g S.vac) = labPilotCoherentLaw (A.q ∘ L) g := by
  let F : Fin 10 → Amp := A.q ∘ L
  have hF (i : Fin 10) : Amplitude (F i) := (A.skew.1 (L i)).1
  have hIso (i j : Fin 10) : (pairAmp (F i) (F j)).im = 0 := (A.skew.2 (L i) (L j)).1
  obtain ⟨M, hLaw, hEval⟩ := labOrdinaryPilotMeter_exists S hF hIso
  exact ⟨M, fun i _ hs =>
    ordinaryPilot_coordinate M hEval i (Fields.field_ordinary x a S b hx w (hF i)) hs, hLaw⟩

/-- The original installed mode family supplies both joint meters. The
ordinary Gaussian uses its actual Gram, and one finite-direction shear
gauge followed by the field identification transports the full meter. -/
theorem labJointPilotMeters_exists (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (A : OscFrame w ι) (L : Pilot ι) :
    ∃ P : LabJointPilotMeters A L,
      ∀ g : ValidAmp, P.ordinary.law (S.displacement g S.vac) =
        labPilotCoherentLaw (A.q ∘ L) g := by
  let F : Fin 10 → Amp := A.q ∘ L
  have hF (i : Fin 10) : Amplitude (F i) := (A.skew.1 (L i)).1
  obtain ⟨M, hM, hLaw⟩ := labOrdinaryPilotDials_exists a S b hx A L
  obtain ⟨V, hV⟩ := resetGauge_on_finite_directions a b S (fun i => shift (F i))
  let J := V.trans x.J
  have hD : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  have hJ (i : Fin 10) (t : ℝ) (v : x.H.E) :
      w.W (t • A.q (L i)) (J v) = J (x.F.D (t • A.q (L i)) v) := by
    change w.W (t • F i) (x.J (V v)) = x.J (V (x.F.D (t • F i) v))
    have ht : Amplitude (t • F i) := amplitude_smul (t : ℂ) (hF i)
    have hSpan : shift (t • F i) ∈ Submodule.span ℝ (Set.range (fun i => shift (F i))) := by
      change shift ((t : ℂ) • F i) ∈ _
      rw [shift_smul t (hF i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    rw [Fields.field_action x a S b hx w ht, hD, ← hV _ ht hSpan, V.symm_apply_apply]
  exact ⟨⟨M, hM, labDials_carried M hM J hJ, J, carried J M, hJ⟩, hLaw⟩

end QG.Scalar.Laboratory
