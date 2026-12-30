import QG.Scalar.Scattering.Radial.MarkMotion
import QG.Scalar.Scattering.Products.MarkComplex
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! Equivariance of the single-particle injection and of its complex mark extension. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest
open private space_character_product sign_smul space_smul from QG.Boson.WhiteActions
open private single_wave_others from QG.Scalar.Scattering.Products.SingleRange
open private realAmplitude_valid imagAmplitude_valid from QG.Scalar.Scattering.Products.MarkComplex
open private transform_mate from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame

variable {c : Constants} {x : Realized c}

namespace RadialMotion

private theorem act_expVec (M : RadialMotion) {g : Amp} (hg : Amplitude g) :
    M.act x (x.F.expVec g) = x.F.expVec (M.label g) := by
  cases M with
  | sign => exact x.θ.boundary.symmetry.onSign g hg
  | mate => exact x.θ.boundary.symmetry.onMate g hg
  | rotate A _ => exact x.F.helicity A g hg
  | spatial y =>
    change x.F.charge.bounded (character c.hbar (0, y)) (x.F.expVec g) =
      x.F.expVec (spaceAmp y g)
    apply wave_extensionality x.F
    intro n
    filter_upwards [fock_charge_bounded_wave x.F (charBB c.hbar (0, y)) (x.F.expVec g) n,
      x.F.exponential g hg n, x.F.exponential _ (space_valid y hg) n] with k hc hg' hspace
    rw [hc, hg', hspace]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, exponentialSector, spaceAmp, Finset.prod_mul_distrib,
      space_character_product c.quantum, mul_div_assoc]

private theorem single_coherent_projection (p : Packets x) {g : Amp} (hg : Amplitude g) :
    x.F.number.P {1} (x.F.expVec g) = p.single g := by
  apply wave_extensionality x.F
  intro n
  have hCount : ∀ᵐ k ∂volume, x.F.wave n (x.F.number.P {1} (x.F.expVec g)) k =
      if n = 1 then x.F.wave n (x.F.expVec g) k else 0 := by
    simpa only [Set.mem_singleton_iff, Nat.cast_eq_one] using
      x.F.count {1} (measurableSet_singleton 1) n (x.F.expVec g)
  by_cases hn : n = 1
  · subst n
    filter_upwards [hCount, x.F.exponential g hg 1, single_wave p hg] with k hCount hExp hSingle
    rw [hCount, ite_eq_left rfl, hExp, hSingle]
    funext i
    simp [exponentialSector, oneBody]
  · filter_upwards [hCount, single_wave_others p hg n hn] with k hCount hSingle
    rw [hCount, ite_eq_right hn, hSingle, Pi.zero_apply]

theorem single (M : RadialMotion) (p : Packets x) {g : Amp} (hg : Amplitude g) :
    M.act x (p.single g) = p.single (M.label g) := by
  rw [← single_coherent_projection p hg, ← single_coherent_projection p (M.label_valid hg),
    ← M.number_commute (measurableSet_singleton 1) (x.F.expVec g), M.act_expVec hg]

private theorem act_complex_smul (M : RadialMotion) (a : ℂ) (u : x.H.E) :
    M.act x (a • u) = M.scalar a • M.act x u := by
  cases M with
  | sign => exact map_smul x.θ.boundary.symmetry.sign a u
  | mate => exact (QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry).map_smulₛₗ a u
  | spatial y => exact map_smul (freeTranslation x (0, y)) a u
  | rotate A _ => exact map_smul (x.F.boost A) a u

private theorem act_real_smul (M : RadialMotion) (a : ℝ) (u : x.H.E) :
    M.act x (a • u) = a • M.act x u := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    act_complex_smul, M.scalar_real]

private theorem label_add (M : RadialMotion) (f g : Amp) :
    M.label (f + g) = M.label f + M.label g := by
  cases M with
  | sign => exact sign_add f g
  | mate => exact mate_add_apply f g
  | spatial y => exact space_add y f g
  | rotate A _ => exact map_add (QG.Scalar.Geometry.transformAmpLinear A) f g

private theorem label_smul (M : RadialMotion) (a : ℂ) (f : Amp) :
    M.label (a • f) = M.scalar a • M.label f := by
  cases M with
  | sign => exact sign_smul a f
  | mate => exact mate_smul_apply a f
  | spatial y => exact space_smul y a f
  | rotate A _ => exact map_smul (QG.Scalar.Geometry.transformAmpLinear A) a f

private theorem label_sub (M : RadialMotion) (f g : Amp) :
    M.label (f - g) = M.label f - M.label g :=
  eq_sub_of_add_eq (by simpa only [sub_add_cancel] using (M.label_add (f - g) g).symm)

private theorem label_mate (M : RadialMotion) {g : Amp} (hg : Amplitude g) :
    M.label (realMate g) =ᵐ[volume] realMate (M.label g) := by
  cases M with
  | sign => exact EventuallyEq.of_eq (sign_mate g).symm
  | mate => rfl
  | spatial y => exact EventuallyEq.of_eq (space_mate y g).symm
  | rotate A hA => exact (transform_mate A hA hg).symm

private theorem label_real (M : RadialMotion) {g : Amp} (hg : Amplitude g) :
    M.label (realAmplitude g) =ᵐ[volume] realAmplitude (M.label g) := by
  simp only [realAmplitude, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal, label_smul, M.scalar_real, label_add]
  exact (EventuallyEq.rfl.add (M.label_mate hg)).const_smul _

private theorem label_imag (M : RadialMotion) {g : Amp} (hg : Amplitude g) :
    M.label (imagAmplitude g) =ᵐ[volume]
      M.scalar (-Complex.I / 2) • (M.label g - realMate (M.label g)) := by
  simp only [imagAmplitude, label_smul, label_sub]
  exact (EventuallyEq.rfl.sub (M.label_mate hg)).const_smul _

end RadialMotion

private theorem markComponent_motion (M : RadialMotion) (d : Amp → x.H.E)
    (hNeg : ∀ g, Amplitude g → d (-g) = -d g)
    (hm : ∀ g, Amplitude g → M.act x (d g) = d (M.label g)) (j : MarkKind)
    {g : Amp} (hg : Amplitude g) :
    M.act x (markComponent j d g) = markComponent j d (M.label g) := by
  have hImag : M.act x ((-Complex.I) • d (Complex.I • g)) =
      (-Complex.I) • d (Complex.I • M.label g) := by
    rw [M.act_complex_smul, hm _ (amplitude_smul _ hg), M.label_smul]
    cases M <;> simp only [RadialMotion.scalar, RingHom.id_apply, map_neg, Complex.conj_I, neg_neg]
    rw [neg_smul, hNeg _ (amplitude_smul _ (RadialMotion.mate.label_valid hg)), smul_neg, neg_smul]
  cases j with
  | real => exact hm g hg
  | imaginary => exact hImag
  | both => simp only [markComponent, M.act_real_smul, M.act_add, hm g hg, hImag]

private theorem markComponent_congr_ae (d : Amp → x.H.E)
    (he : ∀ f g, Amplitude f → Amplitude g → f =ᵐ[volume] g → d f = d g)
    (j : MarkKind) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : f =ᵐ[volume] g) : markComponent j d f = markComponent j d g := by
  have hImag := he _ _ (amplitude_smul Complex.I hf) (amplitude_smul Complex.I hg)
    (h.const_smul Complex.I)
  cases j <;> simp only [markComponent, he _ _ hf hg h, hImag]

private theorem markComponent_neg (d : Amp → x.H.E)
    (hNeg : ∀ g, Amplitude g → d (-g) = -d g) (j : MarkKind) {g : Amp}
    (hg : Amplitude g) : markComponent j d (-g) = -markComponent j d g := by
  cases j with
  | real => exact hNeg g hg
  | imaginary => simp only [markComponent, smul_neg, hNeg _ (amplitude_smul _ hg)]
  | both =>
    simp only [markComponent, smul_neg, hNeg _ hg, hNeg _ (amplitude_smul _ hg)]
    conv_rhs => rw [← smul_neg]
    congr 1
    abel

theorem markComplex_motion (M : RadialMotion) (d : Amp → x.H.E)
    (hl : ∀ f g, Amplitude f → Amplitude g → ∀ a : ℝ, d (a • f + g) = a • d f + d g)
    (he : ∀ f g, Amplitude f → Amplitude g → f =ᵐ[volume] g → d f = d g)
    (hm : ∀ g, Amplitude g → M.act x (d g) = d (M.label g)) (j : MarkKind) {g : Amp}
    (hg : Amplitude g) :
    M.act x (markComplex j d g) = markComplex j d (M.label g) := by
  have hZero : d 0 = 0 := by
    have h := hl 0 0 zero_amplitude zero_amplitude 1
    simp only [one_smul, add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (d 0)).symm)
  have hNeg (f : Amp) (hf : Amplitude f) : d (-f) = -d f := by
    simpa only [neg_one_smul, add_zero, hZero] using hl f 0 hf zero_amplitude (-1)
  have hgR := realAmplitude_valid hg
  have hgI := imagAmplitude_valid hg
  have hMR := realAmplitude_valid (M.label_valid hg)
  have hMI := imagAmplitude_valid (M.label_valid hg)
  have hReal := markComponent_congr_ae d he j (M.label_valid hgR) hMR (M.label_real hg)
  simp only [markComplex, M.act_add, M.act_complex_smul, markComponent_motion M d hNeg hm j hgR,
    markComponent_motion M d hNeg hm j hgI, hReal]
  congr 1
  have hImag := M.label_imag hg
  cases M
  case mate =>
    have hCoeff : RadialMotion.mate.scalar (-Complex.I / 2) = -(-Complex.I / 2) := by
      change conj (-Complex.I / 2) = _
      have hTwo : conj (2 : ℂ) = 2 := by
        simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
      simp only [map_div₀, map_neg, Complex.conj_I, hTwo, neg_div, neg_neg]
    rw [hCoeff, neg_smul, ← imagAmplitude] at hImag
    rw [markComponent_congr_ae d he j (RadialMotion.mate.label_valid hgI)
      (amplitude_neg hMI) hImag, markComponent_neg d hNeg j hMI]
    simp [RadialMotion.scalar, Complex.conj_I]
  all_goals
    exact congrArg (Complex.I • ·)
      (markComponent_congr_ae d he j (RadialMotion.label_valid _ hgI) hMI hImag)

end QG.Scalar.Scattering
