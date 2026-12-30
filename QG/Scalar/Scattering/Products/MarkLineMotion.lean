import QG.Scalar.Scattering.Radial.MarkMotion
import QG.Boson.Covariance
import QG.Boson.Boundary

/-! Transport of the strong vacuum derivative under the cut-field symmetries. -/

noncomputable section
open Filter
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private sign_smul space_smul from QG.Boson.WhiteActions

private theorem cut_W_sign {c : Constants} {H : Hilbert} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.sign (A.W S B f v) = A.W S B (signAmp f) (S.sign v) := by
  rw [Shear.W_apply, Shear.W_apply, S.sign_displacement hf, shift_sign hf]
  exact congrArg (S.displacement _) ((A.form (shift f)).action_unitary S B B _ _ _
    S.sign_vac S.sign_M (A.fourier_invariant A.sign_invariant (shift f)) _ v)

private theorem cut_W_mate {c : Constants} {H : Hilbert} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.mate (A.W S B f v) = A.W S B (realMate f) (S.mate v) := by
  rw [Shear.W_apply, Shear.W_apply, S.mate_displacement hf, shift_mate hf]
  let P := A.form (shift f)
  let T (t : ℝ) : Unitary H H := S.mateEquiv.trans ((P.action S B t).trans S.mateEquiv)
  refine congrArg (S.displacement _) (P.action_covariant S B B
    (A.form (-signFrame (shift f))) signFrame S.mate T Complex.conjCLE.toContinuousLinearMap
    S.mateEquiv.surjective S.mateEquiv.isometry S.mate_vac S.mate_M S.anti ?_ ?_ _ v)
  · intro t w
    change S.mate (P.action S B t (S.mate (S.mate w))) = _
    rw [S.mate_sq]
  · intro u
    change conj (Complex.I * (A.form (shift f)).fourier u) = _
    rw [A.fourier_invariant A.sign_invariant, A.fourier_neg]

variable {c : Constants} {x : Realized c} (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
/-- A covariant vacuum line has a covariant derivative under the real action. -/
theorem markLine_of_covariance (d : Amp → x.H.E)
    (h : ∀ g, Amplitude g → HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (d g) 0)
    (M : RadialMotion)
    (hc : ∀ g, Amplitude g → ∀ t : ℝ,
      M.act x (A.W S B (t • g) S.vac) = A.W S B (t • M.label g) S.vac) :
    ∀ g, Amplitude g → M.act x (d g) = d (M.label g) := by
  intro g hg
  have hd := (M.realAction x).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 (h g hg)
  change HasDerivAt (fun t : ℝ => M.realAction x (A.W S B (t • g) S.vac))
    (M.realAction x (d g)) 0 at hd
  simp only [RadialMotion.realAction_apply] at hd
  have hd' := hd.congr_of_eventuallyEq (Eventually.of_forall fun t => (hc g hg t).symm)
  exact hd'.unique (h _ (M.label_valid hg))

theorem markLine_sign (hx : x.θ.boundary = A.boundary S B) (d : Amp → x.H.E)
    (h : ∀ g, Amplitude g → HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (d g) 0) :
    ∀ g, Amplitude g → RadialMotion.sign.act x (d g) = d (RadialMotion.sign.label g) := by
  apply markLine_of_covariance A S B d h .sign
  intro g hg t
  have ht : Amplitude (t • g) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_smul _ hg
  have he : signAmp (t • g) = t • signAmp g := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), sign_smul]
  change x.θ.boundary.symmetry.sign (A.W S B (t • g) S.vac) = A.W S B (t • signAmp g) S.vac
  rw [hx]
  change S.sign (A.W S B (t • g) S.vac) = A.W S B (t • signAmp g) S.vac
  rw [cut_W_sign A S B ht, S.sign_vac, he]

theorem markLine_mate (hx : x.θ.boundary = A.boundary S B) (d : Amp → x.H.E)
    (h : ∀ g, Amplitude g → HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (d g) 0) :
    ∀ g, Amplitude g → RadialMotion.mate.act x (d g) = d (RadialMotion.mate.label g) := by
  apply markLine_of_covariance A S B d h .mate
  intro g hg t
  have ht : Amplitude (t • g) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_smul _ hg
  have he : realMate (t • g) = t • realMate g := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      mate_smul_apply, Complex.conj_ofReal]
  change x.θ.boundary.symmetry.mate (A.W S B (t • g) S.vac) = A.W S B (t • realMate g) S.vac
  rw [hx]
  change S.mate (A.W S B (t • g) S.vac) = A.W S B (t • realMate g) S.vac
  rw [cut_W_mate A S B ht, S.mate_vac, he]

theorem markLine_space (hx : x.θ.boundary = A.boundary S B) (d : Amp → x.H.E)
    (h : ∀ g, Amplitude g → HasDerivAt (fun t : ℝ => A.W S B (t • g) S.vac) (d g) 0) (y : Space3) :
    ∀ g, Amplitude g → (RadialMotion.spatial y).act x (d g) = d ((RadialMotion.spatial y).label g) := by
  apply markLine_of_covariance A S B d h (.spatial y)
  intro g hg t
  have ht : Amplitude (t • g) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact amplitude_smul _ hg
  have he : spaceAmp y (t • g) = t • spaceAmp y g := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), space_smul]
  change freeTranslation x (0,y) (A.W S B (t • g) S.vac) = A.W S B (t • spaceAmp y g) S.vac
  unfold freeTranslation Realized.F
  rw [hx]
  change (S.fock c.hbar).charge.bounded (character c.hbar (0,y)) (A.W S B (t • g) S.vac) = _
  rw [← (freeOrbit (S.fock c.hbar) c.quantum).spectral, A.space_W S B y ht,
    S.space_vac c.quantum y, he]

end QG.Scalar.Scattering
