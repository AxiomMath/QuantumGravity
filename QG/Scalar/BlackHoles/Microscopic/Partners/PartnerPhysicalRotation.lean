import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalSplit
import QG.Boson.Actions

/-! Physical rotations and spatial parity on the original Fock space.
The reserved partner bands are invariant under each orthogonal action. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

private def spatialFrame (g : Mat3) (hg : spinFrame g) : Space3 ≃ₗ[ℝ] Space3 :=
  LinearEquiv.ofLinearMap g.toEuclideanLin g.transpose.toEuclideanLin
    (by rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mpr hg.1, Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, hg.1, Matrix.toLpLin_one])

private theorem spatialFrame_inner (g : Mat3) (hg : spinFrame g) (p q : Space3) :
    ⟪spatialFrame g hg p, spatialFrame g hg q⟫_ℝ = ⟪p,q⟫_ℝ := by
  have he : g.toEuclideanLin.adjoint = g.transpose.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪g.toEuclideanLin p, g.toEuclideanLin q⟫_ℝ = _
  rw [← LinearMap.adjoint_inner_right, he]
  change ⟪p, (g.transpose.toEuclideanLin.comp g.toEuclideanLin) q⟫_ℝ = _
  rw [← Matrix.toLpLin_mul_same, hg.1, Matrix.toLpLin_one, LinearMap.id_apply]

/-- A proper spatial frame has its literal rest-fixing Lorentz action. -/
def partnerRestFrame (g : Mat3) (hg : spinFrame g) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr (spatialFrame g hg)
  metric p q := by
    change -p.1 * q.1 + ⟪spatialFrame g hg p.2, spatialFrame g hg q.2⟫_ℝ = _
    rw [spatialFrame_inner]
    rfl
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hg.2]
  future := zero_lt_one

variable {c : Constants} (x : Realized c)

/-- The angle-dependent frame action on all physical scalar and TT sectors. -/
def partnerFieldRotation (g : Mat3) : Unitary x.H x.H :=
  if hg : spinFrame g then x.F.boost (partnerRestFrame g hg) else LinearIsometryEquiv.refl ℂ _

theorem partnerFieldRotation_physical (g : Mat3) (hg : spinFrame g) :
    angularFrame x g (partnerFieldRotation x g) :=
  ⟨partnerRestFrame g hg, by simp [partnerRestFrame], fun _ _ => rfl,
    by rw [partnerFieldRotation, dite_eq_left hg]⟩

/-- Spatial inversion leaves the polarization label fixed. -/
def partnerParityAmp (f : Amp) : Amp := fun k => f (-k)

private theorem partnerParityAmp_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (partnerParityAmp f) := by
  have h := Measure.measurePreserving_neg (volume : Measure Space3)
  refine ⟨fun a => (hf.1 a).comp_measurePreserving h, ?_⟩
  filter_upwards [h.quasiMeasurePreserving.ae hf.2] with k hk
  refine ⟨hk.1, hk.2.1, fun j => ?_⟩
  change ∑ i, (k i : ℂ) * f (-k) (tt i j) = 0
  have he := hk.2.2 j
  simpa only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using he

private theorem partnerParityAmp_involutive (f : Amp) :
    partnerParityAmp (partnerParityAmp f) = f := by
  funext k
  change f (- -k) = f k
  rw [neg_neg]

private theorem partnerParityAmp_pair (f g : Amp) :
    pairAmp (partnerParityAmp f) (partnerParityAmp g) = pairAmp f g := by
  unfold pairAmp
  exact integral_neg_eq_self (fun k : Space3 => ∑ a, conj (f k a) * g k a) volume

private theorem partnerFieldParity_exists : ∃ U : Unitary x.H x.H,
    ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (partnerParityAmp f) := by
  let S := visitSectors x
  let f (z : ValidAmp) := S.expVec z.val
  let g (z : ValidAmp) := S.expVec (partnerParityAmp z.val)
  have hg : Total g := by
    rw [totalSpan]
    apply S.expVec_total.mono
    apply Submodule.span_mono
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨partnerParityAmp z, partnerParityAmp_valid hz⟩, by simp only [g, partnerParityAmp_involutive]⟩
  have he : Matrix.gram ℂ f = Matrix.gram ℂ g := by
    ext z w
    simp only [Matrix.gram_apply, f, g, S.coherent_pair z.property w.property,
      S.coherent_pair (partnerParityAmp_valid z.property) (partnerParityAmp_valid w.property),
      partnerParityAmp_pair]
  obtain ⟨U, hU⟩ := totalEquiv S.total hg he
  refine ⟨U, fun z hz => ?_⟩
  simpa only [g, S, visitSectors_expVec x z hz,
    visitSectors_expVec x (partnerParityAmp z) (partnerParityAmp_valid hz)] using hU ⟨z,hz⟩

/-- Spatial parity on the complete original Fock space. -/
def partnerFieldParity : Unitary x.H x.H := (partnerFieldParity_exists x).choose

theorem partnerFieldParity_expVec (f : Amp) (hf : Amplitude f) :
    partnerFieldParity x (x.F.expVec f) = x.F.expVec (partnerParityAmp f) :=
  (partnerFieldParity_exists x).choose_spec f hf

theorem partnerFieldParity_symm : (partnerFieldParity x).symm = partnerFieldParity x := by
  have h : ∀ v, partnerFieldParity x (partnerFieldParity x v) = v := by
    let S := visitSectors x
    have he : (partnerFieldParity x).trans (partnerFieldParity x) =
        LinearIsometryEquiv.refl ℂ x.H.E := by
      apply unitaryOnTotal S.total
      rintro ⟨f, hf⟩
      rw [show S.expVec f = x.F.expVec f from visitSectors_expVec x f hf]
      change partnerFieldParity x (partnerFieldParity x (x.F.expVec f)) = x.F.expVec f
      rw [partnerFieldParity_expVec x f hf, partnerFieldParity_expVec x _ (partnerParityAmp_valid hf)]
      rw [partnerParityAmp_involutive]
    intro v
    exact DFunLike.congr_fun he v
  ext v
  apply (partnerFieldParity x).injective
  rw [LinearIsometryEquiv.apply_symm_apply, h]

end QG.Scalar.Microscopic
