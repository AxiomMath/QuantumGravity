import QG.Scalar.Scattering.DatedPackets.DatedGapJoin
import QG.Scalar.Scattering.DatedPackets.DatedGapFirst

/-! Both orientations of the tensor join on a specified pair of
incoming slots. The gap has the same coefficient in both orders. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Boson.TensorTests

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
    {B T : Op x.H} {cut : ShearCut} {D : RareGapCut}

/-- Linear combination of the two ordered shear joins and one gap adjoint. -/
def datedTensorVector (p : Packets x) (S : Sectors x.H) (T B : Op x.H)
    (l m w : ℂ) (f g : Amp) : x.H.E :=
  let a := orderedPure (p.single f) (p.single g)
  let b := orderedPure (p.single g) (p.single f)
  l • (orderedOpening S T).adjoint a + m • (orderedOpening S T).adjoint b +
    w • B.adjoint ((orderedSplit S 1 1).adjoint a)

/-- One ordered fibre including the two daughter amplitudes. -/
def datedTensorFibre (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L : ℝ) (α β : ℂ) (f g : Amp) (d a b : Axis × Axis) (k y : Space3) : ℂ :=
  fastTensorKernel c cut D a b d α β L (y,k-y) * f y (tt a.1 a.2) * g (k-y) (tt b.1 b.2)

/-- The component integrals are kept separately for the next
spectator and the conjugating free flight. -/
def DatedTensorWave (x : Realized c) (cut : ShearCut) (D : RareGapCut)
    (L : ℝ) (α γ β : ℂ) (f g : Amp) (v : x.H.E) : Prop :=
  (∀ᵐ q ∂volume, x.F.wave 1 v q (fun _ => sc) = 0) ∧
  ∀ d : Axis × Axis, ∀ᵐ q : Shell 1 ∂volume,
    let F := datedTensorFibre c cut D L α β f g d
    let G := datedTensorFibre c cut D L γ β g f d
    x.F.wave 1 v q (fun _ => tt d.1 d.2) =
      (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ y, F a b (q 0) y) +
        (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ y, G a b (q 0) y) ∧
      ∀ a b, Integrable (F a b (q 0)) ∧ Integrable (G a b (q 0))

private def shearTerm (c : Constants) (cut : ShearCut)
    (f g : Amp) (d a b : Axis × Axis) (z : Space3 × Space3) : ℂ :=
  (rareShearFilter cut 1 z : ℂ) * fastTensorShear c a b d z *
    f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2)

private theorem split_fibre (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (α β : ℂ) (f g : Amp) (d a b : Axis × Axis) (k : Space3)
    (hA : Integrable (fun y => shearTerm c cut f g d a b (y,k-y)))
    (hB : Integrable (fun y => datedGapJoin c cut D d f g a b (y,k-y))) :
    let F := datedTensorFibre c cut D 1 α β f g d a b k
    (∫ y, F y) = α * (∫ y, shearTerm c cut f g d a b (y,k-y)) +
      β * (∫ y, datedGapJoin c cut D d f g a b (y,k-y)) ∧ Integrable F := by
  intro F
  have he : F = fun y => α * shearTerm c cut f g d a b (y,k-y) +
      β * datedGapJoin c cut D d f g a b (y,k-y) := by
    funext y
    simp only [F, datedTensorFibre, fastTensorKernel, shearTerm, datedGapJoin, add_mul, mul_assoc]
  rw [he, integral_add (hA.const_mul α) (hB.const_mul β),
    integral_const_mul, integral_const_mul]
  exact ⟨rfl,(hA.const_mul α).add (hB.const_mul β)⟩

open private crossingAppend crossingAppend_apply from QG.Scalar.Scattering.Products.OrderedCrossing

private theorem datedTensor_mark (p : Packets x) (hF : x.F = S.fock c.hbar)
    (j : MarkKind) {f : Amp} (hf : Amplitude f) (hT : TensorOnly f) :
    p.single (fun k a => datedFlightMark j a * f k a) =
      datedFlightMark j (tt 0 0) • p.single f := by
  rw [← single_smul p hf]
  apply (single_eq_iff p (datedFlight_mark p S hF j hf).1 (amplitude_smul _ hf)).mpr
  filter_upwards [hT] with k hk
  funext a
  rcases a with ⟨i,l⟩ | ⟨⟩
  · cases j <;> simp [datedFlightMark, tt, sc]
  · change datedFlightMark j sc * f k sc = datedFlightMark j (tt 0 0) * f k sc
    rw [hk, mul_zero, mul_zero]

/-- The actual ordered pair in the triple formula, before adjoining
its spectator. The lower-triangular mark product uses the reverse order. -/
theorem datedTensor_vector (p : Packets x) (hF : x.F = S.fock c.hbar)
    (T B : Op x.H) {n : ℕ} (j : Fin n → MarkKind) (g : Fin n → Amp)
    (hg : ∀ i, Amplitude (g i)) (ht : ∀ i, TensorOnly (g i)) (i l : Fin n) :
    let u := fun i => p.single (g i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * g i k a)
    let s := fun i => datedFlightMark (j i) (tt 0 0)
    datedFlightJoinVector S T u r i l -
      (2 : ℂ)⁻¹ • B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (u i) (u l))) =
      datedTensorVector p S T B (-Complex.I * s i) (if l < i then -(s l * s i) else 0)
        (-(2 : ℂ)⁻¹) (g i) (g l) := by
  intro u r s
  have hr (k) : r k = s k • u k := datedTensor_mark p hF (j k) (hg k) (ht k)
  have hp (a b : x.H.E) (l m : ℂ) :
      orderedPure (l • a) (m • b) = (l*m) • orderedPure a b := by
    rw [← crossingAppend_apply, map_smul, crossingAppend_apply, ← orderedInsert_apply,
      map_smul, orderedInsert_apply, smul_smul]
  have hs (a b : x.H.E) (l : ℂ) : orderedPure (l • a) b = l • orderedPure a b := by
    simpa only [one_smul, mul_one] using hp a b l 1
  dsimp only [datedFlightJoinVector, datedTensorVector]
  rw [hr i, hr l, hs, hp, map_smul, map_smul, smul_smul]
  split <;> simp only [u, sub_eq_add_neg, neg_smul, zero_smul, neg_zero]

end QG.Scalar.Scattering
