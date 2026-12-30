import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift
import QG.Canonical.Copies
import QG.Boson.Actions

/-! Second quantization of the tested aperture transfer in the supplied physical factors. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private def fockSectors {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem fock_expVec_eq {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f : Amp} (hf : Amplitude f) : F.expVec f = (fockSectors F).expVec f := by
  apply (fockSectors F).ext
  intro n
  exact (F.exponential f hf n).trans ((fockSectors F).exponential hf n).symm

private theorem fock_expVec_congr {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (he : f =ᵐ[volume] g) :
    F.expVec f = F.expVec g := by
  rw [fock_expVec_eq F hf, fock_expVec_eq F hg]
  exact (fockSectors F).expVec_congr hf hg he

private theorem fock_coherent_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) := by
  rw [fock_expVec_eq F hf, fock_expVec_eq F hg]
  exact (fockSectors F).coherent_pair hf hg

private theorem fock_coherent_entry {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f g a : Amp} (hf : Amplitude f) (hg : Amplitude g) (ha : Amplitude a) :
    ⟪F.expVec f, F.D a (F.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f g - pairAmp a a / 2 + (pairAmp f a - pairAmp a g)) := by
  rw [F.ordinary _ _ ha hg, inner_smul_right, fock_coherent_pair F hf (amplitude_add ha hg),
    ← Complex.exp_add, pair_add_right ha hg hf]
  congr 1
  ring

/-- The five physical channels are independent Fock copies with an actual spectator split. -/
structure PhysicalSplit {H P K : Hilbert} (arms : Fin 5 → Channel K H) (spare : Channel K P) where
  optical : Hilbert
  factor : Fin 5 → Channel optical H
  copies : QG.Canonical.Copies factor
  split : Split optical P K
  arm_pull : ∀ a A, (arms a).pull A = split.left.pull ((factor a).pull A)
  spare_pull : ∀ C, spare.pull C = split.right.pull C

section Physical

variable {H P K N : Hilbert} {hbar : ℝ} (F : Fock H hbar)
  {arms : Fin 5 → Channel K H} {spare : Channel K P} (B : PhysicalSplit arms spare)

def PhysicalSplit.tensor (v : Fin 5 → H.E) (z : P.E) : K.E :=
  B.split.pair (B.copies.tensor v) z

theorem PhysicalSplit.tensor_inner (v w : Fin 5 → H.E) (z t : P.E) :
    ⟪B.tensor v z, B.tensor w t⟫_ℂ = (∏ a, ⟪v a, w a⟫_ℂ) * ⟪z, t⟫_ℂ := by
  rw [PhysicalSplit.tensor, PhysicalSplit.tensor, B.split.inner, B.copies.pairing]

theorem PhysicalSplit.tensor_spare (C : Op P) (v : Fin 5 → H.E) (z : P.E) :
    spare.pull C (B.tensor v z) = B.tensor v (C z) := by
  rw [PhysicalSplit.tensor, PhysicalSplit.tensor, B.spare_pull, B.split.second]

theorem PhysicalSplit.tensor_arms (A : Fin 5 → Op H) (v : Fin 5 → H.E) (z : P.E) :
    (List.ofFn fun a => (arms a).pull (A a)).prod (B.tensor v z) =
      B.tensor (fun a => A a (v a)) z := by
  simp only [PhysicalSplit.tensor, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_apply_eq_comp, one_apply_eq_self, B.arm_pull, B.split.first, B.copies.act]
  congr 2
  funext a
  fin_cases a <;> rfl

variable (J : Split H P N) {V : Submodule ℂ OneParticle}

private theorem fiveArmInner (A : V →ₗᵢ[ℂ] FiveArms) (v w : V) :
    (∑ a, ⟪A v a, A w a⟫_ℂ) = ⟪v, w⟫_ℂ := by
  have h := LinearIsometry.inner_map_map (𝕜 := ℂ) (E' := FiveArms) A v w
  simpa only [PiLp.inner_apply] using h

def sourceCoherent (p : V × P.E) : N.E :=
  J.pair (F.expVec (frameRep (p.1 : OneParticle))) p.2

def outputCoherent (A : V →ₗᵢ[ℂ] FiveArms) (p : V × P.E) : K.E :=
  B.tensor (fun a => F.expVec (frameRep (A p.1 a))) p.2

private theorem sourceCoherent_inner (p q : V × P.E) :
    ⟪sourceCoherent F J p, sourceCoherent F J q⟫_ℂ =
      Complex.exp ⟪p.1, q.1⟫_ℂ * ⟪p.2, q.2⟫_ℂ := by
  have h := fock_coherent_pair F (rep_valid (p.1 : OneParticle)) (rep_valid (q.1 : OneParticle))
  rw [rep_pair (p.1 : OneParticle) (q.1 : OneParticle)] at h
  unfold sourceCoherent
  rw [J.inner, h]
  rfl

private theorem outputCoherent_inner (A : V →ₗᵢ[ℂ] FiveArms) (p q : V × P.E) :
    ⟪outputCoherent F B A p, outputCoherent F B A q⟫_ℂ =
      Complex.exp ⟪p.1, q.1⟫_ℂ * ⟪p.2, q.2⟫_ℂ := by
  have h (a : Fin 5) := fock_coherent_pair F (rep_valid (A p.1 a)) (rep_valid (A q.1 a))
  simp only [rep_pair] at h
  unfold outputCoherent
  rw [B.tensor_inner]
  simp only [h]
  rw [← Complex.exp_sum, fiveArmInner A p.1 q.1]

private theorem coherent_gram (A : V →ₗᵢ[ℂ] FiveArms) :
    Matrix.gram ℂ (sourceCoherent F J : V × P.E → N.E) = Matrix.gram ℂ (outputCoherent F B A) := by
  ext p q
  change ⟪sourceCoherent F J p, sourceCoherent F J q⟫_ℂ =
    ⟪outputCoherent F B A p, outputCoherent F B A q⟫_ℂ
  exact (sourceCoherent_inner F J p q).trans (outputCoherent_inner F B A p q).symm

abbrev CoherentSector (V : Submodule ℂ OneParticle) :=
  closedSpan (sourceCoherent F J : V × P.E → N.E)

def coherentColumn (p : V × P.E) : CoherentSector F J V :=
  column (sourceCoherent F J) p

/-- The passive Fock isometry on the tested coherent sector, with the physical spectator retained. -/
def coherent (A : V →ₗᵢ[ℂ] FiveArms) : CoherentSector F J V →ₗᵢ[ℂ] K.E :=
  closedSpanIsometry (coherent_gram F B J A)

theorem coherent_on_column (A : V →ₗᵢ[ℂ] FiveArms) (p : V × P.E) :
    coherent F B J A (coherentColumn F J p) = outputCoherent F B A p :=
  closedSpanIsometry_column (coherent_gram F B J A) p

theorem sourceCoherent_zero (z : P.E) :
    sourceCoherent F J ((0 : V), z) = J.pair F.o z := by
  unfold sourceCoherent Fock.o
  rw [fock_expVec_congr F (rep_valid ((0 : V) : OneParticle)) zero_amplitude realFrame_rep_zero]

theorem outputCoherent_zero (A : V →ₗᵢ[ℂ] FiveArms) (z : P.E) :
    outputCoherent F B A (0, z) = B.tensor (fun _ => F.o) z := by
  unfold outputCoherent
  rw [A.map_zero]
  congr 2
  funext a
  exact fock_expVec_congr F (rep_valid (0 : OneParticle)) zero_amplitude realFrame_rep_zero

private theorem passive_vacuum_column (A : V →ₗᵢ[ℂ] FiveArms) (h : Fin 5 → Amp)
    (hh : ∀ a, Amplitude (h a))
    (ho : ∀ f, ⟪A f, WithLp.toLp 2 (fun a => point (hh a))⟫_ℂ = 0)
    (p q : V × P.E) :
    ⟪outputCoherent F B A p,
      (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (h a)))).prod
        (outputCoherent F B A q)⟫_ℂ =
    (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) *
      ⟪coherentColumn F J p, coherentColumn F J q⟫_ℂ := by
  have hleft (f : V) : (∑ a, pairAmp (frameRep (A f a)) (h a)) = 0 := by
    refine Eq.trans ?_ (ho f)
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro a _
    change pairAmp (frameRep (A f a)) (h a) = ⟪A f a, point (hh a)⟫_ℂ
    rw [← rep_pair (A f a) (point (hh a))]
    exact (realFrame_pair_congr EventuallyEq.rfl (frameRep_ampLp (hh a))).symm
  have hright (f : V) : (∑ a, pairAmp (h a) (frameRep (A f a))) = 0 := by
    calc
      _ = conj (∑ a, pairAmp (frameRep (A f a)) (h a)) := by simp only [map_sum, pair_conj]
      _ = 0 := by rw [hleft, map_zero]
  change ⟪outputCoherent F B A p, _⟫_ℂ =
    _ * ⟪sourceCoherent F J p, sourceCoherent F J q⟫_ℂ
  simp only [outputCoherent, B.tensor_arms, B.tensor_inner, unitaryOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    fock_coherent_entry F (rep_valid _) (rep_valid _) (hh _)]
  rw [← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    hleft, hright, sub_self, add_zero]
  have hP : (∑ a, pairAmp (frameRep (A p.1 a)) (frameRep (A q.1 a))) = ⟪p.1, q.1⟫_ℂ := by
    calc
      _ = ∑ a, ⟪A p.1 a, A q.1 a⟫_ℂ := Finset.sum_congr rfl fun a _ => rep_pair (A p.1 a) (A q.1 a)
      _ = _ := fiveArmInner A p.1 q.1
  simp only [pair_norm_sq (hh _), ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Finset.sum_div,
    sourceCoherent_inner, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    ← mul_assoc, ← Complex.exp_add, hP]
  congr 2
  ring

/-- An arbitrary vector in the incident coherent sector sees vacuum in every orthogonal output direction. -/
theorem passiveVacuum (A : V →ₗᵢ[ℂ] FiveArms) (h : Fin 5 → Amp) (hh : ∀ a, Amplitude (h a))
    (ho : ∀ f, ⟪A f, WithLp.toLp 2 (fun a => point (hh a))⟫_ℂ = 0)
    (v w : CoherentSector F J V) :
    ⟪coherent F B J A v, (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (h a)))).prod
      (coherent F B J A w)⟫_ℂ =
      (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) * ⟪v, w⟫_ℂ := by
  let U := (coherent F B J A).toContinuousLinearMap
  let D := (List.ofFn fun a => (arms a).pull (unitaryOp (F.D (h a)))).prod
  let c : ℂ := Real.exp (-(∑ a, normAmp (h a)^2)/2)
  have ht : Total (coherentColumn F J : V × P.E → CoherentSector F J V) := column_total _
  have he : U.adjoint.comp (D.comp U) = c • ContinuousLinearMap.id ℂ (CoherentSector F J V) := by
    apply onTotal ht
    intro q
    apply eqByTotal ht
    intro p
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    change ⟪coherent F B J A (coherentColumn F J p), D (coherent F B J A (coherentColumn F J q))⟫_ℂ =
      c * ⟪coherentColumn F J p, coherentColumn F J q⟫_ℂ
    rw [coherent_on_column, coherent_on_column]
    exact passive_vacuum_column F B J A h hh ho p q
  have hew := congrArg (fun z => ⟪v, z⟫_ℂ) (DFunLike.congr_fun he w)
  change ⟪U v, D (U w)⟫_ℂ = c * ⟪v, w⟫_ℂ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    smul_apply, ContinuousLinearMap.id_apply, inner_smul_right] using hew

end Physical
end QG.Scalar.Barriers.ApertureCoherentLift
