import QG.Scalar.BlackHoles.Binding.Occupation.RadialActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedDyadicTiles
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Scalar.BlackHoles.Binding.Receipts.FreshNumber
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Two full copies of the original field carried by alternating radial shells.
The physical sign, conjugate momentum reversal and proper rotations all act
componentwise, with the complete transverse multiplicities. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedResidualSplit

open QG.Scalar.Records (swapLegs transportSplit)
open OccupiedDyadicTiles (even odd)
open private coherent_inner coherent_ext coherent_total from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private pair_total_of_total from QG.Scalar.BlackHoles.Binding.Receipts.FreshNumber

set_option maxHeartbeats 1000000

def join (f g : Amp) : Amp := even.move f + odd.move g

theorem valid {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Amplitude (join f g) :=
  amplitude_add (even.valid hf) (odd.valid hg)

private theorem apart (f g : Amp) : pairAmp (even.move f) (odd.move g) = 0 := by
  unfold pairAmp
  apply integral_eq_zero_of_ae
  filter_upwards [even.supported f, odd.supported g] with k hf hg
  by_cases hk : k ∈ OccupiedDyadicTiles.band
  · simp [hg (notMem_compl_iff.mpr hk)]
  · simp [hf hk]

theorem pair {f g p q : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hp : Amplitude p) (hq : Amplitude q) :
    pairAmp (join f g) (join p q) = pairAmp f p + pairAmp g q := by
  have h : pairAmp (odd.move g) (even.move p) = 0 := by
    rw [← pair_conj, apart, map_zero]
  rw [join, join, pair_add_left (even.valid hf) (odd.valid hg) (amplitude_add (even.valid hp) (odd.valid hq)),
    pair_add_right (even.valid hp) (odd.valid hq) (even.valid hf),
    pair_add_right (even.valid hp) (odd.valid hq) (odd.valid hg),
    apart, h, add_zero, zero_add, even.pair hf hp, odd.pair hg hq]

variable {c : Constants} (x : Realized c)

private theorem total : Total (fun p : ValidAmp × ValidAmp => x.F.expVec (join p.1 p.2)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coherent_total x)).mono
  apply Submodule.span_mono
  rintro _ ⟨f,rfl⟩
  let u : ValidAmp := ⟨even.back f, even.back_valid f.property⟩
  let v : ValidAmp := ⟨odd.back f, odd.back_valid f.property⟩
  refine ⟨(u,v), coherent_ext x (valid u.property v.property) f.property ?_⟩
  filter_upwards [even.move_back f, odd.move_back f] with k hk hk'
  change even.move (even.back f) k + odd.move (odd.back f) k = f.val k
  rw [hk,hk']
  by_cases h : k ∈ OccupiedDyadicTiles.band <;> simp [h]

private theorem exists_split :
    ∃ S : Split x.H x.H x.H, ∀ f g : ValidAmp,
      S.pair (x.F.expVec f) (x.F.expVec g) = x.F.expVec (join f g) := by
  obtain ⟨K, ⟨J⟩⟩ := hasSplit x.H x.H
  obtain ⟨U,hU⟩ := totalEquiv (total x)
    (pair_total_of_total J (coherent_total x) (coherent_total x))
    (Matrix.ext fun p q => by
      rw [Matrix.gram_apply, Matrix.gram_apply, J.inner,
        coherent_inner x (valid p.1.property p.2.property) (valid q.1.property q.2.property),
        coherent_inner x p.1.property q.1.property, coherent_inner x p.2.property q.2.property,
        pair p.1.property p.2.property q.1.property q.2.property, Complex.exp_add])
  exact ⟨transportSplit J U, fun f g => U.symm_apply_eq.mpr (hU (f,g)).symm⟩

/-- Fixed before selecting the optical input, age or mesh. -/
def residual : Split x.H x.H x.H := (exists_split x).choose

theorem coherent {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (residual x).pair (x.F.expVec f) (x.F.expVec g) = x.F.expVec (join f g) :=
  (exists_split x).choose_spec ⟨f,hf⟩ ⟨g,hg⟩

local notation "S" => (residual x)

private theorem extend {σ : ℂ →+* ℂ} [RingHomIsometric σ] (T : x.H.E →SL[σ] x.H.E)
    (h : ∀ f g : ValidAmp, T ((S).pair (x.F.expVec f) (x.F.expVec g)) =
      (S).pair (T (x.F.expVec f)) (T (x.F.expVec g))) (u v : x.H.E) :
    T ((S).pair u v) = (S).pair (T u) (T v) := by
  have hone (f : ValidAmp) :
      T.comp (pairWith (swapLegs S) (x.F.expVec f)) =
        (pairWith (swapLegs S) (T (x.F.expVec f))).comp T := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨g,hg,rfl⟩
    exact h f ⟨g,hg⟩
  have htwo : T.comp (pairWith S v) = (pairWith S (T v)).comp T := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f,hf,rfl⟩
    exact DFunLike.congr_fun (hone ⟨f,hf⟩) v
  exact DFunLike.congr_fun htwo u

local notation "symm" => (x.θ.boundary.symmetry)

theorem sign (u v : x.H.E) :
    (symm).sign ((S).pair u v) = (S).pair ((symm).sign u) ((symm).sign v) := by
  refine extend x (unitaryOp (symm).sign) ?_ u v
  intro f g
  change (symm).sign ((S).pair _ _) = (S).pair ((symm).sign _) ((symm).sign _)
  rw [coherent x f.property g.property, (symm).onSign _ (valid f.property g.property),
    (symm).onSign _ f.property, (symm).onSign _ g.property,
    coherent x (sign_valid f.property) (sign_valid g.property)]
  congr 1
  funext k a
  simp only [join, ← even.sign, ← odd.sign, signAmp, Pi.add_apply]
  split_ifs <;> simp [add_comm]

theorem mate (u v : x.H.E) :
    (symm).mate ((S).pair u v) = (S).pair ((symm).mate u) ((symm).mate v) := by
  refine extend x (RowMate.mateOp symm) ?_ u v
  intro f g
  simp only [RowMate.mateOp_apply, coherent x f.property g.property,
    (symm).onMate _ (valid f.property g.property), (symm).onMate _ f.property,
    (symm).onMate _ g.property, coherent x (mate_valid f.property) (mate_valid g.property)]
  congr 1
  funext k a
  simp [join, ← even.mate, ← odd.mate, realMate]

theorem rotate (A : Lorentz) (hA : A.L (1,0) = (1,0)) (u v : x.H.E) :
    x.F.boost A ((S).pair u v) = (S).pair (x.F.boost A u) (x.F.boost A v) := by
  refine extend x (unitaryOp (x.F.boost A)) ?_ u v
  intro f g
  change x.F.boost A ((S).pair _ _) = (S).pair (x.F.boost A _) (x.F.boost A _)
  rw [coherent x f.property g.property, x.F.helicity _ _ (valid f.property g.property),
    x.F.helicity _ _ f.property, x.F.helicity _ _ g.property,
    coherent x (transform_valid A f.property) (transform_valid A g.property)]
  congr 1
  unfold join
  rw [← even.rotate _ A hA, ← odd.rotate _ A hA]
  funext k a
  rcases a with ⟨i,t⟩ | ⟨⟩ <;>
    simp [transformAmp, mul_add, Finset.sum_add_distrib]

end QG.Scalar.Binding.OccupiedResidualSplit
