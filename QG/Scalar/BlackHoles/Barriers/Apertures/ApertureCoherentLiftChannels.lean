import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftAllAges
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Actual spectator-channel composition and independent output arm algebras. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical.ReleasedColumn
open QG.Scalar.Records (postChannel split_commute)
open scoped Classical

namespace QG.Scalar.Barriers.ApertureCoherentLift

variable {H P K Q R : Hilbert}

/-- The original multiplicity is the right factor of the enlarged spectator. -/
def originalMultiplicity (spare : Channel K P) (S : Split R Q P) : Channel K Q :=
  postChannel spare S.right

theorem PhysicalSplit.separate {arms : Fin 5 → Channel K H} {spare : Channel K P}
    (B : PhysicalSplit arms spare) (S : Split R Q P) (a : Fin 5) (A : Op H) (C : Op Q) :
    Commute ((arms a).pull A) ((originalMultiplicity spare S).pull C) := by
  change Commute ((arms a).pull A) (spare.pull (S.right.pull C))
  rw [B.arm_pull, B.spare_pull]
  exact split_commute B.split ((B.factor a).pull A) (S.right.pull C)

theorem PhysicalSplit.disjoint {arms : Fin 5 → Channel K H} {spare : Channel K P}
    (B : PhysicalSplit arms spare) (a b : Fin 5) (hab : a ≠ b) :
    commutes (range (arms a).pull) (range (arms b).pull) := by
  rintro _ ⟨A, rfl⟩ _ ⟨C, rfl⟩
  have ht : Commute ((B.factor a).pull A) ((B.factor b).pull C) := by
    apply ContinuousLinearMap.ext_on B.copies.full
    rintro _ ⟨v, rfl⟩
    simp only [mul_apply_eq_comp, B.copies.act, Function.update_of_ne hab, Function.update_of_ne hab.symm]
    exact congrArg B.copies.tensor (Function.update_comm hab (A (v a)) (C (v b)) v).symm
  rw [B.arm_pull, B.arm_pull]
  apply onTotal (QG.Witness.pairTotal B.split)
  rintro ⟨v,z⟩
  simp only [mul_apply_eq_comp, B.split.first]
  exact congrArg (fun t => B.split.pair t z) (DFunLike.congr_fun ht v)

variable {c : Constants} {x : Realized c} {N : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {arms : Fin 5 → Channel x.H x.H} {spare : Channel x.H P}
  (H₀ : Harmonics) (L : QG.Canonical.BH.Labelled E l)
  {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H₀ L U)
  {D T : Set ℝ}
  (S : Split (IncidentComplement x.F (Tested H₀ l E D)) I.other P)
  (J : Split x.H P N) (B : PhysicalSplit arms spare)
  (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
  (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
  (hp : ∀ U v, 0 < deriv (y.coordinate U) v)

theorem canonicalAllAge_retainsSpare (u : ℝ) (C : Op I.other) (v : I.carrier.E) :
    (originalMultiplicity spare S).pull C (canonicalAllAgeFlight H₀ L I S J B y hM hD hT hpos hp u v) =
      canonicalAllAgeFlight H₀ L I S J B y hM hD hT hpos hp u (I.split.right.pull C v) :=
  canonical_retainsSpare H₀ L I S J B y hM hD hT hpos
    (aperture_lossless_of_positive y fun U _ => hp U)
    (originalMultiplicity spare S) (fun _ => rfl)
    (allAgeOpticalFlight (c := c) H₀ L y hM hD hT hpos hp) u C v

end QG.Scalar.Barriers.ApertureCoherentLift
