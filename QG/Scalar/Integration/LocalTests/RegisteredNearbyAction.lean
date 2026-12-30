import QG.Scalar.Integration.LocalTests.RegisteredNearbyCoherent
import QG.Scalar.Integration.LocalTests.RegisteredNearbyDense
import QG.Scalar.Integration.LocalTests.RegisteredNearbyJoin
import QG.Scalar.Integration.Splitting.RegisteredGroups

/-! Identify the position test on the band and all its spectator sectors.
Each split input occupies one count, so only a finite sum acts on it. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering RegisteredSplitting
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable (c : Constants) {V : Set Space3} (hV : MeasurableSet V) (g : Bump) (D : ℝ)

/-- The count cut of the tensor lift is the binomially normalized
sum over active and spectator counts. -/
theorem nearbyLift_cut (n : ℕ) :
    let x := base c
    (nearbyLift c hV g D).comp (x.F.number.P {(n : ℝ)}) =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, nearbyPattern x hV g D z.1 z.2 := by
  dsimp only
  apply nearby_ext (base c)
  intro u v hu hv hui hvi
  refine (nearbyLift_coherent hV g D c n hu hv).trans ?_
  rw [sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun z _ =>
    (nearbyPattern_coherent (base c) hV g D z.1 z.2 hu hv hui hvi).symm

private theorem family_cut {c : Constants} (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) (t : ℝ) :
    x.F.number.P {(k : ℝ)} (e.family x v t) = e.family x v t := by
  apply wave_extensionality x.F
  intro n
  have h := x.F.count _ (measurableSet_singleton (k : ℝ)) n (e.family x v t)
  by_cases he : n = k
  · subst n
    filter_upwards [h] with q hq
    simpa using hq
  · filter_upwards [h, e.other x v t he] with q hq hz
    rw [hq, hz, Pi.zero_apply, ite_self]

theorem nearbyFull_field {c : Constants} (x : Realized c) (g : Bump) (D : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (nearbyFull x g D) := by
  apply FieldAction.families
  intro k e v
  have h := nearbySector_field x g k D out _ (e.mem x v)
  simpa only [← nearbyFull_cut, mul_apply_eq_comp, family_cut] using h

/-- The same bounded compression acts on the split phases at both ends,
including all complementary momenta. -/
theorem nearbyLift_field (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (nearbyLift c hV g D) := by
  apply FieldAction.families
  intro k e v
  have act : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      ((nearbyLift c hV g D).comp ((base c).F.number.P {(k : ℝ)})) := by
    rw [nearbyLift_cut c hV g D k]
    exact FieldAction.sum _ _ fun z _ => nearbyPattern_field (base c) hV g D z.1 z.2 out
  have eq : (fun t => nearbyLift c hV g D (e.family (base c) v t)) =
      fun t => nearbyLift c hV g D ((base c).F.number.P {(k : ℝ)} (e.family (base c) v t)) :=
    funext fun t => congrArg _ (family_cut (base c) e v t).symm
  exact (congrArg (fun f : ℝ → (base c).H.E => f ∈ fieldClose out (fieldFamilies (base c))) eq).mpr
    (act _ (e.mem (base c) v))

theorem nearbyLift_split (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (nearbyLift c hV g D) := by
  intro u hu ε hε
  obtain ⟨v, hv, hd⟩ := nearbyLift_field c hV g D out u hu ε hε
  exact ⟨v, groupFamilies_field _ hv, hd⟩

end QG.Scalar.Integration.RegisteredNearby
