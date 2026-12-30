import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialPhysicalChains

/-! Join the admitted levels to the physical radial defect chain. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel
open QG.Scalar.Binding (ShiftLevels)
open QG.Scalar.Binding.MovingCompatibility (inner_eq_zero_of_noScalarVacancy)
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources physicalLevels physicalLevel_reads)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}
    (S : PhysicalSources x) (A : ShiftLevels x.H ℕ) {G : ℕ → ℕ → Set x.H.E}
    (enc : ∀ d j v, A.level d j v = v ↔ v ∈ closure (Submodule.span ℂ (G d j) : Set x.H.E))
    (count : ∀ d j u, u ∈ G d j → Supported x u (fun n _ _ => 16 ≤ n))

include enc count in
private theorem admitted_apart_radial (out : Bool) (d j e k : ℕ) :
    A.level d j * (physicalLevels S out).level e k = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change A.level d j ((physicalLevels S out).level e k v) = 0
  apply apply_eq_zero_of_inner (A.projection d j).1
  intro w
  have hFixed : A.level d j (A.level d j w) = A.level d j w :=
    DFunLike.congr_fun (A.projection d j).2 w
  apply closure_span_pairing_left ((enc d j _).mp hFixed)
  intro u hu
  apply inner_eq_zero_symm.mp
  apply inner_eq_zero_of_noScalarVacancy _ (physicalLevel_reads S out e k v)
  intro n hn
  filter_upwards [count d j u hu n] with q hSupport
  exact not_ne_iff.mp (fun hNonzero => (show ¬ 16 ≤ n by omega) (hSupport _ hNonzero))

include enc count in
private theorem radial_apart_admitted (d j e k : ℕ) :
    (physicalLevels S false).level e k * A.level d j = 0 := by
  simpa only [star_mul, (A.projection d j).1.star_eq,
    ((physicalLevels S false).projection e k).1.star_eq, star_zero] using
    congrArg star (admitted_apart_radial S A enc count false d j e k)

/-- The mixed chain keeps the supplied projections and successors on
each branch. Sector support separates the two branches at every depth. -/
def radialJoin : ShiftLevels x.H (ℕ × Bool) where
  level d := fun
    | (j, false) => (physicalLevels S false).level d j
    | (j, true) => A.level d j
  projection d := fun
    | (j, false) => (physicalLevels S false).projection d j
    | (j, true) => A.projection d j
  apart := by
    rintro ⟨d, j, s⟩ ⟨e, k, t⟩ hne
    cases s <;> cases t
    · exact (physicalLevels S false).apart (i := (d, j)) (j := (e, k))
        (fun h => hne (congrArg (fun a : ℕ × ℕ => (a.1, (a.2, false))) h))
    · exact radial_apart_admitted S A enc count e k d j
    · exact admitted_apart_radial S A enc count false d j e k
    · exact A.apart (i := (d, j)) (j := (e, k))
        (fun h => hne (congrArg (fun a : ℕ × ℕ => (a.1, (a.2, true))) h))
  successor d := fun
    | (j, false) => (physicalLevels S false).successor d j
    | (j, true) => A.successor d j

private theorem radialJoin_local {T : x.H.E → x.H.E}
    (admitted : A.LocalIntertwining T) (radial : (physicalLevels S false).LocalIntertwining T) :
    (radialJoin S A enc count).LocalIntertwining T := by
  rintro d ⟨j, side⟩ v
  cases side
  · exact radial d j v
  · exact admitted d j v

/-- The physical actions on the original projectors and successors
give physical intertwining on the mixed chain. -/
theorem radialJoin_physicalIntertwining (acts : A.PhysicalIntertwining (x := x)) :
    (radialJoin S A enc count).PhysicalIntertwining (x := x) where
  vacuum d := fun
    | (j, false) => (QG.Scalar.Microscopic.RadialEmissionBank.physicalIntertwining S false).vacuum d j
    | (j, true) => acts.vacuum d j
  momentum U hU := radialJoin_local S A enc count (acts.momentum U hU)
    ((QG.Scalar.Microscopic.RadialEmissionBank.physicalIntertwining S false).momentum U hU)
  sign := radialJoin_local S A enc count acts.sign (QG.Scalar.Microscopic.RadialEmissionBank.physicalIntertwining S false).sign
  mate := radialJoin_local S A enc count acts.mate (QG.Scalar.Microscopic.RadialEmissionBank.physicalIntertwining S false).mate
  rotation L hL := radialJoin_local S A enc count (acts.rotation L hL)
    ((QG.Scalar.Microscopic.RadialEmissionBank.physicalIntertwining S false).rotation L hL)

/-- On an admitted level, both shifts apply the same successor. -/
theorem radialJoin_shift_on_admitted (d j : ℕ) {v : x.H.E} (hv : A.level d j v = v) :
    (radialJoin S A enc count).shift v = A.shift v := by
  let u : (A.level d j).toLinearMap.range := ⟨v, ⟨v, hv⟩⟩
  exact ((radialJoin S A enc count).shift_successor d (j, true) u).trans
    (A.shift_successor d j u).symm

end QG.Scalar.Integration.RegisteredEmission
