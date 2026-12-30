import QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

/-! The lower clock flow for the pair and original mark prescription. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical Recognition Spectral LogMass RadialGroup
open Canonical.LowerClock (totalRadial totalRadial_core totalAction)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal
open private lowerClock_baseAction lowerClock_baseCountAction lowerClock_baseGroup_derivative
  lowerClock_radialCore lowerClock_radial_right_cut lowerClock_selfAdjoint_of_skew
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow
open private lowerClock_basePartial lowerClock_baseClosure_selfAdjoint
  lowerClock_graphCore_of_closure lowerClock_derivative_closed
  from QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

variable (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)

/-- The concrete pair lift agrees with the physical generator on the
finite-energy, finite-occupation core. -/
theorem pairClock_lift_graph (g : GeneratorLaw p A false) (u : collisionCoreSubmodule x) :
    Graph x.K.operator (u : x.H.E) (pairLiftCoreOperator p A hA u) := by
  have hg := lowerClock_coreK_graph g u
  exact pairGenerator_core_eq g hA u hg ▸ hg

private theorem pairClock_totalAction_eq (g : GeneratorLaw p A false)
    (T : Carrier x ϑ w) (B : ℝ) (u : collisionCoreSubmodule x) :
    totalAction g T B u = lowerClock_baseAction (pairOneStepCollisionLift p A hA) T B u := by
  let D := totalRadial T B
  let r := lowerClock_radialCore T B u
  let K₂ := collisionColumn g D (fun _ h => totalRadial_core T B h)
  have hK₁ := pairGenerator_core_eq g hA u (lowerClock_coreK_graph g u)
  have hK₂ : K₂ u = pairLiftCoreOperator p A hA r :=
    pairGenerator_core_eq g hA r (collisionColumn_graph g D _ u)
  have hCut : pairLiftCoreOperator p A hA (energyCutCore B u) =
      x.F.energy.P (Iic B) (pairLiftCoreOperator p A hA u) :=
    collisionLiftCoreOperator_cut_commute _ _ _ B u
  change (-(1/4 : ℂ)) • (D (lowerClock_coreK g u) + K₂ u) =
    (-(1/4 : ℂ)) • (D (pairLiftCoreOperator p A hA (energyCutCore B u)) +
      pairLiftCoreOperator p A hA r)
  rw [hK₁, hK₂, hCut, lowerClock_radial_right_cut]

/-- The base group uses the count action of the one-step pair lift. -/
def pairClockBaseGroup (T : Carrier x ϑ w) (hT : star T.op = -T.op) (B : ℝ) :
    BoundedInteraction.Group x.H :=
  let G := lowerClock_baseCountAction (pairOneStepCollisionLift p A hA) T hT B
  { U := G.unitaryGroup
    add := G.unitaryGroup_add
    continuous := G.unitaryGroup_continuous }

private def pairClockPerturbedGroup (T : Carrier x ϑ w) (hT : star T.op = -T.op)
    (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V) : BoundedInteraction.Group x.H :=
  (pairClockBaseGroup p A hA T hT B).perturb ((-Complex.I) • V)
    (lowerClock_selfAdjoint_of_skew (show star V = -V from hV))

private theorem pairClockPerturbedGroup_derivative (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V)
    (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (pairClockPerturbedGroup p A hA T hT B V hV).U t u)
      (lowerClock_baseAction (pairOneStepCollisionLift p A hA) T B u + V u) 0 := by
  let G := pairClockBaseGroup p A hA T hT B
  let a := lowerClock_baseAction (pairOneStepCollisionLift p A hA) T B u
  have hs (v : x.H.E) : Complex.I • ((-Complex.I) • v) = v := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  change HasDerivAt (fun t => G.orbit ((-Complex.I) • V) t u) (a + V u) 0
  rw [← hs (a + V u)]
  apply (G.orbit_hasDerivAt_zero_iff ((-Complex.I) • V) _ _).mpr
  rw [smul_apply, ← smul_sub, add_sub_cancel_right, hs]
  exact lowerClock_baseGroup_derivative (pairOneStepCollisionLift p A hA) T hT B u

private theorem pairClock_graphCore (T : Carrier x ϑ w) (hT : star T.op = -T.op)
    (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V) :
    ∃ S : Spectrum x.H, Stone S (pairClockPerturbedGroup p A hA T hT B V hV).U ∧
      IsGraphCore S.operator (collisionCore x) := by
  let L := pairOneStepCollisionLift p A hA
  let P := lowerClock_basePartial L T B
  let G₀ := pairClockBaseGroup p A hA T hT B
  let V₀ : Op x.H := (-Complex.I) • V
  have hV₀ : IsSelfAdjoint V₀ := lowerClock_selfAdjoint_of_skew (show star V = -V from hV)
  obtain ⟨S₀, hS₀, hP⟩ := G₀.exists_spectrum_eq_closure P
    (lowerClock_baseClosure_selfAdjoint L T hT B) (fun v => by
      change HasDerivAt _ (Complex.I • ((-Complex.I) • lowerClock_baseAction L T B v)) 0
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact lowerClock_baseGroup_derivative L T hT B v)
  have hc₀ : IsGraphCore S₀.operator (collisionCore x) := by
    rw [hP]
    exact lowerClock_graphCore_of_closure L T hT B
  obtain ⟨S, hS, hgraph⟩ := G₀.exists_perturbedSpectrum hS₀ hV₀
  have he : S.operator = addBoundedCollision S₀.operator V₀ := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨v, z⟩
    rw [← graphMem, ← graphMem, hgraph, addBoundedCollision_graph]
  have hc : IsGraphCore S.operator (collisionCore x) := by
    rw [he]
    exact addBoundedCollision_graphCore V₀ hc₀
  exact ⟨S, hS, hc⟩

/-- The perturbed pair lower clock is a canonical flow with the collision
core as a graph core for its derivative. -/
def pairClockFlow (T : Carrier x ϑ w) (hT : star T.op = -T.op)
    (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V) : RadialGroup.Flow x :=
  let G := pairClockPerturbedGroup p A hA T hT B V hV
  { run := G.U
    zero := G.zero
    group := fun s t u => (G.add s t u).symm
    continuous := G.continuous
    core := fun u hu => ⟨_, pairClockPerturbedGroup_derivative p A hA T hT B V hV ⟨u, hu⟩⟩
    closed := fun u y => by
      obtain ⟨S, hS, hc⟩ := pairClock_graphCore p A hA T hT B V hV
      exact lowerClock_derivative_closed hS hc u y }

theorem pairClockFlow_derivative (g : GeneratorLaw p A false) (T : Carrier x ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op x.H) (hV : V.adjoint = -V)
    (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (pairClockFlow p A hA T hT B V hV).run t u)
      (totalAction g T B u + V u) 0 := by
  rw [pairClock_totalAction_eq p A hA g T B u]
  exact pairClockPerturbedGroup_derivative p A hA T hT B V hV u

end QG.Scalar.Scattering
