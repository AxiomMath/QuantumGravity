import QG.Scalar.Dynamics.Radiation.Shares.BroadSquarePrice
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadIntervalDifference

/-! Extension from the common collision core without a number cutoff. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

/-- Collision core approximation within a fixed square band. -/
theorem broad_square_extend {R : ℝ} {P : Set completedHilbert.E} (hP : IsClosed P)
    (h : ∀ v ∈ collisionCore (base c), (Sq).P (Iic R) v = v → v ∈ P)
    (v : completedHilbert.E) (hv : (Sq).P (Iic R) v = v) : v ∈ P := by
  let Q := (Sq).P (Iic R)
  have hQ : Q v = v := hv
  have ht := (Q.continuous.tendsto v).comp (collisionCore_project_tendsto (base c) v)
  rw [hQ] at ht
  refine hP.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let w := (base c).F.energy.P (Iic (n : ℝ)) ((base c).F.number.P (Iic (n : ℝ)) v)
  obtain ⟨m,b,hEnergy,hCount⟩ := collisionCore_project_mem (base c) n (n : ℝ) v
  apply h (Q w) _ (outer_projection_of_subset (Sq) measurableSet_Iic
    measurableSet_Iic Subset.rfl w)
  refine ⟨m,b,?_,?_⟩
  · exact (DFunLike.congr_fun
      (broad_square_energy_commute (c := c) (measurableSet_Iic (a := b)) R).eq.symm w).trans
        (congrArg Q hEnergy)
  · refine (finiteCount_iff (x := base c) m _).mpr fun p hp => ?_
    filter_upwards [(relativeEntry_countSquareEnergy c.hbar).spectral_event completedSectors
      (Iic R) measurableSet_Iic p w, (finiteCount_iff (x := base c) m w).mp hCount p hp]
      with k hk hz
    change completedSectors.wave p w k = 0 at hz
    change completedSectors.wave p (Q w) k = 0
    exact hk.trans (by rw [hz,ite_self])

variable {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T T' : ℕ → Op completedHilbert}
    {C d R : ℝ} {A : Set ℝ}
    (D : Interval c s visible first stage K near T C A)
    (F : Interval c s visible first stage K near T' C A)

private theorem broad_interval_core {v : completedHilbert.E} (hv : v ∈ collisionCore (base c)) :
    ∃ y, Graph D.generator.operator v y := by
  obtain ⟨m, _, _, hv'⟩ := id hv
  obtain ⟨y,hy,_⟩ := D.step m v hv hv'
  exact ⟨y,hy⟩

/-- A bounded difference on the collision core gives the full graph
inclusion. The same difference kills the entire square subspace if
the two core actions there agree. -/
theorem broad_interval_graph (B : Op completedHilbert)
    (hB : ∀ x ∈ collisionCore (base c), ∀ y z,
      Graph D.generator.operator x y → Graph F.generator.operator x z → y-z = B x)
    (hSame : ∀ x ∈ collisionCore (base c), (Sq).P (Iic R) x = x → ∀ y z,
      Graph D.generator.operator x y → Graph F.generator.operator x z → y = z) :
    (∀ x y, Graph D.generator.operator x y → Graph F.generator.operator x (y-B x)) ∧
    ∀ x, B ((Sq).P (Iic R) x) = 0 := by
  constructor
  · let H := completedHilbert.E
    let X := {p : H × H | p.1 ∈ collisionCore (base c) ∧ Graph D.generator.operator p.1 p.2}
    let Y := {p : H × H | p.1 ∈ collisionCore (base c) ∧ Graph F.generator.operator p.1 p.2}
    let f : H × H → H × H := fun p => (p.1,p.2-B p.1)
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have hXY : f '' X ⊆ Y := by
      rintro _ ⟨⟨u,y⟩,⟨hu,hy⟩,rfl⟩
      obtain ⟨z,hz⟩ := broad_interval_core F hu
      refine ⟨hu,?_⟩
      change Graph F.generator.operator u (y - B u)
      rw [← hB u hu y z hy hz,sub_sub_cancel]
      exact hz
    intro x y hy
    apply (F.core _ _).mpr
    apply closure_mono hXY
    exact image_closure_subset_closure_image hf ⟨(x,y),(D.core _ _).mp hy,rfl⟩
  · intro x
    apply broad_square_extend (c := c) (R := R) (P := {v | B v = 0})
      (isClosed_eq B.continuous continuous_const) _ _
      (outer_projection_of_subset (Sq) measurableSet_Iic measurableSet_Iic Subset.rfl x)
    intro v hv hQ
    obtain ⟨y,hy⟩ := broad_interval_core D hv
    obtain ⟨z,hz⟩ := broad_interval_core F hv
    exact (hB _ hv _ _ hy hz).symm.trans (sub_eq_zero.mpr (hSame _ hv hQ _ _ hy hz))

end QG.Scalar.Dynamics.Radiation
