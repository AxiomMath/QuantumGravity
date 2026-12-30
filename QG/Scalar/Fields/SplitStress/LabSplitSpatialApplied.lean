import QG.Scalar.Fields.SplitStress.LabSplitCore
import QG.Scalar.Fields.SplitStress.LabSplitPairCut
import QG.Scalar.Fields.SplitStress.LabSplitSpatial
import QG.Scalar.Fields.SplitStress.LabSplitSymbolAverage
import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryApplied

/-! Spatial pairs of the actual averaged probes on the physical fifth domain. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {F : Factors x}
    (hAssigned : Assigned x F) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    {Y : fifth x → ℝ → Label → x.H.E} {V : Label → x.H.E}
    {T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E}
    (hV : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hVac : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hT : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z z' (v w : fifth x), ⟪v.val, T s z z' w⟫_ℂ = ⟪Y v s z, Y w s z'⟫_ℂ)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) {h : Mat3} (hh : h.PosDef)
    (hclose : ∀ k l, |h k l - (1 : Mat3) k l| ≤ 3/16)
    (r : Space3) (i j : Axis)

/-- Off the spatial diagonal the trace term of the prescribed frame vanishes. -/
theorem labSplitCut_off_diagonal (hij : i ≠ j) (n : ℕ) :
    labSplitCut V T hV hT R hρ hh n r i.succ j.succ =
      labSplitPairCut V T hV hT R hρ hh n r i.succ j.succ := by
  rw [labSplitCut_eq_pairCut_tensor]
  simp [labSplitTensor, kr, hij]

include hAssigned hx hY hVac hPair hclose

/-- The four ordinary terms are the exact spatial pair, on every
physical input of the common domain and at every finite resolution. -/
theorem labSplitSpatial_entry (n : ℕ) (u : x.H.E) (v : fifth x) :
    ⟪u, x.J.symm (labSplitPairCut V T hV hT R hρ hh n r i.succ j.succ v)⟫_ℂ =
      labSplitOrdinaryForm S c R h i.succ j.succ ρ r n u (x.J.symm v.val) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hE := (S.energyScale c.quantum).nonnegative
  let B := labSplitPairCut V T hV hT R hρ hh n r i.succ j.succ
  have hSym := labSplitPairCut_symmetric V T hV hT R hρ hh hPair n r i.succ j.succ
  obtain ⟨A,_,_,_,_,entry⟩ :=
    (labSplitOrdinary_limit S c R h i.succ j.succ hρ r hh hclose).2
  have identity : ∀ w : fifth x, ∀ y, Graph (x.F.energy.power (2:ℕ)) (x.J.symm w.val) y →
      x.J.symm (B w) = A n y := by
    apply labSplitCore_ext x S hF B hSym 2 (A n)
    intro w w' f g hf hg hw hw' y hy
    change Graph (x.F.energy.power (2:ℕ)) (x.J.symm w'.val) y at hy
    rw [hF] at hy
    rw [entry, ← (graphInverse_iff hE 2 _ _).mp hy, hw',
      (labSplitOrdinaryForm_average S c R h i.succ j.succ hρ r n hh hclose hf hg).2]
    unfold B
    rw [labSplitPairCut_inner]
    apply integral_congr_ae
    filter_upwards with p
    exact congrArg (_ * ·) (labSplitSpatial_pair hAssigned a S b hx hY hVac hPair h
      (labSplitBump R n p.2) i j p.1 w w' hf hg hw hw')
  obtain ⟨z,h5⟩ := graphExists.mp
    (show x.J.symm v.val ∈ (x.F.energy.power 5).domain from v.property.2)
  rw [hF] at h5
  obtain ⟨y,hy,_⟩ := powerMono hE (by norm_num : ((2:ℕ):ℝ) ≤ 5) h5
  rw [hF] at identity
  change ⟪u, x.J.symm (B v)⟫_ℂ = _
  rw [identity v y hy, entry, ← (graphInverse_iff hE 2 _ _).mp hy]

/-- Strong convergence and both prices for the physical spatial pair.
The order-three energy bound includes the approximating sequence. -/
theorem labSplitSpatial_applied (v : fifth x) :
    let C := fun n => labSplitPairCut V T hV hT R hρ hh n r i.succ j.succ v
    ∃ z : x.H.E, Tendsto C atTop (𝓝 z) ∧
      (∀ n, ‖C n‖ ≤ labSplitOrdinaryJointPrice c R ρ * (32 * weight x v)) ∧
      (1 ≤ ρ → ‖z‖ ≤ labSplitOrdinaryJointPrice c R 1 * ρ^(-3:ℤ) * (32 * weight x v)) ∧
      ∀ y, Graph (x.F.energy.power 3) (x.J.symm v.val) y →
        (∀ n, ‖C n‖ ≤ labSplitOrdinaryEnergyPrice c R ρ * ‖y‖) ∧
        ‖z‖ ≤ labSplitOrdinaryEnergyPrice c R ρ * ‖y‖ := by
  intro C
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  obtain ⟨A,z,entry,limit,price,decay,energy⟩ :=
    labSplitOrdinary_applied (x := x) S hF R h i.succ j.succ hρ r hh hclose v
  have hCA : C = A := by
    funext n
    apply x.J.symm.injective
    apply ext_inner_left ℂ
    intro u
    exact (labSplitSpatial_entry hAssigned a S b hx hV hY hVac hT hPair R hρ hh hclose r i j n u v).trans
      (entry n u).symm
  rw [hCA]
  exact ⟨z,limit,price,decay,energy⟩

end QG.Scalar.Fields
