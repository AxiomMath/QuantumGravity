import QG.Scalar.Integration.Splitting.RegisteredOuterDyadic
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

/-! The dyadic installation for bounded self-adjoint slab and boundary
compressions, with the positive Stone sign for the local exponentials. -/

noncomputable section

open MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)
open private exponential_hasDerivAt from QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

set_option autoImplicit false

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

private theorem exponentialGroup_stone_graph {H : Hilbert} (K : Op H) (hK : IsSelfAdjoint K) :
    ∃ Z : Spectrum H, Stone Z (exponentialGroup K hK).U ∧
      ∀ v w, Graph Z.operator v w ↔ K v = w := by
  let W := exponentialGroup K hK
  obtain ⟨Z, hZ⟩ := Boson.stone_exists W.U W.add W.continuous
  refine ⟨Z, hZ, fun v w => ?_⟩
  have hDeriv : HasDerivAt (fun r => W.U r v) (Complex.I • K v) 0 := by
    simpa only [W, exponentialGroup_apply, zero_smul, exp_zero, one_apply_eq_self] using
      exponential_hasDerivAt K v 0
  rw [← hZ.2 v w]
  exact ⟨fun h => (smul_right_injective H.E Complex.I_ne_zero (hDeriv.unique h)),
    fun h => h ▸ hDeriv⟩

private theorem exponentialGroup_reduces_of_compression {H : Hilbert} (E : Spectrum H)
    {I : Set ℝ} (hI : MeasurableSet I) {K : Op H} (hK : IsSelfAdjoint K)
    (hSupport : E.P I * K * E.P I = K) (t : ℝ) (v : H.E) :
    E.P I ((exponentialGroup K hK).U t v) = (exponentialGroup K hK).U t (E.P I v) := by
  let P := E.P I
  have hP : P * P = P := by
    change E.P I * E.P I = E.P I
    rw [← E.inter _ _ hI hI, inter_self]
  have hLeft : P * K = K := by
    calc
      P * K = P * (P * K * P) := congrArg (P * ·) hSupport.symm
      _ = K := by rw [← mul_assoc, ← mul_assoc, hP, hSupport]
  have hRight : K * P = K := by
    calc
      K * P = (P * K * P) * P := congrArg (· * P) hSupport.symm
      _ = K := by rw [mul_assoc (P * K), hP, hSupport]
  have hComm : Commute P K := hLeft.trans hRight.symm
  exact DFunLike.congr_fun ((hComm.smul_right Complex.I).smul_right t).exp_right.eq v

variable {c : Constants}

/-- Use the literal bounded generators on each energy compression.
The diagonal slab and full boundary dates are `t`, and the diagonal
boundary date is `-t`. -/
theorem outerDyadic_of_bounded {B : ℝ} (hB : 0 < B)
    (Kslab full diag : ℕ → Op completedHilbert)
    (hSlab : ∀ j,
      let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B j)
      IsSelfAdjoint (Kslab j) ∧ P * Kslab j * P = Kslab j ∧
      (∀ v, finiteCount (base c) 4 v → Kslab j v = 0) ∧
      (∀ v, HighLegs c v → Kslab j v = 0))
    (hFull : ∀ j,
      let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j)
      IsSelfAdjoint (full j) ∧ P * full j * P = full j ∧
      (∀ v, finiteCount (base c) 4 v → full j v = 0) ∧
      (∀ v, HighLegs c v → full j v = 0))
    (hDiag : ∀ j,
      let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j)
      IsSelfAdjoint (diag j) ∧ P * diag j * P = diag j ∧
      (∀ v, finiteCount (base c) 4 v → diag j v = 0) ∧
      (∀ v, HighLegs c v → diag j v = 0))
    (hZero : ∀ v, (base c).F.energy.P (Iio B) v = v → Kslab 0 v = 0) (t : ℝ) :
    let I := rareReturn_outerDyadicSlab B
    let J := rareReturn_outerDyadicBoundaryWindow B
    ∃ (G : Spectrum completedHilbert) (U : ℝ → Unitary completedHilbert completedHilbert)
        (C : Unitary completedHilbert completedHilbert), Stone G U ∧
      (∀ j v w, (base c).F.energy.P (I j) v = v → (Graph G.operator v w ↔ Kslab j v = w)) ∧
      (∀ v, C ((base c).F.energy.P (⋃ j, J j)ᶜ v) = (base c).F.energy.P (⋃ j, J j)ᶜ v) ∧
      (∀ j v, C ((base c).F.energy.P (J j) v) =
        exp ((-t) • (Complex.I • diag j))
          (exp (t • (Complex.I • full j)) ((base c).F.energy.P (J j) v))) ∧
      let V := C.trans (U t)
      (∀ v, boundedEnergy (base c) (B / 2) v → V v = v ∧ V.symm v = v) ∧
      (∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
        boundedEnergy (base c) (3 * d) (V v) ∧ boundedEnergy (base c) (3 * d) (V.symm v)) ∧
      GraphControl (base c).F.energy V ∧ GraphControl (base c).F.energy V.symm ∧
      (∀ v, finiteCount (base c) 4 v → V v = v ∧ V.symm v = v) ∧
      ∀ v, HighLegs c v → V v = v ∧ V.symm v = v := by
  intro I J
  let E : Spectrum completedHilbert := (base c).F.energy
  let W j := exponentialGroup (Kslab j) (hSlab j).1
  let F j := exponentialGroup (full j) (hFull j).1
  let D j := exponentialGroup (diag j) (hDiag j).1
  choose Z hZ hZGraph using fun j => exponentialGroup_stone_graph (Kslab j) (hSlab j).1
  choose GFull hF hFGraph using fun j => exponentialGroup_stone_graph (full j) (hFull j).1
  choose GDiag hD hDGraph using fun j => exponentialGroup_stone_graph (diag j) (hDiag j).1
  have hI : ∀ j, MeasurableSet (I j) := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ : ∀ j, MeasurableSet (J j) := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hOffSlab (j : ℕ) (s : ℝ) (v : completedHilbert.E) (hv : E.P (I j) v = 0) :
      (W j).U s v = v := by
    have hKv : Kslab j v = 0 := by
      rw [← (hSlab j).2.1]
      change E.P (I j) (Kslab j (E.P (I j) v)) = 0
      rw [hv, (Kslab j).map_zero, (E.P (I j)).map_zero]
    exact (rareReturn_outer_stone_fixes_kernel (hZ j) ((hZGraph j v 0).mpr hKv) s).1
  obtain ⟨G, U, C, hU, hGraph, hOff, hOn, hLow, hTransfer, hForward, hBackward, hFour, hHigh⟩ :=
    outerDyadic_of_closed_groups (c := c) hB Z (fun j => (W j).U) hZ
      (fun j => (W j).add) (fun j => (W j).continuous)
      (fun j => exponentialGroup_reduces_of_compression E (hI j) (hSlab j).1 (hSlab j).2.1)
      hOffSlab (fun v hv => (hZGraph 0 v 0).mpr (hZero v hv))
      GFull GDiag (fun j => (F j).U) (fun j => (D j).U) (fun _ => t) (fun _ => -t) hF hD
      (fun j => exponentialGroup_reduces_of_compression E (hJ j) (hFull j).1 (hFull j).2.1 t)
      (fun j => exponentialGroup_reduces_of_compression E (hJ j) (hDiag j).1 (hDiag j).2.1 (-t))
      (fun j => ⟨fun v hv => (hZGraph j v 0).mpr ((hSlab j).2.2.1 v hv),
        fun _ v hv _ _ => (hZGraph j v 0).mpr ((hSlab j).2.2.2 v hv)⟩)
      (fun j => ⟨fun v hv => (hFGraph j v 0).mpr ((hFull j).2.2.1 v hv),
        fun _ v hv _ _ => (hFGraph j v 0).mpr ((hFull j).2.2.2 v hv)⟩)
      (fun j => ⟨fun v hv => (hDGraph j v 0).mpr ((hDiag j).2.2.1 v hv),
        fun _ v hv _ _ => (hDGraph j v 0).mpr ((hDiag j).2.2.2 v hv)⟩) t
  refine ⟨G, U, C, hU, fun j v w hv => (hGraph j v w hv).trans (hZGraph j v w), hOff, ?_,
    hLow, hTransfer, hForward, hBackward, hFour, hHigh⟩
  intro j v
  let u : completedHilbert.E := E.P (J j) v
  have hBoundary : C u = (D j).U (-t) ((F j).U t u) := hOn j v
  have hFullApply : (F j).U t u = exp (t • (Complex.I • full j)) u :=
    exponentialGroup_apply (full j) (hFull j).1 t u
  rw [hFullApply] at hBoundary
  exact hBoundary.trans (exponentialGroup_apply (diag j) (hDiag j).1 (-t) _)

end QG.Scalar.Integration.RegisteredSplitting
