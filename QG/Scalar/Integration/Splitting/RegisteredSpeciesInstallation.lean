import QG.Scalar.Integration.Splitting.RegisteredSpeciesExcess
import QG.Scalar.Integration.Splitting.RegisteredDyadicFixed
import QG.Scalar.Integration.Splitting.RegisteredDyadicMotion
import QG.Scalar.Integration.Splitting.RegisteredGateMotion
import QG.Scalar.Integration.Splitting.RegisteredRowMotion
import QG.Scalar.Integration.Splitting.RegisteredOuterBands

/-! Installation of the two-species rotation of `sp:I:geo:rotation`. Its slab evolution and
full boundary evolution run for −1/ℏ in Stone time. The adjacent diagonal evolutions run
for the opposite time. -/

noncomputable section

open MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness RegisteredSplitting
open RegisteredSpeciesCompression RegisteredSpeciesConversion
open RegisteredConversionGate RegisteredConversionRow
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local instance : NormedAlgebra ℚ (Op completedHilbert) := NormedAlgebra.restrictScalars ℚ ℂ _

variable (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (L : ℕ → Op completedHilbert) (B : ℝ) (first : ℕ)

/-- Both boundary actions and the slab graph are for the same compressed
series. In particular the diagonal at a boundary has the full cutoff. -/
def Installed (V : Unitary completedHilbert completedHilbert) : Prop :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let t := -1 / c.hbar
  ∃ (G : Spectrum completedHilbert) (U : ℝ → Unitary completedHilbert completedHilbert)
    (C : Unitary completedHilbert completedHilbert), Stone G U ∧ V = C.trans (U t) ∧
    (∀ j v w, E.P (I j) v = v →
      (Graph G.operator v w ↔ Kslab D c s stage ha L B first j v = w)) ∧
    (∀ v, C (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
    ∀ j v, C (E.P (J j) v) =
      exp ((-t) • (Complex.I • Kdiag D c s stage ha L B first j))
        (exp (t • (Complex.I • Kfull D c s stage ha L B first j)) (E.P (J j) v))

theorem Installed.excess {V : Unitary completedHilbert completedHilbert}
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    {v : completedHilbert.E} (hv : ExcessCount (base c) 4 ((4 / c.mass)^4) v) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨G, U, C, hU, rfl, hGraph, hOff, hOn⟩ := h
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_fixed_of_bounded hB (Kslab D c s stage ha L B first)
    (Kfull D c s stage ha L B first) (Kdiag D c s stage ha L B first)
    hU (-1/c.hbar) hGraph hOff hOn v ?_ ?_ ?_
  · exact fun j => compression_zero_of_excess D s stage ha L (hI j) first
      (last c B first j) (hv.energyProjection (hI j))
  · exact fun j => compression_zero_of_excess D s stage ha L (hJ j) first
      (last c B first j) (hv.energyProjection (hJ j))
  · intro j
    have h i := compression_zero_of_excess D s stage ha L ((hJ j).inter (hI i)) first
      (last c B first j) (hv.energyProjection (hJ j))
    exact (add_apply ..).trans ((congrArg₂ (· + ·) (h j) (h (j + 1))).trans (zero_add _))

/-- Build the actual factor. Neither energy nor joint graph control
is required of the chosen position operators or pair transfers. -/
theorem install (hB : B ∈ Ioo 0 (c.mass * r first / 4))
    (self : ∀ j, IsSelfAdjoint (L j))
    (pos : ∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (L j) (M.act (base c)))
    (gen : ∀ j ≥ first, ∀ M : RadialMotion, Function.Commute
      (Complex.I • stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j) :
        Op completedHilbert) (M.act (base c))) :
    ∃ R : FactorMap (elementaryBoundary c), Installed D c s stage ha L B first R.map ∧
      OuterBands c B 3 R.map ∧ JointOrders (base c).F R.map := by
  let A := Kslab D c s stage ha L B first
  let F := Kfull D c s stage ha L B first
  let P := Kdiag D c s stage ha L B first
  let t := -1 / c.hbar
  have hA := slab_laws D c s stage ha L B first self hB.1
  obtain ⟨G, U, C, hU, hGraph, hOff, hOn, hLow, hTransfer, hF, hI, hFour, hHigh⟩ :=
    outerDyadic_of_bounded (c := c) hB.1 A F P hA
      (full_laws D c s stage ha L B first self hB.1)
      (diag_laws D c s stage ha L B first self hB.1)
      (fun v _ => initial_zero D c s stage ha L B first hB v) t
  have hSlab := (rareReturn_outerDyadicSlab_laws hB.1).1
  have hWindow := (rareReturn_outerDyadicBoundaryWindow_laws hB.1).1
  let K := fun j => stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j)
  let rows := fun j => Finset.Ico first (last c B first j)
  have hMov (j : ℕ) (M : RadialMotion) {S : Set ℝ} (hS : MeasurableSet S) :=
    exp_compression_motion s stage (rows j) L K M
      (fun k _ => gate_motion c _ _ M)
      (fun k hk => pos k (Finset.mem_Ico.mp hk).1 M)
      (fun k hk => gen k (Finset.mem_Ico.mp hk).1 M) hS t
  have hPres : Preserves (base c) (C.trans (U t)) := by
    refine outerDyadic_preserves_of_bounded hB.1 A F P
      (fun j => ⟨(hA j).1, (hA j).2.1⟩) hU t hGraph hOff hOn
      (fun v hv => (hLow v hv).1) (fun j M => hMov j M (hSlab j))
      (fun j M => hMov j M (hWindow j)) ?_
    intro j M
    exact exp_diagonal_motion s stage (rows j) L K M
      (fun k _ => gate_motion c _ _ M)
      (fun k hk => pos k (Finset.mem_Ico.mp hk).1 M)
      (fun k hk => gen k (Finset.mem_Ico.mp hk).1 M)
      ((hWindow j).inter (hSlab j)) ((hWindow j).inter (hSlab (j+1))) (-t)
  let R : FactorMap (elementaryBoundary c) := ⟨C.trans (U t), hPres.equivariant, hF, hI⟩
  have hR : Installed D c s stage ha L B first R.map :=
    ⟨G, U, C, hU, rfl, hGraph, hOff, hOn⟩
  have hBand : OuterBands c B 3 R.map := ⟨by norm_num, hLow, hTransfer, hFour, hHigh⟩
  exact ⟨R, hR, hBand, hBand.joint (m := 4) (C := (4 / c.mass)^4) (by decide)
    (by positivity) (fun _ hv => (Installed.excess D c s stage ha L B first hR hB.1 hv).1)⟩

end QG.Scalar.Integration.RegisteredSpeciesBlocks
