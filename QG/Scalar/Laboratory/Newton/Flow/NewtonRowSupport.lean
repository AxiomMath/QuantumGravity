import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadList
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow

/-! Local vanishing of the physical row outside its mass collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The row vanishes on a neighbourhood when the dilated free energy
lies outside the closed mass collar. -/
theorem newton_row_off {L : ℝ} (hL : 0 < L) (i : ℕ) {z : ↥freeSpace}
    (h : L/scale i * strongFree z ∉ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a))) :
    newtonPhysicalRow d P hL i =ᶠ[𝓝 z] fun _ => 0 := by
  have hCont : ContinuousAt (fun y => L/scale i * strongFree y) z :=
    continuousAt_const.mul (strongFree_hasFDerivAt z).continuousAt
  have hOff : ∀ᶠ y in 𝓝 z,
      L/scale i * strongFree y ∉ Icc (5/8*(c.mass*a)) (7/4*(c.mass*a)) :=
    hCont (isClosed_Icc.isOpen_compl.mem_nhds h)
  filter_upwards [hOff] with y hy
  have hZero : movingOrderedWaitTaylorMassProfile c a (L/scale i * strongFree y) = 0 := by
    by_contra hActive
    exact hy (Ioo_subset_Icc_self (movingOrderedWaitTaylorMassProfile_support c A.a_pos hActive))
  unfold newtonPhysicalRow
  split
  · simp [hZero]
  · rfl

/-- Any dyad excluded by the common near list is locally zero at points
whose free energy lies in its interval. -/
theorem newton_row_off_dyad {lo hi L : ℝ} (hL : 0 < L) {I : Finset ℕ}
    (hI : NewtonDyadList (c.mass*a) lo hi L I) {i : ℕ} (hiI : i ∉ I) {z : ↥freeSpace}
    (hz : strongFree z ∈ Icc lo hi) :
    newtonPhysicalRow d P hL i =ᶠ[𝓝 z] fun _ => 0 := by
  apply newton_row_off d P hL i
  intro h
  have hs : 0 < scale i := by unfold scale; positivity
  have hMass : 0 < c.mass*a :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have hNonneg := (mul_pos hMass hs).le
  have hlo : (5/8 : ℝ)*(c.mass*a) ≤ L/scale i * strongFree z := h.1
  have hhi : L/scale i * strongFree z ≤ (7/4 : ℝ)*(c.mass*a) := h.2
  rw [div_mul_eq_mul_div L (scale i) (strongFree z)] at hlo hhi
  have hLower := (le_div_iff₀ hs).mp hlo
  have hUpper := (div_le_iff₀ hs).mp hhi
  apply hiI ((hI i).mpr ⟨strongFree z, hz, ?_, ?_⟩)
  · linarith only [hUpper, hNonneg]
  · linarith only [hLower, hNonneg]

/-- A dyad outside the near list of a single energy is locally zero
at the reference point. -/
theorem newton_row_off_near {e L : ℝ} (hL : 0 < L) {J : Finset ℕ}
    (hJ : ∀ i, i ∈ J ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e))
    {i : ℕ} (hiJ : i ∉ J) {z : ↥freeSpace} (he : e = strongFree z) :
    newtonPhysicalRow d P hL i =ᶠ[𝓝 z] fun _ => 0 := by
  subst e
  have hDyads : NewtonDyadList (c.mass*a) (strongFree z) (strongFree z) L J := by
    intro n
    rw [hJ n]
    refine ⟨fun h => ⟨_, ⟨le_rfl, le_rfl⟩, h⟩, ?_⟩
    rintro ⟨s, hs, h⟩
    rwa [le_antisymm hs.2 hs.1] at h
  exact newton_row_off_dyad d P hL hDyads hiJ ⟨le_rfl, le_rfl⟩

end QG.Scalar.Laboratory
