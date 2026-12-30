import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddleTruncation

/-! Frequency cutoff on the free phase and its use before a fixed dilation. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.BH.RegularFlow
open Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

private theorem cutP_mem_freeSpace (N : ℕ) (z : E) : cutP N (z : Phase) ∈ freeSpace := by
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← hyz, cutP_apply N hy]
  exact (trialStrongPoint (cutoff_order_bound N hy).1).property

/-- The spectral cutoff restricted to the free strong phase. -/
def newtonCut (N : ℕ) : E →L[ℝ] E :=
  ((cutP N).comp freeSpace.subtypeL).codRestrict freeSpace (cutP_mem_freeSpace N)

/-- On physical representatives the restricted map is the amplitude cutoff. -/
theorem newtonCut_apply (N : ℕ) {y : Amp} (hy : X 2 y) :
    newtonCut N (trialStrongPoint hy) = trialStrongPoint (cutoff_order_bound N hy).1 :=
  Subtype.ext (cutP_apply N hy)

private theorem cutoff_dilatedEnergy_cutoff {s : ℝ} (hs : 0 < s) {K N : ℕ}
    (hN : s * (K : ℝ) ≤ N) (y : Amp) :
    energyCutoff K (dilatedEnergy s (energyCutoff N y)) =
      energyCutoff K (dilatedEnergy s y) := by
  funext k i
  by_cases hk : k ∈ Metric.ball (0 : Space3) (K : ℝ)
  · have hInside : s • k ∈ Metric.ball (0 : Space3) (N : ℝ) := by
      apply mem_ball_zero_iff.mpr
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hk) hs).trans_le hN
    simp only [energyCutoff, Set.indicator_of_mem hk, dilatedEnergy,
      Set.indicator_of_mem hInside]
  · simp only [energyCutoff, Set.indicator_of_notMem hk, Pi.zero_apply]

/-- A fixed positive dilation and stage admit one incoming cutoff
threshold for every strong phase input. -/
theorem newton_dilation_truncation {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (j : {j : ℕ // P.first ≤ j}) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ z : E,
      newtonPhysicalMiddle d P j (newtonPhaseDilation hs (newtonCut N z)) =
        newtonPhysicalMiddle d P j (newtonPhaseDilation hs z) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (newton_middle_truncation d P j)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s * (K : ℝ))
  filter_upwards [eventually_ge_atTop N₀] with N hN z
  have hN' : s * (K : ℝ) ≤ (N : ℝ) := hN₀.le.trans (Nat.cast_le.mpr hN)
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z), newtonCut_apply,
    newtonPhaseDilation_apply, newtonPhaseDilation_apply]
  let hCut := (dilatedEnergy_X_of_pos hs (cutoff_order_bound N hy).1).1
  let hFull := (dilatedEnergy_X_of_pos hs hy).1
  have hEq : trialStrongPoint (cutoff_order_bound K hCut).1 =
      trialStrongPoint (cutoff_order_bound K hFull).1 :=
    Subtype.ext (congrArg (coordinates 2) (cutoff_dilatedEnergy_cutoff hs hN' y))
  exact (hK K le_rfl hCut).symm.trans
    ((congrArg (newtonPhysicalMiddle d P j) hEq).trans (hK K le_rfl hFull))

end QG.Scalar.Laboratory
