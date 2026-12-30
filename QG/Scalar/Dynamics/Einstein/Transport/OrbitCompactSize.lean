import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitCompact

/-! Compactness of the marked orbit under a closed order-six size bound. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow (coordinates)

set_option autoImplicit false

/-- A closed order-six size restriction preserves compactness in order-two coordinates. -/
theorem isCompact_marked_size {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {U : Set History} (he : OrbitStability e) (hU : Canonical.GoodFamily e U) (B : ℝ) :
    IsCompact (coordinates 2 ''
      {z ∈ insert (0 : Amp) {z | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = z} |
        xNorm 6 z ≤ B}) := by
  let K : Set Amp := insert 0 {z | ∃ d ∈ U, ∃ h, Mark d h ∧ Canonical.follow e h = z}
  change IsCompact (coordinates 2 '' {z ∈ K | xNorm 6 z ≤ B})
  have hSmooth : ∀ z ∈ K, SmoothEnergy z := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨d, hd, h, hm, rfl⟩
    · exact x_zero
    · exact (mark_bound e hU hd hm).1
  have hBound (m : ℕ) : ∃ M : ℝ, ∀ z ∈ K, xNorm m z ≤ M := by
    obtain ⟨M, hM₀, hM⟩ := marked_follow_xNorm_bound e hU m
    refine ⟨M, fun z hz => ?_⟩
    rcases mem_insert_iff.mp hz with rfl | ⟨d, hd, h, hm, rfl⟩
    · simpa only [xNorm_zero] using hM₀
    · exact hM d hd h hm
  apply IsSeqCompact.isCompact
  intro x hx
  choose z hz hzCoord using hx
  have hxFull (n : ℕ) : x n ∈ coordinates 2 '' K := ⟨z n, (hz n).1, hzCoord n⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, φ, hφ, hLimit⟩ :=
    (isCompact_marked_coordinates he hU).tendsto_subseq hxFull
  have hCoords : Tendsto (fun n => coordinates 2 (z (φ n))) atTop (𝓝 (coordinates 2 u)) := by
    change Tendsto (fun n => x (φ n)) atTop (𝓝 (coordinates 2 u)) at hLimit
    simpa only [hzCoord] using hLimit
  have hSub (n m : ℕ) : X m (z (φ n) - u) :=
    x_sub (hSmooth _ (hz (φ n)).1 m) (hSmooth u hu m)
  have hTwo := xNorm_sub_tendsto_of_coordinates (hSmooth u hu 2)
    (Eventually.of_forall fun n => hSmooth _ (hz (φ n)).1 2) hCoords
  have hAmp : Tendsto (fun n => normAmp (z (φ n) - u)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTwo
      (fun _ => Real.sqrt_nonneg _) (fun n => (amplitude_norm_of_X (hSub n 2)).2)
  have hSubBound (m : ℕ) : ∃ M : ℝ, ∀ n, xNorm m (z (φ n) - u) ≤ M := by
    obtain ⟨M, hM⟩ := hBound m
    exact ⟨M + M, fun n => (xNorm_sub_le_add (hSmooth _ (hz (φ n)).1 m) (hSmooth u hu m)).trans
      (add_le_add (hM _ (hz (φ n)).1) (hM u hu))⟩
  have hSix := xNorm_tendsto_zero_of_normAmp hSub hSubBound hAmp 6
  have hLimBound : Tendsto (fun n => xNorm 6 (z (φ n) - u) + B) atTop (𝓝 B) := by
    simpa only [zero_add] using hSix.add_const B
  have huBound : xNorm 6 u ≤ B := by
    apply ge_of_tendsto' hLimBound
    intro n
    calc
      xNorm 6 u = xNorm 6 (z (φ n) - (z (φ n) - u)) := by rw [sub_sub_cancel]
      _ ≤ xNorm 6 (z (φ n)) + xNorm 6 (z (φ n) - u) :=
        xNorm_sub_le_add (hSmooth _ (hz (φ n)).1 6) (hSub n 6)
      _ ≤ B + xNorm 6 (z (φ n) - u) := add_le_add (hz (φ n)).2 le_rfl
      _ = xNorm 6 (z (φ n) - u) + B := add_comm _ _
  exact ⟨coordinates 2 u, ⟨u, ⟨hu, huBound⟩, rfl⟩, φ, hφ, hLimit⟩

end QG.Scalar.Dynamics.Einstein
