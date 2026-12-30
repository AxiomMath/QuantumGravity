import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Fields.Operators.Marks

/-! Energy convergence at the exact closing faces of signed waits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (followTakeSucc lower_X regularMark)
open private coordinates_dist_le from QG.Scalar.Fields.Reconstruction.ReadingOrbit

set_option autoImplicit false

/-- Conservation along each live wait reduces convergence of the exact
closing energy to continuity of the energy at the limiting restart in X₂. -/
theorem orbit_exact_energy {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {d h : ℕ → History}
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U)
    (hm : ∀ n, Mark (d n) (h n)) (i : ℕ) (hi : ∀ n, i < (h n).length)
    {u : Amp} (hu : SmoothEnergy u) (huSmall : xNorm 6 u ≤ e.small)
    (hRestart : Tendsto (fun n => xNorm 2 (Canonical.restart e (h n) i - u)) atTop (𝓝 0)) :
    Tendsto (fun n => e.E (Canonical.follow e ((h n).take (i + 1)))) atTop (𝓝 (e.E u)) := by
  let y (n : ℕ) := Canonical.restart e (h n) i
  have hSmall : e.small < e.radius :=
    (le_mul_of_one_le_left e.positive.2.1.le e.positive.2.2.2.1).trans_lt e.positive.2.2.2.2
  have hBall {v : Amp} (hv : SmoothEnergy v) (hSize : xNorm 6 v ≤ e.small) :
      inBall e.radius v :=
    ⟨hv 2, ((lower_X (n := 2) (by decide) (hv 6)).2.trans hSize).trans_lt hSmall⟩
  have hWait (n : ℕ) : inBall e.radius (y n) ∧
      e.E (Canonical.follow e ((h n).take (i + 1))) = e.E (y n) := by
    obtain ⟨hy, δ, hδ, hSize, hTime⟩ :=
      regular_restart e (regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)) (hi n)
    refine ⟨hBall hy (hSize.trans hδ.2), ?_⟩
    rw [followTakeSucc e (hi n)]
    exact ((e.evolution (y n) δ hy hSize hδ).2.2 _ hTime).2.1
  have hUball := hBall hu huSmall
  have hCoordinates : Tendsto (fun n => coordinates 2 (y n)) atTop (𝓝 (coordinates 2 u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRestart
      (.of_forall fun _ => dist_nonneg)
      (.of_forall fun n => coordinates_dist_le (hWait n).1.1 hUball.1)
  obtain ⟨F, hAnalytic, hEnergy⟩ := e.strongAnalytic.energy
  have hContinuous := hAnalytic.continuousOn (x := coordinates 2 u) ⟨u, hUball, rfl⟩
  have hLimit := hContinuous.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hCoordinates, .of_forall fun n => ⟨y n, (hWait n).1, rfl⟩⟩)
  rw [← hEnergy u hUball]
  exact hLimit.congr fun n => (hEnergy (y n) (hWait n).1).trans (hWait n).2.symm

end QG.Scalar.Dynamics.Einstein
