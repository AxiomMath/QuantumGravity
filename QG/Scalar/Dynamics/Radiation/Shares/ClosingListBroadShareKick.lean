import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetDrift

/-! The translated kick updates the linear term and adds the difference of quadratic drifts. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Einstein
open QG.Canonical.RadialDelay (Windows)
open private annular_add from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option autoImplicit false

/-- The kick preserves the remainder bound in each fixed weighted label norm. -/
theorem BroadShareExpansion.kick {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} (h : BroadShareExpansion c W δ a L b x u v) (A : Shear c)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hRate : Tendsto (fun n => (broadShareCost W δ a L b n)^2 * |b n|) atTop (𝓝 0)) :
    BroadShareExpansion c W δ a L b (broadKick A L b z x) (u + amplitude c.hbar z)
      (fun n => v n + broadFreeDrift A (L n) (u + amplitude c.hbar z) -
        broadFreeDrift A (L n) u) := by
  let y (n : ℕ) := x n + b n • amplitude c.hbar z
  let U := u + amplitude c.hbar z
  let G := broadShareCost W δ a L b
  let R (n : ℕ) := (b n)^2 * ((G n)^2 * |b n|)
  let D (n : ℕ) := broadFreeDrift A (L n)
  have hU : Annular U := annular_add h.linear hz
  have hY : MiddleInput (fun n => |b n|) y :=
    broad_input_add h.entry.input (broad_input_annular hz b)
  have hFirstX := h.first
  have hFirstY : MiddleInput (fun n => G n * (b n)^2) (fun n => y n - b n • U) := by
    convert hFirstX using 1
    funext n
    dsimp only [y, U]
    rw [smul_add]
    abel
  have hp (n : ℕ) : 0 < max 1 (L n) := zero_lt_one.trans_le (le_max_left ..)
  have hBefore : MiddleInput G (fun n => D n u) ∧
      MiddleInput R (fun n => D n (x n) - (b n)^2 • D n u) :=
    broad_jet_drift A hp (broad_share_cost W δ a L b) h.linear h.entry.input hFirstX
  have hAfter : MiddleInput G (fun n => D n U) ∧
      MiddleInput R (fun n => D n (y n) - (b n)^2 • D n U) :=
    broad_jet_drift A hp (broad_share_cost W δ a L b) hU hY hFirstY
  refine ⟨h.entry.kick A z hL hb, hU,
    broad_input_sub (broad_input_add h.quadratic hAfter.1) hBefore.1, ?_⟩
  have hBeforeError := broad_small_of_input hRate hBefore.2
  have hAfterError := broad_small_of_input hRate hAfter.2
  convert (h.error.add hAfterError).sub hBeforeError using 1
  funext n
  dsimp only [broadKick, broadFreeDrift, D, U, y]
  simp only [smul_add, smul_sub]
  abel

end QG.Scalar.Dynamics.Radiation
