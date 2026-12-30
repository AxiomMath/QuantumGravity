import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcEntry
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcGuard
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor

/-! A moving date retains the unit broad entry and its large-frequency guard. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem orbit_arc_entry {c : Constants} {W : Windows} {N j₀ : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a B : ℝ} {j : ℕ → ℕ}
    {z : Bool} {L : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (hf : OrbitArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hB : 0 < B) (hj : ∀ᶠ n in atTop, r (j n) ≤ B*L n)
    (hx : BroadEntry c L (fun _ => 1) x) (hLarge : BroadFrequencyLarge W L x)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (-1:ℝ) 1) :
    BroadEntry c L (fun _ => 1) (fun n => f n (t n)) ∧
      BroadFrequencyLarge W L (fun n => f n (t n)) := by
  refine ⟨hf.entry hw hL hx ht, ?_⟩
  intro K hK
  filter_upwards [hLarge (4*K) (mul_pos (by norm_num) hK),
    hf.guard hw hδ ha hL hB hj zero_lt_one] with n hStart hGuard
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 4)
  calc
    4 * (K * (W.stage (L n^5):ℝ)^(-(23/32):ℝ)) =
      (4*K) * (W.stage (L n^5):ℝ)^(-(23/32):ℝ) := by ring
    _ < normAmp (weightAmp (fun k => ‖k‖) (x n))^2 := hStart
    _ ≤ 4 * normAmp (weightAmp (fun k => ‖k‖) (f n (t n)))^2 := (hGuard (t n) (ht n)).1

end QG.Scalar.Dynamics.Einstein
