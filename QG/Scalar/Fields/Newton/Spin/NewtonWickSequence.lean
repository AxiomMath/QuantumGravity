import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad

/-! Wick limits on the actual selected dyads of an eventually valid sequence. -/

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

set_option autoImplicit false

/-- On a sequence of selected dyads, the onset supplies the stage controls
and the Wick limit applies on a tail where the width and input are valid. -/
theorem newton_wick_sequence {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A b ℓ C₀)
    (hℓ : Tendsto ℓ atTop atTop) {q : ℝ} (hq : 1 ≤ q)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    {s : ℝ} (hs : 0 < s) (ht : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {f : ℕ → Amp} (hf : ∀ᶠ n in atTop, Amplitude (f n) ∧ X 2 (toEnergy c (f n)))
    {y : Amp} (hy : X 2 y) (hY : Tendsto (fun n => xNorm 2 (toEnergy c (f n) - y)) atTop (𝓝 0))
    (hSmall : xNorm 2 (dilatedEnergy s y) < (newton_edge_limit c).choose) :
    Tendsto (fun n => (newtonDyadWick d a b ℓ (f n) (L n) (i n) q).1) atTop
      (𝓝 ((s * normAmp y ^ 2) ^ 2 * trialEinsteinPhysicalRemainder c
        (trialStrongPoint (dilatedEnergy_X_of_pos hs hy).1))) := by
  let j (n : ℕ) := d.windows.stage (scale (i n))
  have hscale : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hjt : Tendsto j atTop atTop := d.windows.unbounded.comp (hscale.comp hi)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hi.eventually_ge_atTop m).and (((hℓ.comp hjt).eventually_ge_atTop 1).and hf))
  have hvalid (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hj (n : ℕ) : P.first ≤ j (n + N) := (P.onset (i (n + N)) (hvalid n).1).choose
  apply (tendsto_add_atTop_iff_nat N).mp
  exact newton_wick_limit (c := c) a b ℓ (j := fun n => j (n + N))
    (fun n => P.start.trans (hj n)) (fun n => P.lower _ (hj n)) (fun n => P.upper _ (hj n))
    (fun n => (hvalid n).2.1) ((tendsto_add_atTop_iff_nat N).mpr hjt) hℓ hq
    (L := fun n => L (n + N)) (r := fun n => scale (i (n + N))) (f := fun n => f (n + N))
    (fun n => hL (n + N)) (fun _ => pow_pos (by norm_num : (0 : ℝ) < 2) _) hs
    ((tendsto_add_atTop_iff_nat N).mpr ht) (fun n => (hvalid n).2.2.1) (fun n => (hvalid n).2.2.2)
    hy ((tendsto_add_atTop_iff_nat N).mpr hY) hSmall

end QG.Scalar.Fields
