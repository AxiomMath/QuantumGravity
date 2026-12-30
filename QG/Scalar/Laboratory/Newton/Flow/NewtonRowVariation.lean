import QG.Scalar.Laboratory.Newton.Flow.NewtonMiddleLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledRow

/-! First variation of the actual physical row on the closed active collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The stage, length ratio and input move simultaneously. The limiting
row retains the derivative of the partition coefficient. -/
theorem newton_row_variation (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {x : Realized c} {U : RadialDelay.UpperMesh} {a C₀ : ℝ}
        {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c U)
        {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
        {t : ℝ}, 0 < t → t ≤ r → K*t^7 ≤ P.b₀*a^3 →
      Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ {L : ℕ → ℝ} {i : ℕ → ℕ}, (∀ n, m ≤ i n) → Tendsto i atTop atTop →
      (∀ n, 1 ≤ ℓ (d.windows.stage (scale (i n)))) →
      ∀ hL : ∀ n, 0 < L n, ∀ {s : ℝ} (hs : 0 < s),
        Tendsto (fun n => L n/scale (i n)) atTop (𝓝 s) →
      ∀ {u : ℕ → E} {y : E}, Tendsto u atTop (𝓝 y) →
        let D := newtonPhaseDilation hs
        let G := (trialEinsteinPhysicalGradient c).gradient
        ‖D y‖ < t → ∀ R : ℝ, trialEinsteinPhysicalRemainder c (D y) = s * R →
        G (D y) = D (G y) →
        Tendsto (fun n => weakHilbert (newtonGradient (newtonPhysicalRow d P (hL n) (i n)) (u n)))
          atTop (𝓝 (weakHilbert (newtonDyadGradient c a s (strongFree y) R y (G y)))) := by
  obtain ⟨r,K,hr,hK,middle⟩ := newton_middle_limit c
  refine ⟨r,K,hr,hK,?_⟩
  intro x U a C₀ m b ℓ d A P t ht htr hS hb hℓ L i hi hit hWidth hL s hs hScale u y hu D G hy R hR hG
  let j (n : ℕ) := d.windows.stage (scale (i n))
  have hj : Tendsto j atTop atTop := d.windows.unbounded.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hit)
  have hRatio (n : ℕ) : 0 < L n/scale (i n) :=
    div_pos (hL n) (by unfold scale; positivity)
  have hIn := newton_phase_limit hRatio hs hScale hu
  have hMid := middle d P ht htr hS hb hℓ j (fun n => (P.onset (i n) (hi n)).choose)
    hj hWidth hy hIn
  have hCut := newton_cut_limit c a hIn
  have lim := ((hCut.mul hMid).dilation hRatio hs hScale).gradient
  rw [newton_scaled_variation c a hs y (G y) R hR hG] at lim
  exact lim.congr fun n => by rw [newton_scaled_row d P (hL n) (hi n)]; rfl

end QG.Scalar.Laboratory
