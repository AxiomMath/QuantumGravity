import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds
import QG.Scalar.Geometry.Radial.Evolution.RadialPlaneDirichletTrace

/-! Uniform fixed-date Dirichlet jets for the selected scalar branch. -/

noncomputable section

open Metric Set
open scoped BoundedContinuousFunction ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry
open QG.Canonical.BH
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry Dirichlet NativeCoefficientPlacedCover
open private scheduledTube_deriv_price_on_smaller_ball
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

set_option maxHeartbeats 1000000

private theorem scheduledTube_selected_dirichlet_extension
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) {B : ℕ → ℝ}
    (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t)) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ W : Phase → AuxiliarySlot → ScalarCompletion 6,
      ContDiffOn ℝ n W (ball 0 r) ∧
      (∀ m ≤ n, ∀ p ∈ ball 0 r, ‖iteratedFDeriv ℝ m W p‖ ≤ C) ∧
      ∀ Y, SmoothEnergy Y → ScalarOnly Y → xNorm 6 (Y - A.y t) < r →
        ∀ q x, auxiliarySlot (A.solve t Y) q x =
          dirichletValue 4 (W (coordinates 6 Y - coordinates 6 (A.y t)) q) x := by
  obtain ⟨r, hr, _, Z, _, hZ, _, hRep⟩ :=
    continuation_selected_scalar_strong_ball A t n hd chart
  obtain ⟨W₀, hW₀⟩ := continuation_centre_auxiliary_dirichletValue A t
  let W (p : Phase) := W₀ + Z p
  have hW : ContDiffOn ℝ n W (ball 0 r) := contDiffOn_const.add hZ
  obtain ⟨r', hr', hSub, C, hC, hPrice⟩ := scheduledTube_deriv_price_on_smaller_ball hr hW
  refine ⟨r', hr', C, hC, W, hW.mono (ball_subset_ball hSub), hPrice, ?_⟩
  intro Y hY hScalar hNear q x
  have he := hRep Y hY hScalar (hNear.trans_le hSub)
  change phaseSixAuxiliary (A.a t) (coordinates 6 Y - coordinates 6 (A.y t),
    Z (coordinates 6 Y - coordinates 6 (A.y t))) = A.solve t Y at he
  rw [← he, phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
  change auxiliarySlot (A.a t) q x + dirichletValue 4 (Z (coordinates 6 Y - coordinates 6 (A.y t)) q) x =
    dirichletValue 4 (W₀ q + Z (coordinates 6 Y - coordinates 6 (A.y t)) q) x
  rw [map_add, BoundedContinuousFunction.add_apply, hW₀]

/-- The order-six Dirichlet representatives of the selected auxiliaries
have a compact-date jet constant chosen before the coefficient space.
The selected date `τ` works over the full coefficient neighbourhood.
Every derivative here is taken in the original coefficient norm. -/
theorem regularHeatScheduledTube_compact_dirichlet_price
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) (hKn : K.Nonempty) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (t : K), ∃ τ : K,
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set X},
      IsOpen I → ∀ Y : X → Amp,
      (∀ p ∈ I, SmoothEnergy (Y p) ∧ ScalarOnly (Y p) ∧ xNorm 6 (Y p - A.y t) < ε) →
      ContDiffOn ℝ n (fun p => coordinates 6 (Y p)) I →
      ∀ {B : ℝ}, 0 ≤ B →
        (∀ m, 1 ≤ m → m ≤ n → ∀ p ∈ I,
          ‖iteratedFDeriv ℝ m (fun q => coordinates 6 (Y q)) p‖ ≤ B ^ m) →
        ∃ W : X → AuxiliarySlot → ScalarCompletion 6,
          ContDiffOn ℝ n W I ∧
          (∀ m ≤ n, ∀ p ∈ I, ‖iteratedFDeriv ℝ m W p‖ ≤ (m ! : ℝ) * C * B ^ m) ∧
          ∀ p ∈ I, ∀ q x, auxiliarySlot (A.solve τ (Y p)) q x = dirichletValue 4 (W p q) x := by
  classical
  obtain ⟨U, _, _, hKU, _, _, _, b, hb, _, _, _, ⟨B₀, hBranch⟩, _⟩ := A.moves K hK
  let chart (t : K) := hBranch t (hKU t.property)
  choose r hr C hC W hW hPrice hRep using fun t : K =>
    scheduledTube_selected_dirichlet_extension A t n hb (chart t)
  obtain ⟨ε, hε, F, hCover⟩ := continuation_compact_selected_charts A hK hKn r hr
  let C₀ := ∑ t ∈ F, C t
  refine ⟨ε, hε, C₀, Finset.sum_nonneg (fun t _ => hC t), ?_⟩
  intro t
  obtain ⟨τ, hτ, hNear⟩ := hCover t
  refine ⟨τ, ?_⟩
  intro X _ _ I hI Y hData hCoord B hB hJet
  let Q (p : X) := coordinates 6 (Y p) - coordinates 6 (A.y τ)
  have hNear' (p : X) (hp : p ∈ I) : xNorm 6 (Y p - A.y τ) < r τ :=
    hNear _ (hData p hp).1 (hData p hp).2.2
  have hMap : MapsTo Q I (ball 0 (r τ)) := by
    intro p hp
    rw [mem_ball, dist_zero_right]
    change ‖coordinates 6 (Y p) - coordinates 6 (A.y τ)‖ < r τ
    rw [← coordinates_sub ((hData p hp).1 6) ((A.lift τ).2.1 6)]
    exact (coordinates_norm_le_xNorm (x_sub ((hData p hp).1 6) ((A.lift τ).2.1 6))).trans_lt (hNear' p hp)
  have hQ : ContDiffOn ℝ n Q I := hCoord.sub contDiffOn_const
  refine ⟨W τ ∘ Q, (hW τ).comp hQ hMap, ?_, ?_⟩
  · intro m hm p hp
    have hLocal (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) :
        ‖iteratedFDerivWithin ℝ i Q I p‖ ≤ B ^ i := by
      rw [iteratedFDerivWithin_of_isOpen i hI hp]
      have hDiff := (hCoord.contDiffAt (hI.mem_nhds hp)).of_le
        (by exact_mod_cast hi'.trans hm : (i : ℕ∞ω) ≤ n)
      change ‖iteratedFDeriv ℝ i ((fun q => coordinates 6 (Y q)) - fun _ => coordinates 6 (A.y τ)) p‖ ≤ B ^ i
      rw [iteratedFDeriv_sub_apply hDiff contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
        Pi.zero_apply, sub_zero]
      exact hJet i hi (hi'.trans hm) p hp
    have hUpper (i : ℕ) (hi : i ≤ m) :
        ‖iteratedFDerivWithin ℝ i (W τ) (ball 0 (r τ)) (Q p)‖ ≤ C₀ := by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (hMap hp)]
      exact (hPrice τ i (hi.trans hm) _ (hMap hp)).trans (Finset.single_le_sum (fun t _ => hC t) hτ)
    have hChain := norm_iteratedFDerivWithin_comp_le (hW τ) hQ (n := m) (by exact_mod_cast hm)
      isOpen_ball.uniqueDiffOn hI.uniqueDiffOn hMap hp hUpper hLocal
    simpa only [iteratedFDerivWithin_of_isOpen m hI hp] using hChain
  · intro p hp q x
    exact hRep τ (Y p) (hData p hp).1 (hData p hp).2.1 (hNear' p hp) q x

end QG.Scalar.Fields
