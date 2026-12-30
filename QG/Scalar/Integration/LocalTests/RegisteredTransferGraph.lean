import QG.Scalar.Integration.LocalTests.RegisteredNearby
import QG.Scalar.Integration.LocalTests.RegisteredTransferShift
import QG.Scalar.Integration.LocalTests.RegisteredTransferProduct

/-! The momentum transfers in a sixteen-slot cluster and then in the
full complement product. The number of spectator legs is unrestricted. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private fieldPositionMultiplier fieldPositionMultiplier_ae fieldPositionPairArgument
  from QG.Scalar.Scattering.Delay.FieldPositionClose

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {n : ℕ}

private theorem cluster_size {A : Finset (Fin n)} (hA : A.card = 16) :
    ((nearbyPairs A).card : ℝ) + 1 ≤ 257 := by
  have h : nearbyPairs A ⊆ A ×ˢ A := by
    intro p hp
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
  have hc := Finset.card_le_card h
  rw [Finset.card_product, hA] at hc
  have hr : ((nearbyPairs A).card : ℝ) ≤ 16 * 16 := by exact_mod_cast hc
  linarith only [hr]

private theorem cluster_spread (c : Constants) (g : Bump) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (A : Finset (Fin n)), A.card = 16 →
      EnergySpread c w (fieldPositionMultiplier (nearbyCluster c g D A)
        (nearbyCluster_continuous c g D A).measurable (nearbyCluster_bounds c g D A)) := by
  have hw' : 0 < w / 257 := by positivity
  filter_upwards [pair_energy_shift c g hw'] with D hD n A hA
  have hPair (p : Fin n × Fin n) :
      EnergySpread c (w / 257) (fieldPositionMultiplier (delayPairWeight c g D p)
        (continuous_delayPairWeight c g D p).measurable (fun _ => g.bounds _)) := by
    obtain ⟨S, hS, had, hd⟩ := hD n p.1 p.2
    exact pair_energy_spread c g S hS (fieldPositionPairArgument c D p.1 p.2) had _
      (fieldPositionMultiplier_ae _ _) hd
  have hWidth : (((nearbyPairs A).card : ℝ) + 1) * (w / 257) ≤ w :=
    (mul_le_mul_of_nonneg_right (cluster_size hA) hw'.le).trans_eq (by ring)
  intro t ht v hv
  exact EnergySpread.mono (EnergySpread.product (nearbyPairs A) (delayPairWeight c g D)
    (fun p => (continuous_delayPairWeight c g D p).measurable) (fun _ _ => g.bounds _)
    hw' (fun p _ => hPair p)) hWidth ht v hv

/-- At any requested positive width, one distance threshold suffices
for every sector and every choice of at most m tested legs. -/
theorem nearbyMultiplier_energy (c : Constants) (g : Bump) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      EnergySpread c w (nearbyMultiplier c g D S) := by
  let b := (m : ℝ)^16 + 1
  have hb : 0 < b := by dsimp only [b]; positivity
  have hδ := div_pos hw hb
  filter_upwards [cluster_spread c g hδ] with D hD n S hS
  have hc : ((S.powersetCard 16).card : ℝ) + 1 ≤ b := by
    rw [Finset.card_powersetCard]
    apply add_le_add_left
    exact_mod_cast (Nat.choose_le_pow S.card 16).trans (Nat.pow_le_pow_left hS 16)
  have hWidth : (((S.powersetCard 16).card : ℝ) + 1) * (w / b) ≤ w :=
    (mul_le_mul_of_nonneg_right hc hδ.le).trans_eq (mul_div_cancel₀ _ hb.ne')
  intro t ht v hv
  exact EnergySpread.weight_complement _ _ _ hw (EnergySpread.mono
    (EnergySpread.product (S.powersetCard 16)
    (fun A z => 1 - nearbyCluster c g D A z)
    (fun A => measurable_const.sub (nearbyCluster_continuous c g D A).measurable)
    (fun A z => ⟨sub_nonneg.mpr (nearbyCluster_bounds c g D A z).2,
      sub_le_self _ (nearbyCluster_bounds c g D A z).1⟩)
    hδ (fun A hA => EnergySpread.weight_complement _ _ _ hδ
      (hD n A (Finset.mem_powersetCard.mp hA).2))) hWidth) ht v hv

end QG.Scalar.Integration.RegisteredNearby
