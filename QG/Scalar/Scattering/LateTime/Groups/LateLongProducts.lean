import QG.Scalar.Scattering.LateTime.Groups.LateCountPrice
import QG.Scalar.Scattering.Collision.Generators.LateScaledPrice

/-! The entire long part of the Taylor sum is of loop order, without a
date restriction. In particular this removes all nonlinear products when
one of the hard packets has occupation two. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem late_long_products (core : FullCollisionCoreBounds p A) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) (d : ActiveBands.Data) (r s k : ℕ) :
    ∃ b : ℕ, ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
      ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
      ∀ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ X : LowerClockGatedOperator p A ϑ d (a*ρ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ t₀ t₁ : ℝ, ∀ i < k, ∀ j < k, min r s ≤ i+j →
        ‖⟪lateProduct X (r+s) k t₁ j (p.trial a v),lateProduct X (r+s) k t₀ i (p.trial a u)⟫_ℂ‖ ≤
          C * a^(r+s) * (1+|Real.log a|)^b := by
  let L := r+s+k*(k+2)
  obtain ⟨D,hD,q,h⟩ := late_table p A ϑ d core.ratio_eq core.mark_radius hrows L
  refine ⟨q*(2*k),fun {P} {Q} hard {F} {G} hF hG ρ hρ => ?_⟩
  obtain ⟨_,_,M,hM,hwin⟩ := fastTrial_window p hard hF hG
  obtain ⟨C,hC,hprice⟩ := late_scaled_price D hD q k (r+s) (Fintype.card ↥(lateIndices L)) hρ hM.le
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hρ),eventually_nhdsGT_zero_mul_left hρ h]
    with a ha he
  rw [mul_comm ρ a] at he
  obtain ⟨T⟩ := he
  intro X u hu v hv t₀ t₁ i hi j hj hk
  obtain ⟨_,_,hu',hv'⟩ := hwin a ha.1 u hu v hv
  have hB : a*ρ ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos ha.1 hρ,((lt_div_iff₀ hρ).mp ha.2).le⟩
  have hou := ordered_rescale c a ha.1 u (hF.1 u hu).2.1
  have hov := ordered_rescale c a ha.1 v (hG.1 v hv).2.1
  exact (T.count_price X hB (by positivity) hou hov (N := r+s) le_rfl t₀ t₁ hi.le hj.le hk).trans
    (hprice a ha.1 (i+j) (by omega) _ _ (norm_nonneg _) hu' (norm_nonneg _) hv')

end QG.Scalar.Scattering
