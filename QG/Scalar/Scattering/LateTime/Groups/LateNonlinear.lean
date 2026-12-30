import QG.Scalar.Scattering.LateTime.Groups.LateLongProducts
import QG.Scalar.Scattering.LateTime.Waves.LateTaylorSplit

/-! The only dated products left in the nonlinear remainder are those
with at least two, but fewer than min r s, vertices. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {r s b : ℕ} {H : ℝ}

def LateShortProducts (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data)
    (r s b : ℕ) (H : ℝ) : Prop :=
  ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
    ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ≥ ρ₀, ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ X : LowerClockGatedOperator p A ϑ d (a*ρ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ t : Dates, a^(-H) ≤ t.length → ∀ i j : ℕ, 2 ≤ i+j → i+j < min r s →
        ‖⟪lateProduct X (r+s) (r+s) t.outgoing j (p.trial a v),
          lateProduct X (r+s) (r+s) t.incoming i (p.trial a u)⟫_ℂ‖ ≤
          C * a^(r+s) * (1+|Real.log a|)^b

theorem late_log_widen {a C : ℝ} {j k l : ℕ} (ha : 0 < a) (hc : 0 ≤ C) (h : j ≤ k) :
    C * a^l * (1+|Real.log a|)^j ≤ C * a^l * (1+|Real.log a|)^k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) h)
    (mul_nonneg hc (pow_nonneg ha.le _))

theorem LateShortProducts.nonlinear (h : LateShortProducts p A ϑ d r s b H)
    (core : FullCollisionCoreBounds p A) (hrows : LowerOrdinaryRows p A) (hr : 2 ≤ r) :
    ∃ q : ℕ, ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
      ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
      ∃ ρ₀ > (0 : ℝ), ∀ ρ ≥ ρ₀, ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
        ∀ X : LowerClockGatedOperator p A ϑ d (a*ρ), ∀ u ∈ F, ∀ v ∈ G,
        ∀ t : Dates, a^(-H) ≤ t.length →
          let U := p.trial a u
          let V := p.trial a v
          let k := r+s
          ‖⟪lateTaylor X k k t.outgoing V,lateTaylor X k k t.incoming U⟫_ℂ - ⟪V,U⟫_ℂ -
            (⟪V,lateProduct X k k t.incoming 1 U⟫_ℂ + ⟪lateProduct X k k t.outgoing 1 V,U⟫_ℂ)‖ ≤
            C * a^k * (1+|Real.log a|)^q := by
  obtain ⟨j,hj⟩ := late_long_products core hrows ϑ d r s (r+s)
  refine ⟨max b j,fun {P} {Q} hard {F} {G} hF hG => ?_⟩
  obtain ⟨ρ₀,hρ₀,hshort⟩ := h hard hF hG
  refine ⟨ρ₀,hρ₀,fun ρ hρ => ?_⟩
  obtain ⟨C,hC,hc⟩ := hshort ρ hρ
  obtain ⟨D,hD,hd⟩ := hj hard hF hG ρ (hρ₀.trans_le hρ)
  refine ⟨((r+s:ℕ):ℝ)^2*(C+D),by positivity,?_⟩
  filter_upwards [hc,hd,Ioo_mem_nhdsGT one_pos] with a hs hl ha
  intro X u hu v hv t ht U V k
  let Y := (C+D) * a^(r+s) * (1+|Real.log a|)^(max b j)
  have hy : 0 ≤ Y := by unfold Y; positivity [ha.1]
  refine (late_taylor_split X k k (by unfold k; omega) t.outgoing t.incoming U V hy ?_).trans_eq ?_
  · intro i hi l hℓ h₂
    by_cases hmin : i+l < min r s
    · refine (hs X u hu v hv t ht i l h₂ hmin).trans ?_
      exact (late_log_widen ha.1 hC (le_max_left b j)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
          (pow_nonneg ha.1.le _)) (by positivity))
    · refine (hl X u hu v hv _ _ i hi l hℓ (le_of_not_gt hmin)).trans ?_
      exact (late_log_widen ha.1 hD (le_max_right b j)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC)
          (pow_nonneg ha.1.le _)) (by positivity))
  · unfold Y k
    ring

end QG.Scalar.Scattering
