import QG.Scalar.Scattering.LateTime.Groups.LateTableSmall
import QG.Scalar.Scattering.LateTime.Groups.LateNonlinear
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalGraph

/-! In the short part of the Taylor polynomial only first radial jets
on the conserving prefixes are needed. Both dates can be arbitrarily
large relative to the selected band widths. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {r s b : ℕ}

/-- The column approximation is allowed to depend on the active counts,
the spectator count and the date. The exponent precedes the hard sets.
The count at step n is the one used in the measured Taylor expansion. -/
def LatePrefixJets (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data)
    (r s b : ℕ) : Prop :=
  let k := r+s
  let L := k+k*(k+2)
  let M := fun n : ℕ => k+(n+1)*(k+2)
  ∀ D ≥ (0 : ℝ), ∀ q : ℕ,
    ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
    ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ≥ ρ₀, ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ T : LateTable p A ϑ d L (a*ρ) (D * (1+|Real.log (a*ρ)|)^q), T.Small →
      ∀ u ∈ F, ∀ v ∈ G, ∀ t : Dates, a^(-(3*((k:ℝ)+b)+1)) ≤ t.length →
      ∀ i j : ℕ, 2 ≤ i+j → i+j < min r s →
        T.prefixJets M t.incoming i (p.trial a u) (C*a^k) (C/a^b) ∧
        T.prefixJets M t.outgoing j (p.trial a v) (C*a^k) (C/a^b)

private theorem late_pair_charge {U V : ℂ} {u v C D B N a : ℝ} {i j k n b q : ℕ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₀ : 0 ≤ u) (hu : u ≤ B) (h₁ : 0 ≤ v) (hv : v ≤ B)
    (hi : i ≤ k) (hj : j ≤ k) (hN : C / (a^b * N) = C * a^k)
    (hE : ‖U-V‖ ≤ ((i:ℝ)*v+(j:ℝ)*u)*((n:ℝ)*(2*(C*a^k)+C/a^b/N)))
    (hV : ‖V‖ ≤ D * a^k * (1+|Real.log a|)^q) :
    ‖U‖ ≤ (6*(k:ℝ)*B*n*C + D) * a^k * (1+|Real.log a|)^q := by
  rw [← div_mul_eq_div_div,hN] at hE
  have hmult : (i:ℝ)*v + (j:ℝ)*u ≤ (k:ℝ)*B + (k:ℝ)*B := by
    gcongr
  have hE' : ‖U-V‖ ≤ (6*(k:ℝ)*B*n*C) * a^k := by
    exact (hE.trans (mul_le_mul_of_nonneg_right hmult (by positivity))).trans_eq (by ring)
  refine (norm_le_norm_sub_add U V).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (hE'.trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))) hV

set_option maxHeartbeats 1100000 in
/-- The conserving jet budget implies the complete remaining unmarked
product estimate. The logarithmic price comes solely from the angular
sums and is independent of the precision of the jet approximation. -/
theorem LatePrefixJets.short (h : LatePrefixJets p A ϑ d r s b)
    (core : FullCollisionCoreBounds p A) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ q : ℕ, LateShortProducts p A ϑ d r s q (3*(((r+s:ℕ):ℝ)+b)+1) := by
  let k := r+s
  let L := k+k*(k+2)
  let M := fun n : ℕ => k+(n+1)*(k+2)
  obtain ⟨D,hD,q,hT⟩ := late_table p A ϑ d core.ratio_eq core.mark_radius hrows L
  have hsmall := LateTable.eventually_small p A ϑ d L hD q
  refine ⟨q*(2*k),fun {P} {Q} hard {F} {G} hF hG => ?_⟩
  obtain ⟨ρ₀,hρ₀,hjet⟩ := h D hD q hard hF hG
  refine ⟨ρ₀,hρ₀,fun ρ hρ' => ?_⟩
  have hρ := hρ₀.trans_le hρ'
  obtain ⟨C,hC,hj⟩ := hjet ρ hρ'
  obtain ⟨_,_,B,hB,hwin⟩ := fastTrial_window p hard hF hG
  let n := Fintype.card ↥(lateIndices L)
  obtain ⟨E,hE,he⟩ := late_scaled_price D hD q k k n hρ hB.le
  refine ⟨6*(k:ℝ)*B*n*C+E,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hρ),
    eventually_nhdsGT_zero_mul_left hρ (hT.and hsmall),hj,late_date_power c k b]
    with a ha ht hjet' hdate
  rw [mul_comm ρ a] at ht
  obtain ⟨⟨T⟩,hsm⟩ := ht
  intro X u hu v hv t hlen i j h₂ hl
  obtain ⟨N,hN,hin,hout,hpow⟩ := hdate _ le_rfl t hlen
  have ha₀ := ha.1
  have hgate : a*ρ ∈ Ioc (0:ℝ) 1 := ⟨mul_pos ha₀ hρ,((lt_div_iff₀ hρ).mp ha.2).le⟩
  have hi : i ≤ k := by unfold k; omega
  have hj' : j ≤ k := by unfold k; omega
  obtain ⟨_,_,hu',hv'⟩ := hwin a ha₀ u hu v hv
  obtain ⟨uJet,vJet⟩ := hjet' T (hsm T) u hu v hv t hlen i j h₂ hl
  have herror := T.compare_prefix (hsm T) (by positivity : 0 ≤ C*a^k)
    (by positivity : 0 ≤ C/a^b) hN hin hout uJet vJet
  have hprincipal := T.conserving_price hgate (by positivity) hr hs hard
    (hF.1 u hu).1 (hG.1 v hv).1 ha₀ M t.incoming t.outgoing h₂
  have hvalue := hprincipal.trans
    (he a ha₀ (i+j) (by omega) _ _ (norm_nonneg _) hu' (norm_nonneg _) hv')
  rw [T.product X k k le_rfl t.outgoing j hj',T.product X k k le_rfl t.incoming i hi]
  exact late_pair_charge ha₀ hB.le hC (norm_nonneg _) hu' (norm_nonneg _) hv'
    hi hj' (hpow C) herror hvalue

end QG.Scalar.Scattering
