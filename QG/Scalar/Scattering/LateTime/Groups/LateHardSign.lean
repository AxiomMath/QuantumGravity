import QG.Scalar.Scattering.LateTime.Groups.LateHardPrefix
import QG.Scalar.Scattering.LateTime.Groups.LateLiftSign
import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrincipal
import QG.Scalar.Scattering.LateTime.Waves.LateTrialSign
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut

/-! Hard supports bound the cost of the sign approximation. Only
the finite conserving prefix can contribute an inverse width. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {m l : ℕ} {B : ℝ}

private theorem late_prefix_bound (d : ActiveBands.Data) (J : ℕ) :
    ∃ W ≥ (0 : ℝ), ∀ j < J, (ActiveBands.width d j)⁻¹ ≤ W := by
  have h (j : ℕ) : 0 ≤ (ActiveBands.width d j)⁻¹ :=
    inv_nonneg.mpr (ActiveBands.width_bounds d j).1.le
  exact ⟨∑ j ∈ Finset.range J, (ActiveBands.width d j)⁻¹,
    Finset.sum_nonneg (fun j _ => h j), fun j hj =>
    Finset.single_le_sum (fun i _ => h i) (Finset.mem_range.mpr hj)⟩

private theorem late_sign_bound {C W M T U V w a N : ℝ}
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : U ≤ M) (hv : V ≤ M) (_hw : 0 < w) (hw' : w⁻¹ ≤ W)
    (ha : a ∈ Ioc (0 : ℝ) 1) (hN : 1 ≤ N) (ht : N^3 ≤ T) :
    C / (w*a*T) * U * V ≤ C * W * M * M / (a^8 * N) := by
  have ha₀ := ha.1
  have hn := one_pos.trans_le hN
  have ht' : N ≤ T := (le_self_pow₀ hN (by decide : (3 : ℕ) ≠ 0)).trans ht
  have hpow : a^8 ≤ a := pow_le_of_le_one ha₀.le ha.2 (by decide)
  calc
    _ = C * w⁻¹ * U * V / (a*T) := by ring
    _ ≤ _ := by gcongr

/-- On the common cut, approximate the principal lift by its signed bare
entry with a summable coefficient at every sufficiently small dilation. -/
theorem late_hard_sign (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hB : 0 < B) {P : Set (Shell (2+m))} {Q : Set (Shell (2+l))}
    {F : Set (Sector (2+m))} {G : Set (Sector (2+l))}
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
      ∀ j (H : LateLift p (ActiveBands.block d A c j (2+m) (2+l)) B 0),
      let U := p.trial a u
      let V := p.trial a v
      let K := ActiveBands.block d A c j (2+m) (2+l)
      let σ := if 0 < t then Complex.I else -Complex.I
      ‖RadialForms.lifted x (RadialForms.entry p (lateKernel c ϑ (ActiveBands.width d j) t K))
        0 U V - (-σ/2) * RadialForms.lifted x (RadialForms.entry p K) 0 U V‖ ≤
        H.price * (C / (a^8 * N)) := by
  obtain ⟨δ,hδ,hp,hq,_⟩ := hard.2.2
  obtain ⟨J,hJ⟩ := late_hard_tail p A d ϑ (by omega) (by omega) hard
  obtain ⟨W,hW,hwidth⟩ := late_prefix_bound d J
  obtain ⟨C,hC,hsgn⟩ := late_trial_sign p ϑ hard.1 hδ (fun k hk => (hp k hk).2)
  obtain ⟨_,_,M,hM,hwin⟩ := fastTrial_window p hard hF hG
  have hleft := fastTrial_free_cut p (by omega) hard.1 hδ (fun k hk => (hp k hk).1) hB
  have hright := fastTrial_free_cut p (by omega) hard.2.1 hδ (fun k hk => (hq k hk).1) hB
  let S := lateSpinCost (2+m) (2+l) 0
  have hS : 0 ≤ S := by unfold S lateSpinCost; positivity
  refine ⟨S * (C * W * M * M / 2),by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hJ,hleft,hright] with a ha htail hL hR
  intro u hu v hv t N hN ht j H U V K σ
  have ha₀ := ha.1
  have hn := one_pos.trans_le hN
  have hprice := H.nonneg
  by_cases hj : J ≤ j
  · obtain ⟨he,hf⟩ := htail u v (hF.1 u hu).1 (hG.1 v hv).1 j hj
    dsimp only at he hf
    dsimp only [U,V,K]
    rw [hf t,he,mul_zero,sub_zero,norm_zero]
    positivity
  have ht₀ : t ≠ 0 := by
    rintro rfl
    rw [zero_div,abs_zero] at ht
    exact (pow_pos hn 3).not_ge ht
  let L := max (2+m) (2+l)
  have hcutU : LowerClock.cut x B L U = U := by
    have h := ((hL u (hF.1 u hu).1 (hF.1 u hu).2.1 0).2.2 L (le_max_left _ _)).2
    rw [lowerClock_free_zero] at h
    exact h
  have hcutV : LowerClock.cut x B L V = V := by
    have h := ((hR v (hG.1 v hv).1 (hG.1 v hv).2.1 0).2.2 L (le_max_right _ _)).2
    rw [lowerClock_free_zero] at h
    exact h
  let w := ActiveBands.width d j
  have hw : 0 < w := (ActiveBands.width_bounds d j).1
  have h := H.compare_sign ϑ w L t U V σ (D := C / (w*a*|t/c.hbar|) * ‖U‖) (by
    rw [hcutU]
    exact hsgn a ha₀ u (hF.1 u hu).1 (hF.1 u hu).2.1 w hw t ht₀)
  rw [H.principal_inner ϑ w L t,hcutU,hcutV] at h
  obtain ⟨_,_,hU,hV⟩ := hwin a ha₀ u hu v hv
  have hb := late_sign_bound hC hW hM.le (norm_nonneg U) (norm_nonneg V) hU hV
    hw (hwidth j (lt_of_not_ge hj)) ha hN ht
  refine h.trans ?_
  calc
    _ = S * (H.price * (C / (w*a*|t/c.hbar|) * ‖U‖ * ‖V‖) / 2) := by ring
    _ ≤ S * (H.price * (C * W * M * M / (a^8 * N)) / 2) := by gcongr
    _ = _ := by ring

end QG.Scalar.Scattering
