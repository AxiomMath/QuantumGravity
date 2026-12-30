import QG.Scalar.Scattering.LateTime.Waves.LateWavePrefix
import QG.Scalar.Scattering.LateTime.Waves.LateTrialWave
import QG.Scalar.Scattering.LateTime.Waves.LatePrefixComparison

/-! The hard trials and local separated-step estimates suffice for all
the short products. The power in the observation date precedes every
support, packet family, gate dilation and table price. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data}

private theorem late_trial_common (p : Packets x) {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    {F : Set (Sector r)} {G : Set (Sector s)} (hard : Hard P Q)
    (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ ρ > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ L ≥ r+s,
      (∀ u ∈ F, LateWave x L (a*ρ) 0 (D/a^(2*(r+s)+1)) (p.trial a u)) ∧
      (∀ v ∈ G, LateWave x L (a*ρ) 0 (D/a^(2*(r+s)+1)) (p.trial a v)) := by
  obtain ⟨hP,hQ,δ,hδ,hp,hq,_⟩ := hard
  obtain ⟨ρ,hρ,C,hC,hu⟩ := late_trial_wave p hP
    (fun k hk i => norm_pos_iff.mp (hδ.trans_le ((hp k hk).1 i))) hF
  obtain ⟨σ,hσ,D,hD,hv⟩ := late_trial_wave p hQ
    (fun k hk i => norm_pos_iff.mp (hδ.trans_le ((hq k hk).1 i))) hG
  refine ⟨max ρ σ,hρ.trans_le (le_max_left _ _),C+D,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hu,hv] with a ha hu' hv' L hL
  have ha₀ := ha.1
  constructor
  · intro u h
    exact (hu' u h L (by omega)).mono (mul_le_mul_of_nonneg_left (le_max_left _ _) ha₀.le)
      le_rfl (div_le_div₀ (by positivity) (le_add_of_nonneg_right hD) (by positivity)
        (pow_le_pow_of_le_one ha₀.le ha.2 (by omega)))
  · intro v h
    exact (hv' v h L (by omega)).mono (mul_le_mul_of_nonneg_left (le_max_right _ _) ha₀.le)
      le_rfl (div_le_div₀ (by positivity) (le_add_of_nonneg_left hC) (by positivity)
        (pow_le_pow_of_le_one ha₀.le ha.2 (by omega)))

private theorem late_table_price_small (D : ℝ) (q : ℕ) :
    ∀ᶠ B in 𝓝[>] (0 : ℝ), D * (1+|Real.log B|)^q * B ≤ 1 := by
  have h : Tendsto (fun B : ℝ => D * (B * (1+|Real.log B|)^q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (subleading_log_price q).const_mul D
  filter_upwards [h.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with B hB
  rw [mul_right_comm D, mul_assoc]
  exact le_of_lt hB

set_option maxHeartbeats 750000 in
theorem LateWaveSteps.prefix {r s : ℕ}
    (h : LateWaveSteps p A ϑ d (r+s+(r+s)*(r+s+2))) :
    ∃ b : ℕ, LatePrefixJets p A ϑ d r s b := by
  let k := r+s
  let L := k+k*(k+2)
  let M := fun n : ℕ => k+(n+1)*(k+2)
  obtain ⟨q,J,hJ,hstep⟩ := h
  obtain ⟨K,hK,hs⟩ := LateTable.wave_step x L q hJ
  obtain ⟨b,C,hC,hpre⟩ := LateTable.wave_prefix x L k (2*k+1) (8+4*q) hK k
  refine ⟨b,fun D _ l {P} {Q} hard {F} {G} hF hG => ?_⟩
  obtain ⟨σ,hσ,U,hU,htrial⟩ := late_trial_common p hard hF hG
  refine ⟨σ+1,by positivity,fun ρ hρ => ⟨C*U,by positivity,?_⟩⟩
  have hσρ : σ < ρ := lt_of_lt_of_le (by linarith) hρ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,htrial,
    eventually_nhdsGT_zero_mul_left (hσ.trans hσρ)
      (hstep.and (late_table_price_small D l))] with a ha htr hlocal
  rw [mul_comm ρ a] at hlocal
  intro T hsmall u hu v hv t _ i j _ hij
  have hE := mul_pos ha.1 hσ
  have hB := mul_lt_mul_of_pos_left hσρ ha.1
  have hw : T.WaveStep (8+4*q) K := hs hsmall (hlocal.1 _ hlocal.2 T)
  obtain ⟨h₁,h₂⟩ := htr L (Nat.le_add_right _ _)
  exact ⟨(hpre hsmall hw hE hB ha hU (h₁ u hu) M t.incoming).1.mono
      (by unfold k; omega) le_rfl le_rfl,
    (hpre hsmall hw hE hB ha hU (h₂ v hv) M t.outgoing).1.mono
      (by unfold k; omega) le_rfl le_rfl⟩

theorem LateWaveSteps.short {r s : ℕ}
    (h : LateWaveSteps p A ϑ d (r+s+(r+s)*(r+s+2)))
    (core : FullCollisionCoreBounds p A) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ b H, LateShortProducts p A ϑ d r s b H := by
  obtain ⟨j,hj⟩ := h.prefix
  obtain ⟨b,hb⟩ := hj.short core hrows hr hs
  exact ⟨b,_,hb⟩

end QG.Scalar.Scattering
