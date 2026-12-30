import QG.Scalar.Scattering.Shifts.SoftShiftRegion
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandData
import QG.Scalar.Scattering.Collision.Generators.FullDatedHard
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.Scalar.Scattering.SoftLimits.Packets.HardCartesian

/-! A single low energy and norm bound for the three observed inputs.
The smaller momentum neighbourhood may be chosen after both bounds. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private trialWaveSupport_at trialWaveSupport_off inject_waveSupported
  from QG.Scalar.Scattering.Collision.Generators.FullHardStationary
open private softPacket_energy_le from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

variable {c : Constants} {x : Realized c} {n : ℕ} {U V : Set (Shell 2)}
  {a D M δ r R : ℝ}

def SoftShiftInput (x : Realized c) (U : Set (Shell 2)) (a D M δ : ℝ) (n : ℕ)
    (u : x.H.E) : Prop :=
  CollisionWaveSupported x (softShiftRegion c U a D δ) u ∧
    ‖u‖ ≤ M ∧ x.F.number.P {(n : ℝ)} u = u

theorem softShift_inject (p : Packets x) {T : Set (Shell n)} {u : Sector n}
    (hu : supported T u) (ho : Ordered (cartesian c u)) (hm : ‖p.inject n u‖ ≤ M)
    (hT : ∀ k ∈ T, (total k).1 ≤ D*a ∧ softLegs (a⁻¹ • k) ∈ thickening δ (softLegs '' U)) :
    SoftShiftInput x U a D M δ n (p.inject n u) := by
  refine ⟨?_,hm,?_⟩
  · intro m
    have hs := inject_waveSupported p hu ho m
    by_cases he : m = n
    · subst m
      rw [trialWaveSupport_at] at hs
      filter_upwards [hs] with k hk hn
      obtain ⟨σ,hσ⟩ := hk hn
      have hh := hT _ hσ
      rw [total_perm,show a⁻¹ • ((c.hbar • k) ∘ σ) = (a⁻¹ • (c.hbar • k)) ∘ σ from rfl,
        softLegs_perm,← freeTotal_eq_total] at hh
      exact hh
    rw [trialWaveSupport_off _ _ he] at hs
    exact hs.mono fun _ hk hn => (hk hn).elim
  apply wave_extensionality x.F
  intro m
  have h := x.F.count {(n : ℝ)} (measurableSet_singleton _) m (p.inject n u)
  by_cases he : m = n
  · subst m
    filter_upwards [h] with k hk
    simpa only [mem_singleton_iff,ite_true] using hk
  filter_upwards [h,p.others n u ho m (Ne.symm he)] with k hk hz
  change x.F.wave m (p.inject n u) k = 0 at hz
  simpa only [mem_singleton_iff,Nat.cast_inj,ite_eq_right he,hz] using hk

theorem softShift_trial (p : Packets x) (ha : 0 < a) (hδ : 0 < δ)
    (hD : ∀ k ∈ U, (total k).1 ≤ D) {u : Sector 2} (hu : supported U u)
    (ho : Ordered (cartesian c u)) (hm : normSector (cartesian c u) ≤ M) :
    SoftShiftInput x U a D M δ 2 (p.trial a u) := by
  refine softShift_inject p (supported_rescale hu ha) (ordered_rescale c a ha u ho)
    ((inject_rescale p a ha ho).trans_le ((inject_norm_le_normSector p ho).trans hm)) ?_
  rintro _ ⟨k,hk,rfl⟩
  rw [total_smul a ha.le,Prod.smul_fst,smul_eq_mul,inv_smul_smul₀ ha.ne',mul_comm D]
  exact ⟨mul_le_mul_of_nonneg_left (hD k hk) ha.le,
    mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hk,(dist_self _).trans_lt hδ⟩⟩

private theorem softShift_packet (p : Packets x) (h : Hard U V) (hr : 0 < r) (R : ℝ)
    (hD : ∀ k : Shell 3, firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R → (total k).1 ≤ D)
    (hM : 2 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
      normSector (cartesian c v) ≤ 1 →
      SoftShiftInput x V a D M δ 3 (p.inject 3 (softPacket a v)) := by
  obtain ⟨hP,⟨d,hd,hl⟩,_⟩ := softBand_data (R := R) h hr
  have ht : Tendsto (fun a : ℝ => a^5 * R) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hi.pow 5).mul_const R
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1),ht.eventually (gt_mem_nhds hδ)]
    with a ha hsmall v hv hv₁
  have ha' := ha.1
  have ho := ordered_softPacket c ha' v
    (ordered_cartesian_supported c hP (fun k hk i => norm_pos_iff.mp (hd.trans_le (hl k hk i))) hv)
  refine softShift_inject p (supported_softPacket hv ha') ho
    ((inject_norm_le_normSector p ho).trans ?_) ?_
  · rw [normSector_softPacket c ha']
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv₁).trans
      ((Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 3 ≤ 2).trans hM)
  rintro _ ⟨k,hk,rfl⟩
  refine ⟨(softPacket_energy_le ha'.le ha.2 k).trans
    ((mul_le_mul_of_nonneg_left (hD k hk) ha'.le).trans_eq (mul_comm _ _)),?_⟩
  apply mem_thickening_iff.mpr
  refine ⟨_,mem_image_of_mem _ hk.1,?_⟩
  rw [dist_comm]
  refine lt_of_le_of_lt (softLegs_triple ?_ ?_) hsmall
  · change ‖a⁻¹ • (a^6 • k 2)‖ ≤ a^5 * R
    rw [smul_smul,show a⁻¹ * a^6 = a^5 by field_simp,norm_smul,
      Real.norm_of_nonneg (pow_nonneg ha'.le _)]
    exact mul_le_mul_of_nonneg_left hk.2.2 (by positivity)
  intro j
  have hsame : (a⁻¹ • (![a • k 0,a • k 1,a^6 • k 2] : Shell 3)) j.castSucc =
      firstTwo k j := by
    fin_cases j
    · exact inv_smul_smul₀ ha'.ne' (k 0)
    exact inv_smul_smul₀ ha'.ne' (k 1)
  rw [hsame,dist_self]
  exact mul_nonneg (pow_nonneg ha'.le _) (hr.le.trans (hk.2.1.trans hk.2.2))

theorem softShift_inputs (p : Packets x) (h : Hard U V) {F : Set (Sector 2)}
    (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ) :
    ∃ D > (0 : ℝ), ∃ M > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∀ u ∈ F, SoftShiftInput x U a D M δ 2 (p.trial a u)) ∧
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        SoftShiftInput x V a D M δ 2 (p.trial a y)) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        SoftShiftInput x V a D M δ 3 (p.inject 3 (softPacket a v)) := by
  obtain ⟨d,hd,hU,hV,_⟩ := h.2.2
  obtain ⟨C,_,hC⟩ := smoothPackets_cartesian_norm_le h.1 hd (fun k hk => (hU k hk).1) hF
  have ht : Continuous (fun k : Shell 2 => (total k).1) := by unfold total nullVec; fun_prop
  obtain ⟨E,hE⟩ := (h.1.union h.2.1).bddAbove_image ht.continuousOn
  obtain ⟨L,hL,hcap⟩ := (softBand_data (R := R) h hr).2.2.2
  have hb (k) (hk : k ∈ U ∪ V) : (total k).1 ≤ max E L :=
    (hE (mem_image_of_mem _ hk)).trans (le_max_left _ _)
  refine ⟨max E L,hL.trans_le (le_max_right _ _),max 2 C,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),fun δ hδ => ?_⟩
  filter_upwards [self_mem_nhdsWithin,softShift_packet p h hr R
    (fun k hk => (hcap k hk).trans (le_max_right E L)) (le_max_left 2 C) hδ] with a ha hp
  refine ⟨fun u hu => softShift_trial p ha hδ (fun k hk => hb k (.inl hk))
    (hF.1 u hu).1 (hF.1 u hu).2.1 ((hC u hu).trans (le_max_right _ _)),?_,hp⟩
  intro v hv hv₁
  exact softShift_trial p ha hδ (fun k hk => hb k (.inr hk)) hv
    (ordered_cartesian_supported c h.2.1
      (fun k hk i => norm_pos_iff.mp (hd.trans_le ((hV k hk).1 i))) hv)
    (hv₁.trans ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)))

end QG.Scalar.Scattering
