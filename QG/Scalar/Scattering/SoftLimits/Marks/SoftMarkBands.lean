import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkRegion
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkMixedBand
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut

/-! The two closed bands after rescaling, also for nonsmooth
Cartesian columns supplied by the one-body inverse. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private softPacket_energy_le from QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketCut

variable {c : Constants} {x : Realized c} {P Q : Set (Shell 2)} {a D r R δ : ℝ} {n : ℕ}

theorem softMark_inject (p : Packets x) {K : Set (Shell n)} {u : Sector n}
    (hu : supported {q | c.hbar • q ∈ K} (cartesian c u))
    (h : ∀ k : Shell n, c.hbar • k ∈ K → k ∈ softMarkRegion c P a D δ n) :
    CollisionWaveSupported x (softMarkRegion c P a D δ) (p.inject n u) := by
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [p.same n u hu.1,symmetrize_support hu] with k hk hs hne
    obtain ⟨σ,hσ⟩ := hs (by rwa [← hk])
    exact (softMarkRegion_perm c P a D δ n σ k).mp (h _ hσ)
  exact (p.others n u hu.1 m (Ne.symm hm)).mono fun _ h₀ hne => (hne h₀).elim

theorem softMark_bands (c : Constants) (hard : Hard P Q) (hr : 0 < r) (R : ℝ) :
    ∃ D > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∀ k : Shell 2, c.hbar • k ∈ (fun q => a • q) '' P →
        k ∈ softMarkRegion c P a D δ 2) ∧
      (∀ k : Shell 3, c.hbar • k ∈ softMarkBand Q r R a →
        k ∈ softMarkRegion c Q a D δ 3) := by
  have ht : Continuous (fun k : Shell 2 => (total k).1) := by unfold total nullVec; fun_prop
  obtain ⟨B,hB⟩ := hard.1.bddAbove_image ht.continuousOn
  obtain ⟨L,hL,hcap⟩ := (softBand_data (R := R) hard hr).2.2.2
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : Tendsto (fun a : ℝ => a^5*R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ha.pow 5).mul_const R
  refine ⟨max B L,hL.trans_le (le_max_right _ _),fun δ hδ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hsmall.eventually_lt_const hδ] with a ha' hs
  have ha₀ : 0 < a := ha'.1
  constructor
  · rintro k ⟨q,hq,he⟩
    rw [softMarkRegion,mem_ofPred_eq,freeTotal_eq_total,← smul_smul,← he,
      total_smul a ha₀.le,Prod.smul_fst,smul_eq_mul,inv_smul_smul₀ ha₀.ne',mul_comm _ a]
    exact ⟨mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hq)).trans
      (le_max_left _ _)) ha₀.le,q,hq,(dist_self _).trans_lt hδ,(dist_self _).trans_lt hδ⟩
  · rintro k ⟨q,hq,he⟩
    rw [softMarkRegion,mem_ofPred_eq,freeTotal_eq_total,← smul_smul,← he,mul_comm _ a]
    refine ⟨(softPacket_energy_le ha₀.le ha'.2 q).trans (mul_le_mul_of_nonneg_left
      ((hcap q hq).trans (le_max_right B L)) ha₀.le),firstTwo q,hq.1,?_⟩
    let u : Shell 3 := a⁻¹ • (![a • q 0,a • q 1,a^6 • q 2] : Shell 3)
    have hlast : ‖u 2‖ < δ := by
      change ‖a⁻¹ • (a^6 • q 2)‖ < δ
      rw [smul_smul,show a⁻¹ * a^6 = a^5 by field_simp,norm_smul,
        Real.norm_of_nonneg (pow_nonneg ha₀.le _)]
      exact (mul_le_mul_of_nonneg_left hq.2.2 (pow_nonneg ha₀.le _)).trans_lt hs
    have hfirst (j : Fin 2) : u j.castSucc = firstTwo q j := by
      fin_cases j
      · exact inv_smul_smul₀ ha₀.ne' (q 0)
      exact inv_smul_smul₀ ha₀.ne' (q 1)
    constructor
    · change dist (total u).2 (total (firstTwo q)).2 < δ
      simp only [total,nullVec,Fin.sum_univ_three,Fin.sum_univ_two,Prod.snd_add]
      rw [show u 0 = firstTwo q 0 from hfirst 0,show u 1 = firstTwo q 1 from hfirst 1,
        dist_eq_norm,add_sub_cancel_left]
      exact hlast
    · rw [dist_comm]
      exact (softLegs_triple (q := u) le_rfl fun i => by rw [hfirst,dist_self]; positivity).trans_lt hlast

end QG.Scalar.Scattering
