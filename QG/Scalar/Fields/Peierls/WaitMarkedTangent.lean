import QG.Scalar.Fields.Slices.SliceTransportTime
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Geometry.Flow.HistoryDifferential
import QG.Scalar.Geometry.Flow.RayFlow
import QG.Scalar.Geometry.Flow.RayAmplitude
import QG.Scalar.Geometry.Spacetime.Restart

/-! Factorization of the actual history tangent at a date on a signed wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof Canonical.BH.RegularFlow

open private regularAppendLeft from QG.Scalar.Geometry.Flow.Composition
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart
open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

/-- Transport of an incoming controlled ray, with its limit identified with the
strong tangent of the same flow at the unperturbed datum. -/
private theorem actualWaitRay {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {δ : ℝ} {x : ℝ → Amp} {w : Amp} {t : ℝ}, δ ∈ Ioc 0 d →
        SmoothEnergy (x 0) → xNorm 6 (x 0) ≤ δ → |t| ≤ τ / δ →
        RayDerivative c x w →
        ∃ v, RayDerivative c (fun h => F.flow (x h) t) v ∧
          toAmp c (F.tangent (x 0) w t) =ᵐ[volume] toAmp c v := by
  obtain ⟨dB, hdB, hdBF, B, _, hb⟩ := F.tangent_intervals
  obtain ⟨dR, hdR, _, hray⟩ := F.ray_flow
  have hhalf := half_lt_self F.sizes.2.1
  refine ⟨min dB dR, lt_min hdB hdR, (min_le_left ..).trans hdBF,
    F.time / 2, half_pos F.sizes.2.1, hhalf.le, ?_⟩
  intro δ x w t hδ hy hs ht hd
  have hδB : δ ∈ Ioc 0 dB := ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  have hδR : δ ∈ Ioc 0 dR := ⟨hδ.1, hδ.2.trans (min_le_right ..)⟩
  let T := F.time / δ
  let u (h : ℝ) := F.flow (x h)
  have htT : |t| < T := ht.trans_lt (div_lt_div_of_pos_right hhalf hδ.1)
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T :=
    abs_le.mp (abs_zero.le.trans ((abs_nonneg t).trans htT.le))
  obtain ⟨ρ, hρ, hu, hctl, v, hv, hlim⟩ := hray hδR hd hs
  have hstrong := F.gradient.strong_variation (u := u) F.subset hρ hu hv hlim
  have hi : v 0 =ᵐ[volume] w := by
    apply SmallBranch.ae_eq_of_coordinates_eq (hv 0 ht₀ 2) (hd.core.1 2)
    apply ((hstrong 2).2.1 0 ht₀).unique
    apply (hd.strong 2).congr_of_eventuallyEq
    obtain ⟨ρ₀, hρ₀, _, _, _, hdata, _, _⟩ := hd.control
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ, Metric.ball_mem_nhds (0 : ℝ) hρ₀] with h hh hh₀
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hh hh₀
    exact SmallBranch.coordinates_congr ((hu h hh.le).2 0 ht₀).1.1
      ((hdata h hh₀.le).1 2) (hu h hh.le).1
  have hvt : F.gradient.Tangent (u 0) v |t| :=
    fun s hs' => ⟨hv s (abs_le.mp (hs'.trans htT.le)),
      fun m => (hstrong m).2.2 s (abs_lt.mp (hs'.trans_lt htT))⟩
  have hI := hb hδB hy hs
  have he := hI.unique htT.le (F.gradient.tangent_mono (hI.equation w hd.core.1) htT.le)
    hvt ((hI.initial w hd.core.1).trans hi.symm) t le_rfl
  have hsub := Icc_subset_Icc (neg_le_neg htT.le) htT.le
  have hu' (h : ℝ) (hh : |h| ≤ ρ) : solves F.radius F.gradient.grad (x h) (u h) |t| :=
    ⟨(hu h hh).1, fun s hs' => (hu h hh).2 s (hsub hs')⟩
  have hp := F.gradient.ray_amplitude F.subset hρ hu' hvt hd.core hi hd.physical
    ((hlim 2).mono hsub) t le_rfl
  exact ⟨v t, ⟨hctl t htT.le, ⟨hv t (abs_le.mp htT.le), hp.1⟩,
    fun m => (hstrong m).2.1 t (abs_le.mp htT.le), hp⟩,
    he.mono fun k hk => by simp only [toAmp, weightedAmp, hk]⟩

private theorem actualHistoryRay {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (hwait : ∀ {δ : ℝ} {x : ℝ → Amp} {w : Amp} {t : ℝ}, δ ∈ Ioc 0 e.small →
      SmoothEnergy (x 0) → xNorm 6 (x 0) ≤ δ → |t| ≤ e.time / δ →
      RayDerivative c x w → ∃ v, RayDerivative c (fun h => e.flow (x h) t) v)
    {d : History} (hd : Canonical.Regular e d) (z : Label) :
    ∃ v, RayDerivative c (fun h => Canonical.follow e d (h • energyData c z)) v := by
  induction d using List.reverseRecOn with
  | nil => exact ⟨energyData c z, rayDerivative_label c z⟩
  | append_singleton h a ih =>
    obtain ⟨v, hv⟩ := ih (regularAppendLeft e hd)
    have hk := hv.kick (Canonical.CarrierLabels.smoothLabels c a.1)
    obtain ⟨hs, δ, hδ, hb, ht⟩ := qualifiedAppendWait e hd
    have hw := hwait (w := v) hδ (by simpa only [zero_smul] using hs)
      (by simpa only [zero_smul] using hb) ht hk
    simpa only [followAppendWait] using hw

private theorem l2Limit_unique {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → Amp} {a b : Amp} (ha : L2Limit l u a) (hb : L2Limit l u b) :
    a =ᵐ[volume] b := by
  have he := tendsto_nhds_unique (l2_tendsto_ampLp ha) (l2_tendsto_ampLp hb)
  exact (frameRep_ampLp ha.1).symm.trans (he ▸ frameRep_ampLp hb.1)

private theorem tangent_inverse_agrees {c : Constants} {A B : Tangent}
    (h : ∀ z, A.direct (amplitude c.hbar z) =ᵐ[volume] B.direct (amplitude c.hbar z))
    {f : Amp} (hf : Amplitude f) : A.inverse f =ᵐ[volume] B.inverse f := by
  have hd (g : Amp) (hg : Amplitude g) : A.direct g =ᵐ[volume] B.direct g := by
    obtain ⟨z, hz⟩ := label_approx c.quantum hg
    have hzA (n : ℕ) := amplitude_valid c.quantum (z n)
    have hlim : L2Limit atTop (fun n => amplitude c.hbar (z n)) g :=
      ⟨hg, Eventually.of_forall hzA, (ampLp_tendsto hzA hg).mp hz⟩
    have ha := boundedReal_limit A.continuous.1 hlim
    have hb := boundedReal_limit B.continuous.1 hlim
    have he := tendsto_nhds_unique (l2_tendsto_ampLp ha)
      ((l2_tendsto_ampLp hb).congr fun n =>
        (ampLp_congr (mapValid A.continuous.1 (hzA n)) (mapValid B.continuous.1 (hzA n))
          (h (z n))).symm)
    exact (frameRep_ampLp ha.1).symm.trans (he ▸ frameRep_ampLp hb.1)
  have hu := mapValid A.continuous.2 hf
  have he := (hd _ hu).symm.trans (A.onto f hf).1
  exact ((B.onto _ hu).2).symm.trans
    (boundedReal_congr B.continuous.2 (mapValid B.continuous.1 hu) hf he)

private theorem abs_le_of_mem_signed {t T : ℝ} (ht : t ∈ uIcc 0 T) : |t| ≤ |T| := by
  change min 0 T ≤ t ∧ t ≤ max 0 T at ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans ht.1,
    ht.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

private theorem markedDate {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {d : History} {i : ℕ} {t : ℝ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (ht : t ∈ uIcc 0 (waitTime d i)) :
    Canonical.Regular e (atDate d i t) ∧ atDate d i t = d.take i ++ [(d[i].1, t)] := by
  have hwait : waitTime d i = d[i].2 := by simp [waitTime, hi]
  have hscaled : |t / waitTime d i| ≤ 1 := by
    by_cases hw : waitTime d i = 0
    · simp [hw]
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hw), one_mul]
      exact abs_le_of_mem_signed ht
  refine ⟨validStartsPrefixAt e hd hi hscaled, ?_⟩
  rw [atDate, prefixAt_eq d hi, ← hwait]
  by_cases hw : waitTime d i = 0
  · have ht₀ : t = 0 := by simpa [hw] using ht
    simp [ht₀]
  · rw [div_mul_cancel₀ _ hw]

/-- On one common size and time cap, the continuous signed Einstein wait
transport factors the inverse of any canonical history tangent at each date
of that wait, in Lebesgue a.e. amplitude coordinates. -/
theorem matchedEinstein_wait_marked_tangent {c : Constants} (F : EinsteinFlow c) :
    ∃ d₀ > 0, d₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow →
        e.small ≤ d₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∃ R : ℝ → Tangent,
          (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t) ∧
            (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.restart e d i) v t)) ∧
            (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.segment e d i t) v (-t)))) ∧
          (∀ a, Amplitude a →
            ContinuousOn (fun t => ampLp ((R t).direct a)) (uIcc 0 (waitTime d i)) ∧
            ContinuousOn (fun t => ampLp ((R t).inverse a)) (uIcc 0 (waitTime d i))) ∧
          ∀ (S : History → Tangent), Canonical.Linearizes e S →
            ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
              (S (atDate d i t)).inverse f =ᵐ[volume]
                (S (d.take i)).inverse ((R t).inverse f) := by
  obtain ⟨dR, hdR, hdRF, τR, hτR, hτRF, K, hK, hR⟩ := matchedEinstein_wait_transport F
  obtain ⟨dW, hdW, _, τW, hτW, _, hwait⟩ := actualWaitRay F
  refine ⟨min dR dW, lt_min hdR hdW, (min_le_left ..).trans hdRF,
    min τR τW, lt_min hτR hτW, (min_le_left ..).trans hτRF, K, hK, ?_⟩
  intro x e hflow hsmall htime d i hd hi
  obtain ⟨R, hB, hc⟩ := hR e hflow (hsmall.trans (min_le_left ..))
    (htime.trans (min_le_left ..)) hd hi
  refine ⟨R, hB, hc, ?_⟩
  have hsmallW := hsmall.trans (min_le_right dR dW)
  have htimeW := htime.trans (min_le_right τR τW)
  have hprefix : Canonical.Regular e (d.take i) :=
    regularAppendLeft e (by rwa [List.take_append_drop])
  intro S hS t ht f hf
  obtain ⟨hmarked, hdate⟩ := markedDate e hd hi ht
  change (S (atDate d i t)).inverse f =ᵐ[volume] (tangentComp (S (d.take i)) (R t)).inverse f
  apply tangent_inverse_agrees (c := c) (f := f) _ hf
  intro z
  obtain ⟨w, hw⟩ := actualHistoryRay e (fun {δ x w t} hδ hs hb ht hr => by
    obtain ⟨v, hv, _⟩ := hwait ⟨hδ.1, hδ.2.trans hsmallW⟩ hs hb
      (ht.trans (div_le_div_of_nonneg_right htimeW hδ.1.le)) hr
    exact ⟨v, by simpa only [hflow] using hv⟩) hprefix z
  have hpre := l2Limit_unique (hS _ hprefix z).2
    (by simpa only [variationQuotient, zero_smul] using hw.physical)
  let y (h : ℝ) := Canonical.follow e (d.take i) (h • energyData c z) + energyData c d[i].1
  have hy : y 0 = Canonical.restart e d i := by simp [y, Canonical.restart, hi]
  have hyRay : RayDerivative c y w := hw.kick (Canonical.CarrierLabels.smoothLabels c d[i].1)
  obtain ⟨hs, δ, hδ, hb, hbound⟩ := regular_restart e hd hi
  have htW : |t| ≤ τW / δ :=
    ((abs_le_of_mem_signed ht).trans hbound).trans (div_le_div_of_nonneg_right htimeW hδ.1.le)
  obtain ⟨v, hv, he⟩ := hwait ⟨hδ.1, hδ.2.trans hsmallW⟩
    (by rwa [hy]) (by rwa [hy]) htW hyRay
  have hcurve (h : ℝ) :
      Canonical.follow e (atDate d i t) (h • energyData c z) = F.flow (y h) t := by
    rw [hdate, followAppendWait, hflow]
  have hzero : Canonical.follow e (atDate d i t) = F.flow (y 0) t := by
    simpa only [zero_smul] using hcurve 0
  have hmarkedLimit := l2Limit_unique (hS _ hmarked z).2
    (by simpa only [variationQuotient, hcurve, hzero] using hv.physical)
  have hactual : toAmp c (F.tangent (Canonical.restart e d i) w t) =ᵐ[volume] toAmp c v := by
    rwa [← hy]
  have htransport := ((hB t ht).2.1 w hw.core).trans hactual
  exact hmarkedLimit.trans (htransport.symm.trans
    (boundedReal_congr (R t).continuous.1
      (mapValid (S (d.take i)).continuous.1 (amplitude_valid c.quantum z))
      hw.core.2 hpre).symm)


end QG.Scalar.Fields
