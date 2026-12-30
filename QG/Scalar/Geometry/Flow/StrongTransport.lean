import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Strong continuity of completed tangent transport on the physical space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson DifferenceProof

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem boundedReal_dist {A : Amp → Amp} {K : ℝ} (hA : BoundedReal A)
    (hK : ∀ f, Amplitude f → normAmp (A f) ≤ K * normAmp f)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp (A f)) (ampLp (A g)) ≤ K * dist (ampLp f) (ampLp g) := by
  have hAf := mapValid hA hf
  have hAg := mapValid hA hg
  calc
    _ = normAmp (A f - A g) := by
      rw [dist_eq_norm, ← ampLp_sub hAf hAg, ampLp_norm (amplitude_sub hAf hAg)]
    _ = normAmp (A (f - g)) := (normCongr (mapSub hA hf hg)).symm
    _ ≤ K * normAmp (f - g) := hK _ (amplitude_sub hf hg)
    _ = _ := by rw [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg)]

private theorem tangent_direct_continuousOn {c : Constants} {K : ℝ} {J : Set ℝ} {R : ℝ → Tangent}
    (hK : 1 ≤ K) (hR : ∀ t ∈ J, TangentBound K (R t))
    (hcore : ∀ v, AmpCore c v → ContinuousOn (fun t => ampLp ((R t).direct (toAmp c v))) J)
    {a : Amp} (ha : Amplitude a) : ContinuousOn (fun t => ampLp ((R t).direct a)) J := by
  obtain ⟨z, hz⟩ := label_approx c.quantum ha
  let v (n : ℕ) := energyData c (z n)
  have hv (n : ℕ) : AmpCore c (v n) :=
    ⟨QG.Canonical.CarrierLabels.smoothLabels c _, Fields.energy_toAmp c _⟩
  have hconv : Tendsto (fun n => ampLp (toAmp c (v n))) atTop (𝓝 (ampLp a)) :=
    hz.congr (fun n => (ampLp_congr (hv n).2 (amplitude_valid c.quantum _)
      (Fields.energy_toAmp_ae c _)).symm)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hUnif : TendstoUniformlyOn (fun n t => ampLp ((R t).direct (toAmp c (v n))))
      (fun t => ampLp ((R t).direct a)) atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hnear := Metric.tendsto_nhds.mp hconv (ε / K) (div_pos hε hK')
    filter_upwards [hnear] with n hn t ht
    have hlip := boundedReal_dist (R t).continuous.1
      (fun f hf => ((hR t ht).2 f hf).1) ha (hv n).2
    refine hlip.trans_lt ?_
    rw [dist_comm (ampLp a)]
    exact (mul_lt_mul_of_pos_left hn hK').trans_le (by rw [mul_comm, div_mul_cancel₀ _ hK'.ne'])
  exact hUnif.continuousOn (.of_forall fun n => hcore (v n) (hv n))

private theorem tangent_inverse_continuousOn {K : ℝ} {J : Set ℝ} {R : ℝ → Tangent}
    (hK : 1 ≤ K) (hR : ∀ t ∈ J, TangentBound K (R t))
    (hd : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) J)
    {a : Amp} (ha : Amplitude a) : ContinuousOn (fun t => ampLp ((R t).inverse a)) J := by
  intro s hs
  let b := (R s).inverse a
  have hb : Amplitude b := mapValid (R s).continuous.2 ha
  have hs' : ampLp ((R s).direct b) = ampLp a :=
    ampLp_congr (mapValid (R s).continuous.1 hb) ha ((R s).onto a ha).1
  have hK' : 0 < K := zero_lt_one.trans_le hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp (hd b hb s hs) (ε / K) (div_pos hε hK')
  change ∀ᶠ t in 𝓝[J] s, dist (ampLp ((R t).direct b)) (ampLp ((R s).direct b)) < ε / K at hnear
  rw [hs'] at hnear
  filter_upwards [self_mem_nhdsWithin, hnear] with t ht htd
  have htA : Amplitude ((R t).direct b) := mapValid (R t).continuous.1 hb
  have ht' : ampLp ((R t).inverse ((R t).direct b)) = ampLp b :=
    ampLp_congr (mapValid (R t).continuous.2 htA) hb ((R t).onto b hb).2
  have hlip := boundedReal_dist (R t).continuous.2
    (fun f hf => ((hR t ht).2 f hf).2) ha htA
  rw [ht', dist_comm (ampLp a)] at hlip
  refine hlip.trans_lt ((mul_lt_mul_of_pos_left htd hK').trans_le ?_)
  rw [mul_comm, div_mul_cancel₀ _ hK'.ne']

namespace EinsteinFlow

variable {c : Constants}

/-- The actual direct and inverse tangent maps can be chosen on a common
closed signed interval with strong continuity on every physical amplitude. -/
theorem amplitude_transport_continuous (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {δ : ℝ} {x : Amp}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        ∃ R : ℝ → ScalarModel.Tangent,
          (∀ t, |t| ≤ τ / δ → TangentBound K (R t) ∧
            (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent x v t)) ∧
            (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (F.flow x t) v (-t)))) ∧
          ∀ a, Amplitude a →
            ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc (-(τ / δ)) (τ / δ)) ∧
            ContinuousOn (fun t => ampLp ((R t).inverse a)) (Icc (-(τ / δ)) (τ / δ)) := by
  obtain ⟨d₁, hd₁, hd₁F, τ, hτ, hτF, K, hK, htransport⟩ := F.amplitude_transport
  obtain ⟨d₂, hd₂, _, L, _, hinterval⟩ := F.tangent_intervals
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left ..).trans hd₁F, τ, hτ, hτF, K, hK, ?_⟩
  intro δ x hδ hx hsize
  let T := τ / δ
  let J := Icc (-T) T
  have hδ₁ : δ ∈ Ioc 0 d₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδ₂ : δ ∈ Ioc 0 d₂ := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have htF : T ≤ F.time / δ := div_le_div_of_nonneg_right hτF hδ.1.le
  have hInt : F.TangentInterval L x (F.time / δ) := hinterval hδ₂ hx hsize
  classical
  let R (t : ℝ) : ScalarModel.Tangent := if ht : |t| ≤ T then
    (htransport hδ₁ hx hsize ht).choose else tangentId
  have hR (t : ℝ) (ht : |t| ≤ T) : TangentBound K (R t) ∧
      (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent x v t)) ∧
      (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (F.flow x t) v (-t))) := by
    dsimp only [R]
    rw [dite_eq_left ht]
    exact (htransport hδ₁ hx hsize ht).choose_spec
  have hcore (v : Amp) (hv : AmpCore c v) :
      ContinuousOn (fun t => ampLp ((R t).direct (toAmp c v))) J := by
    obtain ⟨hb, hc⟩ := hInt.physical hv
    have hj : J ⊆ Icc (-(F.time / δ)) (F.time / δ) := Icc_subset_Icc (neg_le_neg htF) htF
    apply (hc.mono hj).congr
    intro t ht
    have ht' : |t| ≤ T := abs_le.mpr ht
    have hval := mapValid (R t).continuous.1 hv.2
    exact ampLp_congr hval (hb t (ht'.trans htF)).1.2 ((hR t ht').2.1 v hv)
  have hBound (t : ℝ) (ht : t ∈ J) : TangentBound K (R t) := (hR t (abs_le.mpr ht)).1
  have hDirect (a : Amp) (ha : Amplitude a) :
      ContinuousOn (fun t => ampLp ((R t).direct a)) J :=
    tangent_direct_continuousOn hK hBound hcore ha
  exact ⟨R, hR, fun a ha => ⟨hDirect a ha, tangent_inverse_continuousOn hK hBound hDirect ha⟩⟩

end EinsteinFlow
end QG.Scalar.Geometry
