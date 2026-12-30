import QG.Scalar.Geometry.Normalization.CalibrationEntranceUniformVariance
import QG.Scalar.Geometry.Normalization.CalibrationPhysicalPrior
import QG.Scalar.Geometry.Normalization.CoreExtension
import QG.Scalar.Geometry.Spacetime.Restart

/-! The actual diagonal tangent and the zero-wait variance target. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration DifferenceProof

open private L2Limit_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 1200000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem entrance_ampLp_limit {ι : Type} {l : Filter ι} {u : ι → Amp} {f : Amp}
    (h : L2Limit l u f) : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine h.2.2.congr' (h.2.1.mono fun i hi => ?_)
  change normAmp (u i - f) = dist (ampLp (u i)) (ampLp f)
  rw [dist_eq_norm, ← ampLp_sub hi h.1, ampLp_norm (amplitude_sub hi h.1)]

private theorem entrance_limit_unique {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → Amp}
    {f h : Amp} (hf : L2Limit l u f) (hh : L2Limit l u h) : f =ᵐ[volume] h := by
  have he := tendsto_nhds_unique (entrance_ampLp_limit hf) (entrance_ampLp_limit hh)
  exact (frameRep_ampLp hf.1).symm.trans (he ▸ frameRep_ampLp hh.1)

/-- On the diagonal the supplied tangent is the identity in the ordinary
Lebesgue square-integrable amplitudes, by the actual entrance identity. -/
theorem continuation_tangent_entrance (A : Canonical.BH.Continuation g J)
    (a : ℝ) {f : Amp} (hf : Amplitude f) :
    (A.tangent a a).direct f =ᵐ[volume] f ∧ (A.tangent a a).inverse f =ᵐ[volume] f := by
  obtain ⟨I, _, _, hI, _, _, _, _, _, d, hd, _, _, _, _, hMove⟩ :=
    A.moves {a} isCompact_singleton
  have ha : a ∈ ({a} : Set ℝ) := mem_singleton _
  obtain ⟨hBase, hFam, _, hEntrance, _⟩ := hMove a ha
  have hLabel (z : Label) : (A.tangent a a).direct (amplitude 1 z) =ᵐ[volume] amplitude 1 z := by
    let y := A.y a
    let v := energyData units z
    let q (h : ℝ) := toAmp units (h⁻¹ • (A.flow a a (y + h • v) - A.flow a a y))
    have hv : SmoothEnergy v := QG.Canonical.CarrierLabels.smoothLabels units z
    have hy : SmoothEnergy y := (A.lift a).2.1
    have hBase₀ : A.flow a a y =ᵐ[volume] y := hBase a (hI ha)
    have hSmall : ∀ᶠ h : ℝ in 𝓝 0, |h| * xNorm 6 v < d := by
      have hc : Continuous (fun h : ℝ => |h| * xNorm 6 v) :=
        continuous_abs.mul continuous_const
      exact (hc.continuousAt (x := 0)).eventually
        (gt_mem_nhds (show |(0 : ℝ)| * xNorm 6 v < d by simpa using hd))
    have he : ∀ᶠ h : ℝ in 𝓝[≠] 0, q h =ᵐ[volume] amplitude 1 z := by
      filter_upwards [hSmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hn
      have hs : h ≠ 0 := hn
      have hz : SmoothEnergy (y + h • v) := fun m => x_add (hy m) (x_smul h (hv m))
      have hnrm : xNorm 6 ((y + h • v) - y) < d := by
        rw [show y + h • v - y = h • v by abel, xNorm_smul h (hv 6)]
        exact hh
      have hr := (hEntrance (y + h • v) ⟨hz, hnrm⟩).1
      refine (show q h =ᵐ[volume] toAmp units v from ?_).trans (Fields.energy_toAmp_ae units z)
      filter_upwards [hr, hBase₀] with k h₁ h₂
      have hmul : h⁻¹ • ((y + h • v) - y) = v := by
        rw [show y + h • v - y = h • v by abel, smul_smul, inv_mul_cancel₀ hs, one_smul]
      simpa only [q, toAmp, weightedAmp, Pi.smul_apply, Pi.sub_apply, h₁, h₂] using
        congrArg (fun F : Amp => ((Real.sqrt (units.hbar * ‖k‖))⁻¹ : ℝ) • F k) hmul
    have hf₀ : Amplitude (amplitude 1 z) := amplitude_valid units.quantum z
    have hConst : L2Limit (𝓝[≠] (0 : ℝ)) (fun _ => amplitude 1 z) (amplitude 1 z) := by
      refine ⟨hf₀, Eventually.of_forall fun _ => hf₀, ?_⟩
      simp only [sub_self, normAmp_zero]
      exact tendsto_const_nhds
    exact entrance_limit_unique ((hFam a ha).2 z)
      (L2Limit_congr (he.mono fun _ h => h.symm) EventuallyEq.rfl hConst)
  let S := A.tangent a a
  have hDirect (u : Amp) (hu : Amplitude u) : S.direct u =ᵐ[volume] u := by
    obtain ⟨z, hz⟩ := label_approx units.quantum hu
    have hA (k : ℕ) : Amplitude (amplitude 1 (z k)) := amplitude_valid units.quantum _
    have hlim : L2Limit atTop (fun k => amplitude 1 (z k)) u :=
      ⟨hu, Eventually.of_forall hA, (ampLp_tendsto hA hu).mp hz⟩
    have hImage := boundedReal_limit S.continuous.1 hlim
    have hImage' := L2Limit_congr (Eventually.of_forall fun k => hLabel (z k))
      EventuallyEq.rfl hImage
    exact entrance_limit_unique hImage' hlim
  exact ⟨hDirect f hf, (hDirect _ (mapValid S.continuous.2 hf)).symm.trans (S.onto f hf).1⟩

/-- A signed finite covariance preparation has the same Gaussian
quadratic form on equal Lebesgue amplitude classes. -/
theorem prior_gaussian_congr {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) {f h : Amp} (hf : Amplitude f) (hh : Amplitude h)
    (he : f =ᵐ[volume] h) : gaussian p n S f = gaussian p n S h := by
  have hF := D.square f hf
  have hH := D.square h hh
  have hs (i : Fin D.size) : signal (D.dir i) f = signal (D.dir i) h := by
    unfold signal pairAmp
    congr 2
    apply integral_congr_ae
    filter_upwards [he] with k hk
    rw [hk]
  simp only [hs, normCongr he] at hF
  linarith only [hF, hH]

/-- The loaded variance clause of the transported comparison, on its
zero-wait diagonal, uses exactly the inverse tangent probe in the
canonical definition. -/
theorem calibration_comparison_entrance_variance_on_ladder {c : Constants} {x : Realized c}
    {w : Field x} {A : Canonical.BH.Continuation g J} (p : Prior) (l : Ladder)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b)
    (T : ∀ a n, Control p w A a n) {K : Set ℝ} (hK : IsCompact K)
    (hy : ∀ a ∈ K, Amplitude (toAmp units (A.y a)))
    (hv : ∀ a ∈ K, ∀ n, Amplitude (T a n).velocity)
    (hT : ∀ᶠ R in atTop, ∀ a ∈ K, physical (T a (l.index R)) R)
    {f : Amp} (hf : Annular f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ a ∈ K,
      |centred (controlLaw (T a (l.index R)) R a) f -
        gaussian p (l.index R) (A.tangent a p.date) ((A.tangent a a).inverse f)| ≤ ε := by
  filter_upwards [calibration_entranceVariance_on_ladder p l E F b hx T hK hy hv hT hf hε]
    with R hR a ha
  have he := (continuation_tangent_entrance A a hf.1).2
  rw [prior_gaussian_congr (T a (l.index R)).diff
    (mapValid (A.tangent a a).continuous.2 hf.1) hf.1 he]
  exact hR a ha

/-- When the entrance is the prior epoch, the actual loaded control and
the actual physical blank have vanishing net covariance on the same ladder. -/
theorem calibration_net_when_entrance_is_prior {c : Constants} {x : Realized c}
    {w : Field x} (A : Canonical.BH.Continuation g J) (p : Prior) (l : Ladder)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b)
    (T : ∀ a n, Control p w A a n)
    (hy : Amplitude (toAmp units (A.y p.date)))
    (hv : ∀ n, Amplitude (T p.date n).velocity)
    (hT : ∀ᶠ R in atTop, physical (T p.date (l.index R)) R)
    {f h : Amp} (hf : Annular f) (hh : Annular h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop,
      |net (controlLaw (T p.date (l.index R)) R p.date) (column w p.date R p.date x.o) f h| ≤ ε := by
  let K := ({p.date} : Set ℝ)
  have hK : IsCompact K := isCompact_singleton
  have hVariance (q : Amp) (hq : Annular q) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ R in atTop, ∀ a ∈ K,
        let S := A.tangent a p.date
        |centred (controlLaw (T a (l.index R)) R p.date) q -
          gaussian p (l.index R) S (S.inverse q)| ≤ η := by
    have hZero := calibration_comparison_entrance_variance_on_ladder p l E F b hx T hK
      (fun a ha => (mem_singleton_iff.mp ha).symm ▸ hy)
      (fun a ha => (mem_singleton_iff.mp ha).symm ▸ hv)
      (hT.mono fun R hR a ha => (mem_singleton_iff.mp ha).symm ▸ hR)
      hq hη
    exact hZero.mono fun R hR a ha => by
      have he : a = p.date := mem_singleton_iff.mp ha
      subst a
      exact hR p.date (mem_singleton _)
  have hNet := calibration_prior_net_of_control_variance w hAssigned E F b hx A p l T hK
    hVariance f h hf hh ε hε
  exact hNet.mono fun R hR => hR p.date (mem_singleton _)

end QG.Scalar.Geometry
