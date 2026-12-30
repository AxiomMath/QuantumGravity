import QG.Scalar.Measurements.Stations.Variation.StationVaryMatched
import QG.Scalar.Measurements.Stations.Variation.StationVaryDense
import QG.Scalar.Measurements.Stations.Variation.StationVaryVelocity
import QG.Scalar.Measurements.NullFaces.Flux.FaceSourceExtensionWeight
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! The actual held tangent preserves the half-energy graph with a common two-sided bound. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (AmpCore boundedReal_congr boundedReal_limit weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open Geometry.DifferenceProof (mapSub mapValid)
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem heldEnergy_xWeight_zero (f : Amp) : xWeight 0 f = f := by
  funext q
  simp only [xWeight,weightedAmp,pow_zero,one_smul]

private def heldEnergyWeight (b : ℝ) (f : Amp) : Amp :=
  weightedAmp f (fun q => Real.sqrt (b*‖q‖))

private theorem heldEnergyWeight_sub (b : ℝ) (f g : Amp) :
    heldEnergyWeight b (f-g) = heldEnergyWeight b f - heldEnergyWeight b g := by
  funext q
  exact smul_sub _ _ _

private theorem heldEnergyWeight_congr (b : ℝ) {f g : Amp} (h : f =ᵐ[volume] g) :
    heldEnergyWeight b f =ᵐ[volume] heldEnergyWeight b g := by
  filter_upwards [h] with q hq
  simp only [heldEnergyWeight,weightedAmp,hq]

private theorem heldEnergyWeight_toAmp (c : Constants) {b : ℝ} (hb : 0 ≤ b)
    {f : Amp} (hf : Amplitude f) :
    Amplitude (heldEnergyWeight b (toAmp c f)) ∧
      normAmp (heldEnergyWeight b (toAmp c f)) = Real.sqrt (b/c.hbar) * normAmp f := by
  have hEq : heldEnergyWeight b (toAmp c f) =ᵐ[volume] Real.sqrt (b/c.hbar) • f := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with q hq
    have hs : 0 < Real.sqrt (c.hbar * ‖q‖) :=
      Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hq))
    have hscale : (b/c.hbar) * (c.hbar * ‖q‖) = b*‖q‖ := by
      rw [← mul_assoc,div_mul_cancel₀ _ c.quantum.ne']
    change Real.sqrt (b*‖q‖) • ((Real.sqrt (c.hbar * ‖q‖))⁻¹ • f q) =
      Real.sqrt (b/c.hbar) • f q
    rw [← hscale,Real.sqrt_mul (div_nonneg hb c.quantum.le),smul_smul,mul_assoc,
      mul_inv_cancel₀ hs.ne',mul_one]
  exact ⟨amplitude_congr hEq.symm (QG.Scalar.Fields.line_valid hf _),
    (norm_congr hEq).trans (by rw [normAmp_real_smul _ hf,abs_of_nonneg (Real.sqrt_nonneg _)])⟩

private theorem heldEnergy_ratio (b : ℝ) (hb : 0 ≤ b) :
    let W := fun q : Space3 => Real.sqrt (b*‖q‖) / (1+b*‖q‖)
    BoundedReal (fun f => weightedAmp f W) ∧
      ∀ f : Amp, weightedAmp (weightedAmp f (fun q => 1+b*‖q‖)) W = heldEnergyWeight b f := by
  intro W
  have hden (q : Space3) : 0 < 1+b*‖q‖ := by positivity
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have hbound (q : Space3) : |W q| ≤ 1 := by
    dsimp only [W]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hden q).le), div_le_iff₀ (hden q), one_mul]
    refine Real.sqrt_le_iff.mpr ⟨(hden q).le,?_⟩
    have h : 0 ≤ b*‖q‖ := mul_nonneg hb (norm_nonneg q)
    nlinarith [sq_nonneg (b*‖q‖)]
  refine ⟨⟨1,fun f hf => ?_⟩,fun f => ?_⟩
  · have hx : X 0 f := by simpa only [X,heldEnergy_xWeight_zero] using hf
    obtain ⟨ha, hn⟩ := weighted_amplitude_of_X hx hW (B := 1) (fun q => by simpa using hbound q)
    refine ⟨ha,?_,fun g _ a => .of_eq ?_⟩
    · simpa only [xNorm,heldEnergy_xWeight_zero] using hn
    · funext q
      simp only [weightedAmp,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm (W q) a]
  · funext q
    change W q • ((1+b*‖q‖) • f q) = Real.sqrt (b*‖q‖) • f q
    rw [smul_smul,div_mul_cancel₀ _ (hden q).ne']

private theorem heldEnergy_mapLimit {T : Amp → Amp} (hT : BoundedReal T)
    {f : Amp} {g : ℕ → Amp} (hf : Amplitude f) (hg : ∀ n, Amplitude (g n))
    (h : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f))) :
    Tendsto (fun n => ampLp (T (g n))) atTop (𝓝 (ampLp (T f))) := by
  have hz := boundedReal_limit hT ⟨hf,.of_forall hg,(ampLp_tendsto hg hf).mp h⟩
  exact (ampLp_tendsto (fun n => mapValid hT (hg n)) hz.1).mpr hz.2.2

private theorem heldEnergy_extend (c : Constants) {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    {T : Amp → Amp} (hT : BoundedReal T)
    (hCore : ∀ g, AmpCore c g →
      Amplitude (heldEnergyWeight b (toAmp c g)) ∧
      Amplitude (heldEnergyWeight b (T (toAmp c g))) ∧
      normAmp (heldEnergyWeight b (toAmp c g)) ≤ K * normAmp (heldEnergyWeight b (T (toAmp c g))) ∧
      normAmp (heldEnergyWeight b (T (toAmp c g))) ≤ K * normAmp (heldEnergyWeight b (toAmp c g)))
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightedAmp f (fun q => 1+b*‖q‖))) :
    Amplitude (heldEnergyWeight b (T f)) ∧
      normAmp (heldEnergyWeight b f) ≤ K * normAmp (heldEnergyWeight b (T f)) ∧
      normAmp (heldEnergyWeight b (T f)) ≤ K * normAmp (heldEnergyWeight b f) := by
  obtain ⟨g,hg,hgraph,hin,hgraphLimit⟩ := stationVary_dense c hb hf hf₁
  obtain ⟨hRatio,hRatioEq⟩ := heldEnergy_ratio b hb
  let a := fun n => toAmp c (g n)
  let w := heldEnergyWeight b
  have ha (n : ℕ) : Amplitude (a n) := (hg n).2
  have hTa (n : ℕ) : Amplitude (T (a n)) := mapValid hT (ha n)
  have hwa (n : ℕ) : Amplitude (w (a n)) := (hCore (g n) (hg n)).1
  have hwTa (n : ℕ) : Amplitude (w (T (a n))) := (hCore (g n) (hg n)).2.1
  have hwf : Amplitude (w f) := by
    change Amplitude (heldEnergyWeight b f)
    rw [← hRatioEq f]
    exact mapValid hRatio hf₁
  have hwLimit : Tendsto (fun n => ampLp (w (a n))) atTop (𝓝 (ampLp (w f))) := by
    simpa only [hRatioEq] using heldEnergy_mapLimit hRatio hf₁ hgraph hgraphLimit
  have hout := heldEnergy_mapLimit hT hf ha hin
  have hdist (m n : ℕ) : dist (ampLp (w (T (a m)))) (ampLp (w (T (a n)))) ≤
      K * dist (ampLp (w (a m))) (ampLp (w (a n))) := by
    have hsub : toAmp c (g m-g n) = a m-a n := by
      funext q
      exact smul_sub _ _ _
    have hcore : AmpCore c (g m-g n) := by
      refine ⟨fun j => x_sub ((hg m).1 j) ((hg n).1 j),?_⟩
      rw [hsub]
      exact amplitude_sub (ha m) (ha n)
    have h := (hCore _ hcore).2.2.2
    rw [hsub,norm_congr (heldEnergyWeight_congr b (mapSub hT (ha m) (ha n))),
      heldEnergyWeight_sub,heldEnergyWeight_sub] at h
    simpa only [dist_eq_norm,← ampLp_sub (hwTa m) (hwTa n),
      ← ampLp_sub (hwa m) (hwa n),ampLp_norm (amplitude_sub (hwTa m) (hwTa n)),
      ampLp_norm (amplitude_sub (hwa m) (hwa n))] using h
  obtain ⟨v,hv⟩ := faceLimit_of_dist hwLimit hK hdist
  obtain ⟨hwTf,hEq⟩ := faceWeight_closed (fun q => Real.sqrt (b*‖q‖))
    hTa (mapValid hT hf) hwTa hout hv
  change Amplitude (w (T f)) at hwTf
  change ampLp (w (T f)) = v at hEq
  have hinNorm : Tendsto (fun n => normAmp (w (a n))) atTop (𝓝 (normAmp (w f))) := by
    simpa only [ampLp_norm (hwa _),ampLp_norm hwf] using hwLimit.norm
  have houtNorm : Tendsto (fun n => normAmp (w (T (a n)))) atTop (𝓝 (normAmp (w (T f)))) := by
    rw [← ampLp_norm hwTf,hEq]
    simpa only [ampLp_norm (hwTa _)] using hv.norm
  exact ⟨hwTf,le_of_tendsto_of_tendsto' hinNorm (houtNorm.const_mul K)
    (fun n => (hCore _ (hg n)).2.2.1),
    le_of_tendsto_of_tendsto' houtNorm (hinNorm.const_mul K) (fun n => (hCore _ (hg n)).2.2.2)⟩

/-- One seed cap and one constant control the ordinary and half-energy
norms of every held arm throughout the registered positive interval. -/
theorem stationHeldEnergy {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Set.Icc 0 (τ/2), ∀ L > 0, ∀ f : Amp,
    Amplitude f → Amplitude (weightedAmp f (fun q => 1+b*‖q‖)) →
    let v := weightedAmp f (fun q => Real.sqrt (b*‖q‖))
    let a := dilate L ((S [(B.z θ,t)]).direct f)
    let u := weightedAmp a (fun q => Real.sqrt (b*L*‖q‖))
    Amplitude a ∧ normAmp a ≤ K*normAmp f ∧ Amplitude u ∧
      normAmp v ≤ K*normAmp u ∧ normAmp u ≤ K*normAmp v := by
  let r := 3*τ/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d,hd,_,K,hK,M,hM,hMatched⟩ := stationVary_matched hF hr
  refine ⟨d,hd,max M K,hM.trans (le_max_left _ _),?_⟩
  intro χ hχ b p B hSize θ hθ t ht L hL f hf hf₁ v a u
  have hReg (s : ℝ) (hs : |s| = r) : Canonical.Regular e [(B.z θ,s)] := by
    apply (B.D θ).regular.2.2.2.2.2.2.2
    rw [B.slab]
    exact abs_lt.mp (hs.trans_lt (by unfold r; linarith only [hτ]))
  have ht' : t ∈ Ioo (-r) r := by
    unfold r
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨T,U,htT,htU,I,J,hBack,hBound,_,hMatch⟩ :=
    hMatched (hSize θ hθ).le (hReg (-r) (by rw [abs_neg,abs_of_pos hr]))
      (hReg r (abs_of_pos hr)) t ht'
  let A := (S [(B.z θ,t)]).direct
  have hA : BoundedReal A := (S [(B.z θ,t)]).continuous.1
  have hAf := mapValid hA hf
  have hb := B.spans.1.le
  have hCore (g : Amp) (hg : AmpCore c g) :
      Amplitude (heldEnergyWeight b (toAmp c g)) ∧
      Amplitude (heldEnergyWeight b (A (toAmp c g))) ∧
      normAmp (heldEnergyWeight b (toAmp c g)) ≤ K * normAmp (heldEnergyWeight b (A (toAmp c g))) ∧
      normAmp (heldEnergyWeight b (A (toAmp c g))) ≤ K * normAmp (heldEnergyWeight b (toAmp c g)) := by
    let q := F.tangent (energyData c (B.z θ)) g t
    let j := F.tangent (F.flow (energyData c (B.z θ)) t) q (-t)
    obtain ⟨hq,hforward⟩ := (I.physical hg).1 t htT.le
    have hjt : |-t| ≤ U := by rw [abs_neg]; linarith [abs_nonneg t]
    obtain ⟨hj,hback⟩ := (J.physical hq).1 (-t) hjt
    have hInv : F.tangent (energyData c (B.z θ)) j t =ᵐ[volume] q := by
      simpa only [neg_neg] using J.inverse I (t := -t) (by rwa [abs_neg])
        (by rw [abs_neg]; exact htT.le) hBack hq.1
    have hMatchG : A (toAmp c g) =ᵐ[volume] toAmp c q := hMatch.self_of_nhds g hg
    have hMatchJ : A (toAmp c j) =ᵐ[volume] toAmp c q := by
      refine (hMatch.self_of_nhds j hj).trans ?_
      filter_upwards [hInv] with k hk
      simp only [toAmp,weightedAmp,hk]
    have hAgree : toAmp c j =ᵐ[volume] toAmp c g := by
      let P := S [(B.z θ,t)]
      exact ((P.onto _ hj.2).2).symm.trans
        ((boundedReal_congr P.continuous.2 (mapValid hA hj.2) (mapValid hA hg.2)
          (hMatchJ.trans hMatchG.symm)).trans (P.onto _ hg.2).2)
    have hValid {v : Amp} (hv : AmpCore c v) : Amplitude v := by
      simpa only [X,heldEnergy_xWeight_zero] using hv.1 0
    obtain ⟨hi,hi'⟩ := heldEnergyWeight_toAmp c hb (hValid hg)
    obtain ⟨ho,ho'⟩ := heldEnergyWeight_toAmp c hb (hValid hq)
    obtain ⟨_,hj'⟩ := heldEnergyWeight_toAmp c hb (hValid hj)
    have he := heldEnergyWeight_congr b hMatchG
    refine ⟨hi,amplitude_congr he.symm ho,?_⟩
    rw [norm_congr he,ho']
    constructor
    · rw [← norm_congr (heldEnergyWeight_congr b hAgree),hj']
      simpa only [mul_left_comm K] using
        mul_le_mul_of_nonneg_left hback (Real.sqrt_nonneg (b/c.hbar))
    · rw [hi']
      simpa only [mul_left_comm K] using
        mul_le_mul_of_nonneg_left hforward (Real.sqrt_nonneg (b/c.hbar))
  obtain ⟨hw,hLower,hUpper⟩ :=
    heldEnergy_extend c hb (zero_lt_one.trans_le hK) hA hCore hf hf₁
  have hu : u = dilate L (heldEnergyWeight b (A f)) := by
    funext q
    have he : b*‖L • q‖ = b*L*‖q‖ := by rw [norm_smul,Real.norm_of_nonneg hL.le,mul_assoc]
    change Real.sqrt (b*L*‖q‖) • (L ^ (3/2 : ℝ) • A f (L • q)) =
      L ^ (3/2 : ℝ) • (Real.sqrt (b*‖L • q‖) • A f (L • q))
    rw [he,smul_comm]
  have hNorm : normAmp u = normAmp (heldEnergyWeight b (A f)) := by
    rw [hu,normAmp,dilate_pair hL]
    rfl
  have hAmp : normAmp a = normAmp (A f) := by
    change normAmp (dilate L (A f)) = normAmp (A f)
    simp only [normAmp,dilate_pair hL]
  refine ⟨dilate_valid hL hAf,?_,hu.symm ▸ dilate_valid hL hw,?_,?_⟩
  · rw [hAmp]
    exact ((hBound.self_of_nhds.2 f hf).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · rw [hNorm]
    exact hLower.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · rw [hNorm]
    exact hUpper.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
