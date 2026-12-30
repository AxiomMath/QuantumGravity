import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossingCalculus
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossingProduct
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedSignedEvolution
import QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitAllOrders
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalDuhamelWeights
import QG.Scalar.Scattering.Collision.Mixed.MixedTimedMiddle

/-! Smooth finite Wick approximations on the exact angular and time measures. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private crossingKernelLp_decode from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalDuhamelWeights
open private fixedTotalWeightDecode_zero_apply from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedMarkOrdinary
open private contDiff_banach_exp from QG.Scalar.Scattering.Collision.Generators.TimedDuhamelJetRecursion
open private contDiffOn_timeSlice from QG.Scalar.Scattering.Collision.Mixed.ExactDressedPhysicalExitLogJetBounds
open private RestSum Op₀ Col Crossing
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossingProduct

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 180000

private abbrev decoder₂ : Op₀ := fixedTotalWeightDecode 2 (by norm_num)

private def crossingComposeDecoder : Op₀ →L[ℝ] Op₀ :=
  ((ContinuousLinearMap.mul ℂ Op₀).flip decoder₂).restrictScalars ℝ

private theorem crossingComposeDecoder_apply (U : Op₀) (u : RestSum) :
    crossingComposeDecoder U u = U (decoder₂ u) := rfl

private theorem crossingKernelLp_crossingComposeDecoder
    (U : Op₀) (f g : Col) {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W) :
    crossingKernelLp U f (decoder₂.compLp g) hω hW hωB =
      crossingKernelLp (crossingComposeDecoder U) f g hω hW hωB := by
  let I := ContinuousLinearMap.id ℂ RestSum
  have hId : I.compLp f = f := by
    apply Lp.ext
    exact I.coeFn_compLp f
  have he := crossingKernelLp_decode U (crossingComposeDecoder U) I decoder₂ (fun _ => rfl)
    f g hω hW hωB
  rw [show I.adjoint = I from ContinuousLinearMap.adjoint_id,hId] at he
  exact he

private theorem mixedRestTimedCrossing_rightDecode
    (K : ℝ × ℝ → Op₀) (f g : ℝ × ℝ → Col)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W) :
    mixedRestDuhamelKernel K f (fun s => decoder₂.compLp (g s)) hω hW hωB =
      mixedRestDuhamelKernel (crossingComposeDecoder ∘ K) f g hω hW hωB := by
  unfold mixedRestDuhamelKernel
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => crossingKernelLp_crossingComposeDecoder (K s) (f s) (g s) hω hW hωB

/-- The original two dressed columns with the finite Wick exponential
inserted at the exact elapsed time on the full ordered time triangle. -/
def fixedTotalTimedCrossingCut
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W)
    (N : ℕ) (x : ℝ) : Crossing :=
  mixedRestDuhamelKernel
    (fun s => exp ((s.2-s.1) • fixedTotalTimedSignedGenerator c T N x))
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ (restTrialPoint c x) (s.2-1))
    (fun s => fixedTotalDressedPhysicalMixedColumn A c β hβ (restTrialPoint c x) s.1) hω hW hωB

private theorem contDiffOn_timedCrossingExp {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {n : ℕ} {S : Set ℝ} {K : ℝ → E}
    (hK : ContDiffOn ℝ n K S) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => exp (p.2 • K p.1)) (Prod.fst ⁻¹' S) := by
  have hK' : ContDiffOn ℝ n (fun p : ℝ × ℝ => K p.1) (Prod.fst ⁻¹' S) :=
    hK.comp contDiff_fst.contDiffOn (fun _ hp => hp)
  exact (contDiff_banach_exp n).comp_contDiffOn (contDiff_snd.contDiffOn.smul hK')

private theorem contDiffOn_timedCrossingOperatorExp {n : ℕ} {S : Set ℝ} {K : ℝ → Op₀}
    (hK : ContDiffOn ℝ n K S) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => exp (p.2 • K p.1)) (Prod.fst ⁻¹' S) := by
  let timedCrossingOperatorRealAlgebra : NormedAlgebra ℝ Op₀ := NormedAlgebra.restrictScalars ℝ ℂ _
  exact contDiffOn_timedCrossingExp (E := Op₀) hK

private theorem contDiffOn_crossingTimeReparam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {S T : Set ℝ} (hST : S ⊆ T) (F : ℝ → ℝ → E)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ => F p.1 p.2) (Prod.fst ⁻¹' T))
    (t : ℝ × ℝ → ℝ) (ht : ContDiff ℝ n t) :
    ContDiffOn ℝ n (fun p : ℝ × (ℝ × ℝ) => F p.1 (t p.2)) (Prod.fst ⁻¹' S) := by
  let φ (p : ℝ × (ℝ × ℝ)) := (p.1,t p.2)
  have hφ : ContDiff ℝ n φ := contDiff_fst.prodMk (ht.comp contDiff_snd)
  have hMaps : MapsTo φ (Prod.fst ⁻¹' S) (Prod.fst ⁻¹' T) := fun _ hp => hST hp
  exact hF.comp hφ.contDiffOn hMaps

private theorem contDiffOn_timedCrossingIntegrand {n : ℕ} {S T : Set ℝ} (hST : S ⊆ T)
    (U : ℝ → ℝ → Op₀) (f g : ℝ → ℝ → Col)
    (hU : ContDiffOn ℝ n (fun p : ℝ × ℝ => U p.1 p.2) (Prod.fst ⁻¹' S))
    (hf : ContDiffOn ℝ n (fun p : ℝ × ℝ => f p.1 p.2) (Prod.fst ⁻¹' T))
    (hg : ContDiffOn ℝ n (fun p : ℝ × ℝ => g p.1 p.2) (Prod.fst ⁻¹' T))
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W) :
    ContDiffOn ℝ n (fun p : ℝ × (ℝ × ℝ) =>
      -crossingKernelLp (U p.1 (p.2.2-p.2.1)) (f p.1 (p.2.2-1)) (g p.1 p.2.1) hω hW hωB)
      (Prod.fst ⁻¹' S) := by
  have hMiddle := contDiffOn_crossingTimeReparam (S := S) (T := S) Subset.rfl U hU
    (fun t => t.2-t.1) (contDiff_snd.sub contDiff_fst)
  have hLeft := contDiffOn_crossingTimeReparam hST f hf (fun t => t.2-1) (contDiff_snd.sub contDiff_const)
  have hRight := contDiffOn_crossingTimeReparam hST g hg Prod.fst contDiff_fst
  exact contDiffOn_neg_crossingKernelLp hω hW hωB hMiddle hLeft hRight

private theorem timedCrossingIntegrand_aestronglyMeasurable {S : Set ℝ} {x : ℝ} (hx : x ∈ S)
    (U : ℝ × (ℝ × ℝ) → Op₀) (f g : ℝ × (ℝ × ℝ) → Col)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W)
    (h : ContinuousOn (fun p => -crossingKernelLp (U p) (f p) (g p) hω hW hωB) (Prod.fst ⁻¹' S)) :
    AEStronglyMeasurable (fun s => crossingKernelLp (U (x,s)) (f (x,s)) (g (x,s)) hω hW hωB)
      mixedDuhamelMeasure := by
  let φ (s : ℝ × ℝ) := (x,s)
  have hφ : Continuous φ := continuous_const.prodMk continuous_id
  have hMap : MapsTo φ univ (Prod.fst ⁻¹' S) := fun _ _ => hx
  have hNeg : Continuous (fun s : ℝ × ℝ => -crossingKernelLp (U (x,s)) (f (x,s)) (g (x,s)) hω hW hωB) :=
    h.comp_continuous hφ (fun s => hMap (mem_univ s))
  have hPos := hNeg.neg
  change Continuous (fun s : ℝ × ℝ => -(-crossingKernelLp (U (x,s)) (f (x,s)) (g (x,s)) hω hW hωB)) at hPos
  simpa only [neg_neg] using hPos.aestronglyMeasurable (μ := mixedDuhamelMeasure)

/-- Bounds on the two ends on the same open angular chart, with the
right column also available in the two-unit occupation weight. -/
def MixedTimedEnds (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (SExit : Set ℝ)
    (CE : ℕ → ℝ) (pE : ℕ → ℕ) : Prop :=
  let left (y s : ℝ) := fixedTotalDressedPhysicalMixedColumn A c β hβ (restTrialPoint c y) s
  (∀ k, 0 ≤ CE k) ∧ ∃ right : ℝ → ℝ → Col, ∀ k : ℕ,
      (∀ y ∈ SExit, ∀ s, decoder₂.compLp (right y s) = left y s) ∧
      ContDiffOn ℝ k (fun p : ℝ × ℝ => right p.1 p.2) (Prod.fst ⁻¹' SExit) ∧
      ContDiffOn ℝ k (fun p : ℝ × ℝ => left p.1 p.2) (Prod.fst ⁻¹' SExit) ∧
      ∀ j ≤ k, ∀ x ∈ SExit, ∀ s : ℝ, |s| ≤ 1 →
        ‖iteratedDeriv j (fun y => right y s) x‖ ≤
          CE k * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^(pE k) ∧
        ‖iteratedDeriv j (fun y => left y s) x‖ ≤
          CE k * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^(pE k)

set_option maxHeartbeats 2000000 in
/-- The middle can vary with the mass independently of the local
angular representative. Both cutoffs and both endpoints use the same
time triangle and the same measured strong limit. -/
theorem fixedTotalTimedCrossingCut_logJets
    {A : CollisionData} {c : Constants} {β : ℝ → ℝ} {hβ : ContinuousOn β (Ioi 0)}
    {T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)}
    {G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)}
    {Chart SExit : Set ℝ} {CE D : ℕ → ℝ} {pE : ℕ → ℕ}
    (hChart : IsOpen Chart) (hIn : ∀ y ∈ Chart, y ∈ SExit)
    (hEnds : MixedTimedEnds A c β hβ SExit CE pE)
    (hMiddle : MixedTimedMiddle c Chart T G D)
    {ω : AngularIndex × AngularIndex → ℂ}
    (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W) :
    let F := fixedTotalTimedCrossingCut A c β hβ T hω hW hωB
    (∀ N (k : ℕ), ContDiffOn ℝ k (F N) Chart) ∧
    (∀ x ∈ Chart, Tendsto (fun N => F N x) atTop
      (𝓝 (fixedTotalPhysicalMixedDuhamel A c β hβ (restTrialPoint c x) (G x) hω hW hωB))) ∧
    ∀ N k, ∀ x ∈ Chart,
      ‖iteratedDeriv k (F N) x‖ ≤
        ((2 : ℝ)^(k+k) * D k * CE k * CE k * mixedDuhamelMeasure.real univ) *
          W * Real.exp (3*x) * (1+|x|)^(pE k + pE k) := by
  intro F
  obtain ⟨hCE,right,hEndpoint⟩ := hEnds
  let P := restTrialPoint c
  let K := fixedTotalTimedSignedGenerator c T
  have hD := hMiddle.nonneg
  let left (y s : ℝ) := fixedTotalDressedPhysicalMixedColumn A c β hβ (P y) s
  let raw (N : ℕ) (y t : ℝ) := exp (t • K N y)
  let middle (N : ℕ) (y t : ℝ) := crossingComposeDecoder (raw N y t)
  have hRaw (N k : ℕ) : ContDiffOn ℝ k (fun p : ℝ × ℝ => raw N p.1 p.2) (Prod.fst ⁻¹' Chart) := by
    have hK : ContDiffOn ℝ k (K N) Chart := hMiddle.smooth N k
    exact contDiffOn_timedCrossingOperatorExp hK
  have hMid (N k : ℕ) :
      ContDiffOn ℝ k (fun p : ℝ × ℝ => middle N p.1 p.2) (Prod.fst ⁻¹' Chart) :=
    crossingComposeDecoder.contDiff.comp_contDiffOn (hRaw N k)
  let Φ (N : ℕ) (p : ℝ × (ℝ × ℝ)) :=
    -crossingKernelLp (middle N p.1 (p.2.2-p.2.1)) (left p.1 (p.2.2-1)) (right p.1 p.2.1) hω hW hωB
  have hΦ (N k : ℕ) : ContDiffOn ℝ k (Φ N) (Prod.fst ⁻¹' Chart) :=
    contDiffOn_timedCrossingIntegrand (fun y hy => hIn y hy) (middle N) left right
      (hMid N k) (hEndpoint k).2.2.1 (hEndpoint k).2.1 hω hW hωB
  have hDecode (x : ℝ) (hx : x ∈ Chart) :
      (fun s : ℝ × ℝ => left x s.1) = fun s => decoder₂.compLp (right x s.1) :=
    funext fun s => ((hEndpoint 0).1 x (hIn x hx) s.1).symm
  have hEncoding (N : ℕ) (x : ℝ) (hx : x ∈ Chart) :
      F N x = mixedRestDuhamelKernel (fun s => middle N x (s.2-s.1))
        (fun s => left x (s.2-1)) (fun s => right x s.1) hω hW hωB := by
    change mixedRestDuhamelKernel (fun s => raw N x (s.2-s.1)) (fun s => left x (s.2-1))
      (fun s => left x s.1) hω hW hωB = _
    rw [hDecode x hx]
    exact mixedRestTimedCrossing_rightDecode _ _ _ hω hW hωB
  let FEncode (N : ℕ) (x : ℝ) := ∫ s, Φ N (x,s) ∂mixedDuhamelMeasure
  have hEq (N : ℕ) (x : ℝ) (hx : x ∈ Chart) : F N x = FEncode N x := by
    rw [hEncoding N x hx]
    exact (integral_neg (μ := mixedDuhamelMeasure) _).symm
  refine ⟨fun N k => ((timeTriangle_integral_logJets hChart (Φ N) (hΦ N)).1 k).congr (hEq N),?_ ,?_⟩
  · intro x hx
    let limit (s : ℝ × ℝ) := crossingComposeDecoder (fixedTotalCrossingMiddle (P x) (P x).property (G x) s)
    have hProp (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
        (∀ N, ‖middle N x (s.2-s.1)‖ ≤ 2) ∧ ‖limit s‖ ≤ 2 ∧
        ∀ v, Tendsto (fun N => middle N x (s.2-s.1) v) atTop (𝓝 (limit s v)) := by
      have hElapsed := (mixedDuhamelTimes_abs s hs).1
      obtain ⟨E,U,hE,hU,hEn,hUn,hLim⟩ := hMiddle.propagate x hx (s.2-s.1) hElapsed
      have hEeq (N : ℕ) : E N = middle N x (s.2-s.1) := by
        apply ContinuousLinearMap.ext
        intro u
        change E N u = crossingComposeDecoder (raw N x (s.2-s.1)) u
        rw [crossingComposeDecoder_apply]
        simpa only [fixedTotalWeightDecode_zero_apply,raw,K,decoder₂] using hE N u
      have hUeq : U = limit s := by
        apply ContinuousLinearMap.ext
        intro u
        change U u = crossingComposeDecoder (fixedTotalCrossingMiddle (P x) (P x).property (G x) s) u
        rw [crossingComposeDecoder_apply]
        change U u = (fixedTotalRestGroup (P x) (P x).property (G x)).U (s.2-s.1) (decoder₂ u)
        simpa only [fixedTotalWeightDecode_zero_apply,P,decoder₂] using hU u
      exact ⟨fun N => hEeq N ▸ hEn N,hUeq ▸ hUn,
        fun v => by simpa only [hEeq,hUeq] using hLim v⟩
    have hLimitEq : fixedTotalPhysicalMixedDuhamel A c β hβ (P x) (G x) hω hW hωB =
        mixedRestDuhamelKernel limit (fun s => left x (s.2-1)) (fun s => right x s.1)
          hω hW hωB := by
      change mixedRestDuhamelKernel (fixedTotalCrossingMiddle (P x) (P x).property (G x))
        (fun s => left x (s.2-1)) (fun s => left x s.1) hω hW hωB = _
      rw [hDecode x hx]
      exact mixedRestTimedCrossing_rightDecode _ _ _ hω hW hωB
    rw [hLimitEq]
    simp_rw [hEncoding _ x hx]
    let e := CE 0 * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^(pE 0)
    have he : 0 ≤ e := by unfold e; positivity [hCE 0]
    have hTimes : ∀ᵐ s ∂mixedDuhamelMeasure, s ∈ mixedDuhamelTimes :=
      ae_restrict_mem measurableSet_mixedDuhamelTimes
    apply tendsto_mixedRestDuhamelKernel (K := fun N s => middle N x (s.2-s.1)) (K₀ := limit)
      (f := fun _ s => left x (s.2-1)) (f₀ := fun s => left x (s.2-1))
      (g := fun _ s => right x s.1) (g₀ := fun s => right x s.1) (C := 2) (B := e) (D := e)
      hω hW (by norm_num) he hωB ?_ ?_ ?_ ?_
      (ae_of_all _ fun _ => tendsto_const_nhds) (ae_of_all _ fun _ => tendsto_const_nhds)
    · exact Eventually.of_forall fun N =>
        timedCrossingIntegrand_aestronglyMeasurable hx
          (fun p => middle N p.1 (p.2.2-p.2.1)) (fun p => left p.1 (p.2.2-1)) (fun p => right p.1 p.2.1)
          hω hW hωB (hΦ N 0).continuousOn
    · exact Eventually.of_forall fun N s hs => by
        have h := (hEndpoint 0).2.2.2 0 le_rfl x (hIn x hx)
        exact ⟨(hProp s hs).1 N,
          by simpa only [iteratedDeriv_zero] using (h _ (mixedDuhamelTimes_abs s hs).2.1).2,
          by simpa only [iteratedDeriv_zero] using (h _ (mixedDuhamelTimes_abs s hs).2.2).1⟩
    · exact hTimes.mono fun s hs => (hProp s hs).2.1
    · exact hTimes.mono fun s hs => (hProp s hs).2.2
  · intro N k x hx
    have hMPrice (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : |t| ≤ 1) :
        ‖iteratedDeriv j (fun y => middle N y t) x‖ ≤ D k := by
      obtain ⟨U,hU,hUn⟩ := hMiddle.bounds x hx t ht N k j hj
      have hDiff := ((contDiffOn_timeSlice (hRaw N j) t) x hx).contDiffAt (hChart.mem_nhds hx)
      have hDeri : iteratedDeriv j (fun y => middle N y t) x =
          crossingComposeDecoder (iteratedDeriv j (fun y => raw N y t) x) :=
        congrArg (fun D => D (fun _ => 1)) (crossingComposeDecoder.iteratedFDeriv_comp_left hDiff le_rfl)
      have he : U = iteratedDeriv j (fun y => middle N y t) x := by
        rw [hDeri]
        apply ContinuousLinearMap.ext
        intro u
        rw [crossingComposeDecoder_apply]
        have hp := DFunLike.congr_fun hU u
        change fixedTotalWeightDecode 0 le_rfl (U u) =
          (iteratedDeriv j (fun y => raw N y t) x) (decoder₂ u) at hp
        simpa only [fixedTotalWeightDecode_zero_apply] using hp
      rw [← he]
      exact hUn
    have hEventually : F N =ᶠ[𝓝 x] FEncode N :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Chart from hChart.mem_nhds hx).mono fun y hy => hEq N y hy
    rw [hEventually.iteratedDeriv_eq k,(timeTriangle_integral_logJets hChart (Φ N) (hΦ N)).2 k x hx]
    let e := CE k * Real.exp ((3/2 : ℝ)*x) * (1+|x|)^(pE k)
    have he : 0 ≤ e := by unfold e; positivity [hCE k]
    have hPoint (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
        ‖iteratedDeriv k (fun y => Φ N (y,s)) x‖ ≤
          (2 : ℝ)^(k+k) * W * D k * e * e := by
      have h := (hEndpoint k).2.2.2
      exact norm_iteratedDeriv_neg_crossingKernelLp hω hW hωB hChart hx
        (contDiffOn_timeSlice (hMid N k) (s.2-s.1))
        ((contDiffOn_timeSlice (hEndpoint k).2.2.1 (s.2-1)).mono (fun y hy => hIn y hy))
        ((contDiffOn_timeSlice (hEndpoint k).2.1 s.1).mono (fun y hy => hIn y hy))
        (hD k) he he (fun j hj => hMPrice j hj (s.2-s.1) (mixedDuhamelTimes_abs s hs).1)
        (fun j hj => (h j hj x (hIn x hx) (s.2-1) (mixedDuhamelTimes_abs s hs).2.1).2)
        (fun j hj => (h j hj x (hIn x hx) s.1 (mixedDuhamelTimes_abs s hs).2.2).1)
    have hTimes : ∀ᵐ s ∂mixedDuhamelMeasure, s ∈ mixedDuhamelTimes :=
      ae_restrict_mem measurableSet_mixedDuhamelTimes
    refine (norm_integral_le_of_norm_le_const (μ := mixedDuhamelMeasure) (hTimes.mono hPoint)).trans_eq ?_
    dsimp only [e]
    have hExp : Real.exp (3*x) = Real.exp ((3/2 : ℝ)*x) * Real.exp ((3/2 : ℝ)*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hExp, pow_add (1+|x|) (pE k) (pE k)]
    ring

end QG.Scalar.Scattering
