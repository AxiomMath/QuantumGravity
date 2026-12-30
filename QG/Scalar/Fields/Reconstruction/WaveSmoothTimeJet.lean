import QG.Scalar.Fields.Reconstruction.WaveSmoothSpatial
import QG.Scalar.Fields.Reconstruction.WaveInitialZero

/-! First strong time derivatives of the entire uncut spatial derivative
family, with their true distributional spatial derivatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology LineDeriv SchwartzMap

namespace QG.Scalar.Fields
open ScalarModel
namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

private def cutWordMap (n : ℕ) : List Axis →
    (ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2)
  | [] => ContinuousLinearMap.id ℂ _
  | j :: w => (cutWordMap n w).comp (waveProjectDerivative n j)

private theorem cutWordMap_eq (n : ℕ) (w : List Axis) (u : ι → WaveFourierL2) :
    cutWordMap n w u = cutDerivativeWord n u w := by
  induction w generalizing u with
  | nil => rfl
  | cons j w ih => exact ih _

private def cutJetProjection (j : Axis) :
    (WaveJetIndex ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (some j,i)

private theorem cutJetProjection_word (n : ℕ) (j : Axis) (w : List Axis)
    (u : ι → WaveFourierL2) :
    cutJetProjection j (cutDerivativeWord n (waveFirstJet n u) w) = cutDerivativeWord n u (j :: w) := by
  have eq (u' : WaveJetIndex ι → WaveFourierL2) :
      cutJetProjection j (cutDerivativeWord n u' w) = cutDerivativeWord n (cutJetProjection j u') w := by
    induction w generalizing u' with
    | nil => rfl
    | cons k w ih => exact ih (waveProjectDerivative n k u')
  rw [eq]
  rfl

private theorem CutEvolution.cutHasDeriv {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U)
    (n : ℕ) (w : List Axis) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun r => cutDerivativeWord n (U n r) w)
      (cutDerivativeWord n (waveProject n (waveCutCore n (s.A [] t) (s.B [] t) (U n t) +
        data.forcing [] t)) w) t := by
  simp_rw [← cutWordMap_eq]
  exact ((cutWordMap n w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h.2 n t ht).2

private theorem continuousOn_spatialRhs (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {K : Set ℝ} (V : List Axis → ℝ → ι → WaveFourierL2)
    (hV : ∀ w, ContinuousOn (V w) K) :
    ContinuousOn (fun t => waveSpatialCore (s.A [] t) (s.B [] t) (V [] t)
      (fun k => V [k] t) + data.forcing [] t) K := by
  apply continuousOn_pi.mpr
  intro i
  unfold waveSpatialCore
  simp only [Pi.add_apply]
  refine ((continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun j _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => ?_)).add ((continuous_apply i).comp_continuousOn
      (data.forcing_continuous []).continuousOn)
  · exact ((waveCoefficientMul.continuous.comp ((s.principal k i j).time [])).continuousOn).clm_apply
      ((continuous_apply j).comp_continuousOn (hV [k]))
  · exact ((waveCoefficientMul.continuous.comp ((s.lower i j).time [])).continuousOn).clm_apply
      ((continuous_apply j).comp_continuousOn (hV []))

private theorem CutEvolution.derivativeLimit {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U)
    (w : List Axis) :
    ∃ R : ℝ → ι → WaveFourierL2, ContinuousOn R (Icc a b) ∧
      TendstoUniformlyOn (fun n => deriv (fun t => cutDerivativeWord n (U n t) w)) R atTop (Icc a b) := by
  induction w generalizing ι with
  | nil =>
    choose V hV hc using h.allDerivativeLimits
    let R (t : ℝ) := waveSpatialCore (s.A [] t) (s.B [] t) (V [] t)
      (fun k => V [k] t) + data.forcing [] t
    have hR : ContinuousOn R (Icc a b) := continuousOn_spatialRhs s data V hc
    obtain ⟨M,hA,hB,_⟩ := s.bounds []
    have hlim := waveCut_rhs_tendstoUniformlyOn (s.A []) (s.B []) U (V [])
      (fun t k => V [k] t) (data.forcing []) M.coe_nonneg M.coe_nonneg (fun t _ => hA t)
      (fun t _ => hB t) (fun n t ht => (h.2 n t ht).1) (hV []) (fun k => hV [k]) hR
    exact ⟨R, hR, hlim.congr (Eventually.of_forall fun n t ht => (h.cutHasDeriv n [] ht).deriv.symm)⟩
  | cons j w ih =>
    obtain ⟨R,hRc,hR⟩ := ih h.firstJet
    let P : (WaveJetIndex ι → WaveFourierL2) →L[ℂ] (ι → WaveFourierL2) := cutJetProjection j
    refine ⟨fun t => P (R t), P.continuous.comp_continuousOn hRc, ?_⟩
    have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
        P (deriv (fun r => cutDerivativeWord n (waveFirstJet n (U n r)) w) t) =
          deriv (fun r => cutDerivativeWord n (U n r) (j :: w)) t := by
      have hd := h.firstJet.cutHasDeriv n w ht
      have hp := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
      have he' : P ∘ (fun r => cutDerivativeWord n (waveFirstJet n (U n r)) w) =
          fun r => cutDerivativeWord n (U n r) (j :: w) :=
        funext fun r => cutJetProjection_word n j w (U n r)
      change HasDerivAt (P ∘ _) (P _) t at hp
      rw [he'] at hp
      rw [hd.deriv, hp.deriv]
    exact (P.uniformContinuous.comp_tendstoUniformlyOn hR).congr (Eventually.of_forall he)

/-- The common uncut spatial jets and their strong time derivatives.
The time derivatives also form the same spatial distributional jet. -/
theorem CutEvolution.timeSpatialJets_withZero {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} (hab : a ≤ b) {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) :
    ∃ V R : List Axis → ℝ → ι → WaveFourierL2,
      V [] a = data.initial [] ∧
      (∀ w, ContinuousOn (V w) (Icc a b)) ∧
      (∀ w, ContinuousOn (R w) (Icc a b)) ∧
      (∀ t ∈ Icc a b, ∀ w k i,
        (V (w ++ [k]) t i : 𝓢'(Space3, ℂ)) = ∂_{axis k} (V w t i : 𝓢'(Space3, ℂ))) ∧
      (∀ t ∈ Icc a b, ∀ w k i,
        (R (w ++ [k]) t i : 𝓢'(Space3, ℂ)) = ∂_{axis k} (R w t i : 𝓢'(Space3, ℂ))) ∧
      (∀ t ∈ Ioo a b, ∀ w, HasDerivAt (V w) (R w t) t) ∧
      (∀ t ∈ Icc a b, R [] t = waveSpatialCore (s.A [] t) (s.B [] t) (V [] t)
        (fun k => V [k] t) + data.forcing [] t) ∧
      (∀ d ≤ b, data.initial [] = 0 → (∀ t ∈ Icc a d, data.forcing [] t = 0) →
        ∀ w t, t ∈ Icc a d → V w t = 0) := by
  obtain ⟨V,hV,hVc,hVs⟩ := h.spatialDerivativeFamily
  choose R hRc hR using h.derivativeLimit
  refine ⟨V,R,?_,hVc,hRc,hVs,?_,?_,?_,fun d hd => h.spatialFamily_zero_on_initial_strip hV hd⟩
  · apply tendsto_nhds_unique ((hV []).tendsto_at (left_mem_Icc.mpr hab))
    exact (waveProject_tendsto (data.initial [])).congr fun n => (h.1 n).symm
  · intro t ht w k i
    let u (n : ℕ) := waveProject n (waveCutCore n (s.A [] t) (s.B [] t) (U n t) +
      data.forcing [] t)
    have hu (n : ℕ) : waveProject n (u n) = u n := by
      funext l
      exact spatialWaveCutoff_idem _ _
    have hl (m : List Axis) :
        Tendsto (fun n => cutDerivativeWord n (u n) m i) atTop (𝓝 (R m t i)) := by
      have he : Tendsto (fun n => deriv (fun r => cutDerivativeWord n (U n r) m) t i)
          atTop (𝓝 (R m t i)) := ((continuous_apply i).tendsto _).comp ((hR m).tendsto_at ht)
      exact he.congr fun n => congrFun ((h.cutHasDeriv n m ht).deriv) i
    apply waveCut_distribution_limit k (fun n => cutDerivativeWord n (u n) w i)
      (fun n => congrFun (cutDerivativeWord_inRange n (u n) (hu n) w) i) (hl w)
    apply (hl (w ++ [k])).congr
    intro n
    rw [cutDerivativeWord_append]
    rfl
  · intro t ht w
    apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((hR w).mono Ioo_subset_Icc_self) ?_
      (fun r hr => (hV w).tendsto_at (Ioo_subset_Icc_self hr)) ht
    refine Eventually.of_forall fun n r hr => ?_
    have hd := h.cutHasDeriv n w (Ioo_subset_Icc_self hr)
    rwa [hd.deriv]

  · intro t ht
    obtain ⟨M,hA,hB,_⟩ := s.bounds []
    have hr := waveCut_rhs_tendstoUniformlyOn (s.A []) (s.B []) U (V [])
      (fun t k => V [k] t) (data.forcing []) M.coe_nonneg M.coe_nonneg (fun t _ => hA t)
      (fun t _ => hB t) (fun n t ht => (h.2 n t ht).1) (hV []) (fun k => hV [k])
      (continuousOn_spatialRhs s data V hVc)
    exact tendsto_nhds_unique ((hR []).tendsto_at ht)
      ((hr.tendsto_at ht).congr fun n => ((h.cutHasDeriv n [] ht).deriv).symm)

/-- The common uncut spatial jets and their strong time derivatives.
The time derivatives also form the same spatial distributional jet. -/
theorem CutEvolution.timeSpatialJets {s : WaveSmoothSystem ι} {data : WaveSmoothData ι}
    {a b : ℝ} (hab : a ≤ b) {U : ℕ → ℝ → ι → WaveFourierL2} (h : s.CutEvolution data a b U) :
    ∃ V R : List Axis → ℝ → ι → WaveFourierL2,
      V [] a = data.initial [] ∧
      (∀ w, ContinuousOn (V w) (Icc a b)) ∧
      (∀ w, ContinuousOn (R w) (Icc a b)) ∧
      (∀ t ∈ Icc a b, ∀ w k i,
        (V (w ++ [k]) t i : 𝓢'(Space3, ℂ)) = ∂_{axis k} (V w t i : 𝓢'(Space3, ℂ))) ∧
      (∀ t ∈ Icc a b, ∀ w k i,
        (R (w ++ [k]) t i : 𝓢'(Space3, ℂ)) = ∂_{axis k} (R w t i : 𝓢'(Space3, ℂ))) ∧
      (∀ t ∈ Ioo a b, ∀ w, HasDerivAt (V w) (R w t) t) ∧
      (∀ t ∈ Icc a b, R [] t = waveSpatialCore (s.A [] t) (s.B [] t) (V [] t)
        (fun k => V [k] t) + data.forcing [] t) := by
  obtain ⟨V,R,h₀,hVc,hRc,hVs,hRs,hD,hEq,_⟩ := h.timeSpatialJets_withZero hab
  exact ⟨V,R,h₀,hVc,hRc,hVs,hRs,hD,hEq⟩

end WaveSmoothSystem
end QG.Scalar.Fields
