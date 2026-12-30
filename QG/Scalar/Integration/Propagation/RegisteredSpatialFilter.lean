import QG.Scalar.Integration.Propagation.RegisteredSpatialGraph
import QG.Scalar.Integration.Propagation.RegisteredSpatialImage
import QG.Spectral.Core

/-! The exact spatial distance graph after a bounded outside-energy filter. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral

open private distanceCutObservable distanceCut distanceCut_product distanceCut_strong
  from QG.Scalar.Fields.Occupation.DistanceAssembly

set_option autoImplicit false

variable {H : Hilbert}

private theorem outsideContribution_measurable (j : ℕ) :
    Measurable (fun t : ℝ => if t ∈ Guard.spatialBand j then 0 else t / r j) :=
  measurable_const.ite measurableSet_Icc (measurable_id.div_const _)

/-- The total rounded energy outside the spatial band, divided by the dyadic radius. -/
def outsideStatistic (c : Constants) (j : ℕ) : ShellObservable ℝ :=
  spatialStatisticObservable c (fun t => if t ∈ Guard.spatialBand j then 0 else t / r j)
    (outsideContribution_measurable j)

theorem outsideStatistic_value (c : Constants) (j : ℕ) {n : ℕ} (k : Shell n) :
    (outsideStatistic c j).value n k = Guard.outside c j k := by
  change (∑ i, if Guard.leg c (k i) ∈ Guard.spatialBand j then 0 else Guard.leg c (k i) / r j) = _
  rw [Guard.outside, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [*]

private theorem outside_mul_bb {a : ℝ} (ha : 0 < a) {h : ℝ → ℂ}
    (hh : IsBoundedBorel h) (hs : ∀ t ∉ Set.Icc 0 a, h t = 0) :
    IsBoundedBorel (fun t : ℝ => (t : ℂ) * h t) := by
  obtain ⟨C, hC, hBound⟩ := bbBound hh
  refine ⟨freqMeas.mul hh.1, a * C, fun t => ?_⟩
  change ‖(t : ℂ) * h t‖ ≤ a * C
  by_cases ht : t ∈ Set.Icc 0 a
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_mul ht.2 (hBound t) (norm_nonneg _) ha.le
  · rw [hs t ht, mul_zero, norm_zero]
    exact mul_nonneg ha.le hC

private theorem outsideDistance_filter (S : Sectors H) (c : Constants) (j N : ℕ) (u : H.E)
    (hu : roundedCut S c N u = u) {h : ℝ → ℂ}
    (hh : IsBoundedBorel h) (hf : IsBoundedBorel (fun t : ℝ => (t : ℂ) * h t)) :
    let A := (outsideStatistic c j).spectral S
    outsideDistance S c j N (A.bounded h u) = A.bounded (fun t : ℝ => (t : ℂ) * h t) u := by
  let A := (outsideStatistic c j).spectral S
  change outsideDistance S c j N (A.bounded h u) = _
  apply S.ext
  intro n
  have hCut := roundedCut_wave S c N n u
  rw [hu] at hCut
  filter_upwards [hCut, outsideDistance_wave S c j N n (A.bounded h u),
    (outsideStatistic c j).spectral_bounded S hh n u,
    (outsideStatistic c j).spectral_bounded S hf n u] with k hk hOut hH hF
  by_cases hR : Guard.A c k ≤ (N : ℝ)
  · rw [hOut, ite_eq_left hR, show S.wave n (A.bounded h u) k = _ from hH,
      hF, outsideStatistic_value, smul_smul]
  · have hz : S.wave n u k = 0 := by simpa only [ite_eq_right hR] using hk
    simp only [hOut, ite_eq_right hR, hF, hz, smul_zero]

private theorem distanceCut_fixed (S : Sectors H) (c : Constants) (N : ℕ) (v : H.E) :
    particleCut S N (distanceCut S c N v) = distanceCut S c N v ∧
      roundedCut S c N (distanceCut S c N v) = distanceCut S c N v := by
  let C := particleCut S N
  let R := roundedCut S c N
  let A := (roundedObservable c).spectral S
  have hRR : R * R = R := by
    change A.P (Set.Iic (N : ℝ)) * A.P (Set.Iic (N : ℝ)) = A.P (Set.Iic (N : ℝ))
    rw [← A.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
  have hCR : Commute C R :=
    shell_commute S ShellObservable.number (roundedObservable c) measurableSet_Iic measurableSet_Iic
  have hC : C * (C * R) = C * R := by
    rw [← mul_assoc, particleCut_mono S N N le_rfl]
  have hR : R * (C * R) = C * R := by
    rw [← mul_assoc, hCR.symm.eq, mul_assoc, hRR]
  rw [distanceCut_product]
  exact ⟨DFunLike.congr_fun hC v, DFunLike.congr_fun hR v⟩

/-- A bounded multiplier supported on a compact outside-energy interval
puts the spatial image in the exact distance graph. -/
theorem spatial_filter_graph
    {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : g.a = (roundedObservable c).spectral S)
    (j : ℕ) (L : Spectrum x.H) (hL : Guard.distance g j L)
    {v w : x.H.E} (hw : SpatialImage S c j v w)
    {a : ℝ} (ha' : 0 < a) {h : ℝ → ℂ} (hh : IsBoundedBorel h)
    (hs : ∀ t ∉ Set.Icc 0 a, h t = 0) :
    let A := (outsideStatistic c j).spectral S
    Graph L.operator (A.bounded h v) (A.bounded (fun t : ℝ => (t : ℂ) * h t) v + A.bounded h w) := by
  let A := (outsideStatistic c j).spectral S
  let f := fun t : ℝ => (t : ℂ) * h t
  let Q := distanceCut S c
  let u := A.bounded h v
  let z := A.bounded f v + A.bounded h w
  have hf : IsBoundedBorel f := outside_mul_bb ha' hh hs
  have hOut : Tendsto (fun N => A.bounded f (Q N v)) atTop (𝓝 (A.bounded f v)) :=
    ((A.bounded f).continuous.tendsto v).comp (distanceCut_strong S c v)
  have hPair : Tendsto (fun N => A.bounded h (Q N w)) atTop (𝓝 (A.bounded h w)) :=
    ((A.bounded h).continuous.tendsto w).comp (distanceCut_strong S c w)
  change Graph L.operator u z
  refine graphLimit (multClosed L freqMeas) (distanceCut_strong S c u) (hOut.add hPair)
    (Eventually.of_forall fun N => ?_)
  let B := spatialPairBlock S c j N
  have hQ : Commute (Q N) (A.bounded h) := bounded_commutes_of_events A (Q N)
    (fun _ hE => shell_commute S (distanceCutObservable c) (outsideStatistic c j) measurableSet_Iic hE) hh
  have hU : Q N u = A.bounded h (Q N v) := DFunLike.congr_fun hQ.eq v
  have hB : Commute B (A.bounded h) := bounded_commutes_of_events A B
    (fun _ hE => spatialPairBlock_commute_statistic S c j N (outsideContribution_measurable j) hE) hh
  have hPairCut : B (Q N v) = Q N w := calc
    _ = B (roundedCut S c N v) := by
      change B (distanceCut S c N v) = _
      rw [distanceCut_product, mul_apply_eq_comp]
      exact DFunLike.congr_fun (spatialPairBlock_consistent S c j N N le_rfl) _
    _ = roundedCut S c N (B v) :=
      DFunLike.congr_fun (spatialPairBlock_commute S c j N measurableSet_Iic).eq v
    _ = _ := by
      change roundedCut S c N (spatialPairBlock S c j N v) = _
      rw [← hw N]
      change roundedCut S c N (particleCut S N w) = distanceCut S c N w
      rw [distanceCut_product]
      exact DFunLike.congr_fun
        (shell_commute S ShellObservable.number (roundedObservable c)
          measurableSet_Iic measurableSet_Iic).symm.eq w
  have hPairRead : B (Q N u) = A.bounded h (Q N w) := calc
    _ = B (A.bounded h (Q N v)) := congrArg B hU
    _ = A.bounded h (B (Q N v)) := DFunLike.congr_fun hB.eq (Q N v)
    _ = _ := congrArg (A.bounded h) hPairCut
  have hOutRead : outsideDistance S c j N (Q N u) = A.bounded f (Q N v) := by
    rw [hU]
    exact outsideDistance_filter S c j N (Q N v) (distanceCut_fixed S c N v).2 hh hf
  have hGraph := spatial_graph g S hF ha j L hL N (Q N u)
    (distanceCut_fixed S c N u).1 (distanceCut_fixed S c N u).2
  rwa [hOutRead, show spatialPairBlock S c j N (Q N u) = A.bounded h (Q N w) from hPairRead] at hGraph

end QG.Scalar.Integration.RegisteredQuiet
