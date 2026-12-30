import QG.Scalar.Geometry.MassVariation.MassRayCoefficientRegularity
import QG.Scalar.Geometry.MassVariation.RateExpansionFirst
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth finite-dimensional extensions of the exact canonical rate
coefficients on every compact determinant interval inside positivity. -/

noncomputable section
open Filter Set Matrix
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private rateEntryVariation_hasDerivAt values_shift_zero from QG.Scalar.Geometry.MassVariation.RateExpansionFirst

private theorem rateEntry_contDiffAt_coords (c : Constants) (i j : RateIndex) {v : ValueCoordinates}
    (hp : 0 < (DensityValues.ofCoords v).metric.det) (n : ℕ) :
    ContDiffAt ℝ n (fun w : ValueCoordinates => rateEntry c (DensityValues.ofCoords w) i j) v := by
  have hc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ValueCoordinates → Axis → E}
      (hf : ContDiff ℝ n f) (i : Axis) : ContDiff ℝ n (fun q => f q i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i) : (Axis → E) →L[ℝ] E).contDiff.comp hf
  have hH : DensityValuesSmoothAt (fun v : ValueCoordinates => DensityValues.ofCoords v) n v := by
    constructor
    · intro i j
      exact (hc (hc contDiff_fst i) j).contDiffAt
    · exact contDiffAt_snd.fst
    · intro i
      exact (hc contDiff_snd.snd i).contDiffAt
  have hD (k : RateIndex) : DensityRatesSmoothAt (fun _ : ValueCoordinates => rateBasis k) n v := by
    constructor <;> intros <;> exact contDiffAt_const
  exact densityRatePair_smooth c hH (hD i) (hD j) hp

private theorem densityValues_shiftBy_contDiff (d : DensityValues) (n : ℕ) :
    ContDiff ℝ n (fun w : ValueCoordinates × ℝ => ((DensityValues.ofCoords w.1).shiftBy d w.2).coords) := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    change ContDiff ℝ n (fun w : ValueCoordinates × ℝ => w.1.1 p q + w.2 * d.metric p q)
    let e : ValueCoordinates × ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj q ∘L ContinuousLinearMap.proj p ∘L
        ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _
    exact e.contDiff.add (contDiff_snd.mul contDiff_const)
  · change ContDiff ℝ n (fun w : ValueCoordinates × ℝ => w.1.2.1 + w.2 * d.lapseCorrection)
    exact contDiff_fst.snd.fst.add (contDiff_snd.mul contDiff_const)
  · apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ n (fun w : ValueCoordinates × ℝ => w.1.2.2 i + w.2 * d.shift i)
    let e : ValueCoordinates × ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
        ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _
    exact e.contDiff.add (contDiff_snd.mul contDiff_const)

private theorem rateEntryVariation_contDiffAt_coords (c : Constants) (l : AuxiliarySlot) (i j : RateIndex)
    {v : ValueCoordinates} (hp : 0 < (DensityValues.ofCoords v).metric.det) (n : ℕ) :
    ContDiffAt ℝ n (fun w : ValueCoordinates => rateEntryVariation c (DensityValues.ofCoords w) l i j) v := by
  let d := valuesOfJet (unitJet (.inl l))
  let g (p : ValueCoordinates × ℝ) := ((DensityValues.ofCoords p.1).shiftBy d p.2).coords
  let G (p : ValueCoordinates × ℝ) := rateEntry c ((DensityValues.ofCoords p.1).shiftBy d p.2) i j
  have he (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hG (w : ValueCoordinates) (hw : 0 < (DensityValues.ofCoords w).metric.det) (m : ℕ) :
      ContDiffAt ℝ m G (w,0) := by
    have hc := rateEntry_contDiffAt_coords c i j (v := g (w,0))
      (by simpa only [g, he, values_shift_zero] using hw) m
    simpa only [Function.comp_def, g, he, G] using hc.comp (w,0) (densityValues_shiftBy_contDiff d m).contDiffAt
  have hF := (hG v hp (n+1)).fderiv_right (m := n) (by norm_cast)
  let Φ (w : ValueCoordinates) := fderiv ℝ G (w,0) (0,1)
  have hΦ : ContDiffAt ℝ n Φ v :=
    (hF.comp v (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  refine hΦ.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const valueCoord_det_continuous).mem_nhds hp] with w hw
  have hd : HasDerivAt (fun t : ℝ => (w,t)) (0,1) 0 :=
    (hasDerivAt_const 0 w).prodMk (hasDerivAt_id' 0)
  exact (rateEntryVariation_hasDerivAt c (DensityValues.ofCoords w) hw l i j).unique
    (((hG w hw 1).differentiableAt_one.hasFDerivAt).comp_hasDerivAt 0 hd)

/-- Extend a finite-dimensional coefficient smoothly without changing it
where the physical determinant lies in the prescribed positive interval. -/
theorem valueCoefficient_smooth_extension {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (f : ValueCoordinates → ℝ)
    (hf : ∀ w, 0 < (DensityValues.ofCoords w).metric.det → ∀ n : ℕ, ContDiffAt ℝ n f w) :
    ∃ F : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
      ∀ w, m ≤ (DensityValues.ofCoords w).metric.det → (DensityValues.ofCoords w).metric.det ≤ M →
        F w = f w := by
  let p := (M+m)/2
  let B : ContDiffBump p := ⟨(M-m)/2+m/4, (M-m)/2+m/2, by linarith, by linarith⟩
  let g (w : ValueCoordinates) := (DensityValues.ofCoords w).metric.det
  let F (w : ValueCoordinates) := B (g w) * f w
  have hg (n : ℕ) : ContDiff ℝ n g := by
    change ContDiff ℝ n (fun w : ValueCoordinates => Matrix.det (Matrix.of w.1))
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    have hentry (i j : Axis) : ContDiff ℝ n (fun w : ValueCoordinates => w.1 i j) := by
      let L : ValueCoordinates →L[ℝ] ℝ :=
        ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ _ _
      exact L.contDiff
    fun_prop
  refine ⟨F, fun n => contDiff_iff_contDiffAt.mpr fun w => ?_, fun w hlo hhi => ?_⟩
  · by_cases h : 0 < g w
    · exact ((B.contDiff (n := n)).contDiffAt.comp w (hg n).contDiffAt).mul (hf w h n)
    · have hnear : ∀ᶠ u in 𝓝 w, g u < m/2 :=
        ((hg 0).continuous.continuousAt).eventually (gt_mem_nhds (by linarith))
      have hz : F =ᶠ[𝓝 w] fun _ => (0 : ℝ) := hnear.mono fun u hu => by
        have hd : B.rOut ≤ dist (g u) p := by
          change (M-m)/2+m/2 ≤ dist (g u) p
          rw [Real.dist_eq, abs_of_nonpos (by dsimp only [p]; linarith)]
          dsimp only [p]
          linarith
        simp only [F, B.zero_of_le_dist hd, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hh : g w ∈ Metric.closedBall p B.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -((M-m)/2+m/4) ≤ g w - (M+m)/2 ∧ g w - (M+m)/2 ≤ (M-m)/2+m/4
      exact ⟨by change m ≤ g w at hlo; linarith, by change g w ≤ M at hhi; linarith⟩
    simp only [F, B.one_of_mem_closedBall hh, one_mul]

theorem rateEntry_smooth_extension (c : Constants) (i j : RateIndex)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ F : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
      ∀ w, m ≤ (DensityValues.ofCoords w).metric.det → (DensityValues.ofCoords w).metric.det ≤ M →
        F w = rateEntry c (DensityValues.ofCoords w) i j :=
  valueCoefficient_smooth_extension hm hM _ fun _ hw n => rateEntry_contDiffAt_coords c i j hw n

theorem rateEntryVariation_smooth_extension (c : Constants) (l : AuxiliarySlot) (i j : RateIndex)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ F : ValueCoordinates → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧
      ∀ w, m ≤ (DensityValues.ofCoords w).metric.det → (DensityValues.ofCoords w).metric.det ≤ M →
        F w = rateEntryVariation c (DensityValues.ofCoords w) l i j :=
  valueCoefficient_smooth_extension hm hM _ fun _ hw n => rateEntryVariation_contDiffAt_coords c l i j hw n

end QG.Scalar.Geometry.Dirichlet
