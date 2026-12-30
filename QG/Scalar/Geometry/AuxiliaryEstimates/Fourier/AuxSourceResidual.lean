import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceAffine
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceCoupled

/-! The polynomial part of the actual auxiliary value and flux loads,
acting on weighted harmonic source spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩

private theorem intersectionDensity_add' {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℕ)
    (f g : SourceIntersection p) (l : ℤ) :
    intersectionDensity s (f + g) l =ᵐ[volume] (intersectionDensity s f + intersectionDensity s g) l :=
  sourceDensity_add s f.val.1 g.val.1 l

private theorem intersectionDensity_smul' {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : ℕ)
    (a : ℂ) (f : SourceIntersection p) (l : ℤ) :
    intersectionDensity s (a • f) l =ᵐ[volume] (a • intersectionDensity s f) l :=
  sourceDensity_smul s a f.val.1 l

private theorem intersectionDensity_finiteSum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    (s : ℕ) (S : Finset ι) (f : ι → SourceIntersection p) (l : ℤ) :
    intersectionDensity s (∑ i ∈ S, f i) l =ᵐ[volume] (∑ i ∈ S, intersectionDensity s (f i)) l := by
  change sourceDensity s (firstSourceCLM p (∑ i ∈ S, f i)) l =ᵐ[volume] _
  rw [map_sum]
  exact sourceDensity_finiteSum s S (fun i => firstSourceCLM p (f i)) l

private theorem intersectionDensity_doubleSum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι σ : Type*}
    [Fintype ι] [Fintype σ] (s : ℕ) (f : ι → σ → SourceIntersection p) (l : ℤ) :
    intersectionDensity s (∑ i, ∑ k, f i k) l =ᵐ[volume]
      (∑ i, ∑ k, intersectionDensity s (f i k)) l := by
  refine (intersectionDensity_finiteSum s Finset.univ _ l).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => intersectionDensity_finiteSum s Finset.univ (f i) l)] with x hx
  simp only [Finset.sum_apply] at hx ⊢
  exact Finset.sum_congr rfl fun i _ => hx i

private def coefficientProductCLM (s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hY : ModeYoungBound s 1 p p) : HarmonicLp 1 →L[ℂ] SourceIntersection p →L[ℂ] SourceIntersection p :=
  (mixedSourceProductCLM s hY).comp diagonalSourceCLM

private theorem coefficientProduct_density (s : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hY : ModeYoungBound s 1 p p) (a : HarmonicLp 1) (u : SourceIntersection p) (l : ℤ) :
    intersectionDensity s (coefficientProductCLM s hY a u) l =ᵐ[volume]
      normalizedModeProduct (sourceDensity s a) (intersectionDensity s u) l :=
  intersectionDensity_mixedSourceProductCLM s hY (diagonalSourceCLM a) u l

def residualValuePart (s : ℕ) (c : Constants) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hY : ModeYoungBound s 1 p p) (a : RateCoefficientIndex → HarmonicLp 1)
    (P : RateIndex → RateIndex → SourceIntersection p) (j : AuxiliarySlot) : SourceIntersection p :=
  ∑ i, ∑ k, ((rateEntryVariation c flatValues j i k : ℂ) • P i k +
    coefficientProductCLM s hY (a (.inr (j,i,k))) (P i k))

theorem residualValuePart_density (s : ℕ) (c : Constants) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hY : ModeYoungBound s 1 p p) (a : RateCoefficientIndex → HarmonicLp 1)
    (P : RateIndex → RateIndex → SourceIntersection p) (j : AuxiliarySlot)
    (A : RateCoefficientIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (hA : ∀ i l, sourceDensity s (a i) l =ᵐ[volume] A i l)
    (hP : ∀ i k l, intersectionDensity s (P i k) l =ᵐ[volume] normalizedModeProduct (W i) (W k) l)
    (l : ℤ) :
    intersectionDensity s (residualValuePart s c hY a P j) l =ᵐ[volume]
      (∑ i, ∑ k,
        let v := normalizedModeProduct (W i) (W k)
        (fun l x => (rateEntryVariation c flatValues j i k : ℂ) * v l x) +
          normalizedModeProduct (A (.inr (j,i,k))) v) l := by
  refine (intersectionDensity_doubleSum s _ l).trans ?_
  have hterm (i k : RateIndex) :
      intersectionDensity s ((rateEntryVariation c flatValues j i k : ℂ) • P i k +
        coefficientProductCLM s hY (a (.inr (j,i,k))) (P i k)) l =ᵐ[volume]
        ((rateEntryVariation c flatValues j i k : ℂ) • normalizedModeProduct (W i) (W k) +
          normalizedModeProduct (A (.inr (j,i,k))) (normalizedModeProduct (W i) (W k))) l := by
    have hCoeff := (coefficientProduct_density s hY (a (.inr (j,i,k))) (P i k) l).trans
      (EventuallyEq.of_eq (congrFun (normalizedModeProduct_congr_ae (hA _) (hP i k)) l))
    filter_upwards [intersectionDensity_add' s ((rateEntryVariation c flatValues j i k : ℂ) • P i k)
        (coefficientProductCLM s hY (a (.inr (j,i,k))) (P i k)) l,
      intersectionDensity_smul' s (rateEntryVariation c flatValues j i k : ℂ) (P i k) l,
      hP i k l, hCoeff] with x hadd hs hp hc
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, hp, hc] using hadd
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hterm i))] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hx i k

def rateProductL2 (s : ℕ) (f g : RateSource) : RateSource :=
  coefficientProductCLM s (normalizedModeYoung_L2 s) (firstSourceCLM 2 f) g

def rateProductLinf (s : ℕ) (f g : RateSource) : BoundedSource :=
  mixedSourceProductCLM s (normalizedModeYoung_Linfty s) f g

theorem rateProductL2_density (s : ℕ) (f g : RateSource) (l : ℤ) :
    intersectionDensity s (rateProductL2 s f g) l =ᵐ[volume]
      normalizedModeProduct (intersectionDensity s f) (intersectionDensity s g) l :=
  coefficientProduct_density s (normalizedModeYoung_L2 s) (firstSourceCLM 2 f) g l

theorem rateProductLinf_density (s : ℕ) (f g : RateSource) (l : ℤ) :
    intersectionDensity s (rateProductLinf s f g) l =ᵐ[volume]
      normalizedModeProduct (intersectionDensity s f) (intersectionDensity s g) l :=
  intersectionDensity_mixedSourceProductCLM s (normalizedModeYoung_Linfty s) f g l

def residualValueLoad (s : ℕ) (c : Constants) (a : RateCoefficientIndex → HarmonicLp 1)
    (w : RateIndex → RateSource) (j : AuxiliarySlot) : ValueLoadSource := by
  let v₂ := residualValuePart s c (normalizedModeYoung_L2 s) a (fun i k => rateProductL2 s (w i) (w k)) j
  let vInf := residualValuePart s c (normalizedModeYoung_L1_Linfty s) a (fun i k => rateProductLinf s (w i) (w k)) j
  refine ⟨(v₂, vInf), valueLoadSource_mem.mpr (source_eq_of_density_ae (s := s) fun l => ?_)⟩
  exact (residualValuePart_density s c (normalizedModeYoung_L2 s) a _
    j (fun i => sourceDensity s (a i)) (fun i => intersectionDensity s (w i)) (fun _ _ => EventuallyEq.rfl)
    (fun i k => rateProductL2_density s (w i) (w k)) l).trans
    (residualValuePart_density s c (normalizedModeYoung_L1_Linfty s) a _
    j (fun i => sourceDensity s (a i)) (fun i => intersectionDensity s (w i)) (fun _ _ => EventuallyEq.rfl)
    (fun i k => rateProductLinf_density s (w i) (w k)) l).symm

theorem residualValueLoad_density (s : ℕ) (c : Constants) (a : RateCoefficientIndex → HarmonicLp 1)
    (w : RateIndex → RateSource) (j : AuxiliarySlot) {A : RateCoefficientIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hA : ∀ i l, sourceDensity s (a i) l =ᵐ[volume] A i l)
    (hW : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume] W i l) (l : ℤ) :
    valueLoadDensity s (residualValueLoad s c a w j) l =ᵐ[volume]
      (∑ i, ∑ k, let v := normalizedModeProduct (W i) (W k)
        (fun l x => (rateEntryVariation c flatValues j i k : ℂ) * v l x) +
          normalizedModeProduct (A (.inr (j,i,k))) v) l :=
  residualValuePart_density s c (normalizedModeYoung_L2 s) a _ j A W hA
    (fun i k l => (rateProductL2_density s (w i) (w k) l).trans
      (EventuallyEq.of_eq (congrFun (normalizedModeProduct_congr_ae (hW i) (hW k)) l))) l

def residualFluxLoad (s : ℕ) (a : RateCoefficientIndex → HarmonicLp 1)
    (w : RateIndex → RateSource) (j : AuxiliarySlot × Axis) : RateSource :=
  ∑ i, ∑ k, coefficientProductCLM s (normalizedModeYoung_L2 s) (a (.inl (i,k)))
    ((rateGradientEntry j i : ℂ) • w k + (rateGradientEntry j k : ℂ) • w i)

theorem residualFluxLoad_density (s : ℕ) (a : RateCoefficientIndex → HarmonicLp 1)
    (w : RateIndex → RateSource) (j : AuxiliarySlot × Axis)
    {A : RateCoefficientIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hA : ∀ i l, sourceDensity s (a i) l =ᵐ[volume] A i l)
    (hW : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume] W i l) (l : ℤ) :
    intersectionDensity s (residualFluxLoad s a w j) l =ᵐ[volume]
      (∑ i, ∑ k, normalizedModeProduct (A (.inl (i,k)))
        (fun l x => (rateGradientEntry j i : ℂ) * W k l x + (rateGradientEntry j k : ℂ) * W i l x)) l := by
  refine (intersectionDensity_doubleSum s _ l).trans ?_
  have hterm (i k : RateIndex) :
      intersectionDensity s (coefficientProductCLM s (normalizedModeYoung_L2 s) (a (.inl (i,k)))
        ((rateGradientEntry j i : ℂ) • w k + (rateGradientEntry j k : ℂ) • w i)) l =ᵐ[volume]
        normalizedModeProduct (A (.inl (i,k)))
          (fun l x => (rateGradientEntry j i : ℂ) * W k l x + (rateGradientEntry j k : ℂ) * W i l x) l := by
    refine (coefficientProduct_density s (normalizedModeYoung_L2 s) _ _ l).trans
      (EventuallyEq.of_eq (congrFun (normalizedModeProduct_congr_ae (hA _) (fun m => ?_)) l))
    filter_upwards [intersectionDensity_add' s ((rateGradientEntry j i : ℂ) • w k)
        ((rateGradientEntry j k : ℂ) • w i) m,
      intersectionDensity_smul' s (rateGradientEntry j i : ℂ) (w k) m,
      intersectionDensity_smul' s (rateGradientEntry j k : ℂ) (w i) m,
      hW i m, hW k m] with x hadd hi hk hwi hwk
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, hk, hwi, hwk] using hadd
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hterm i))] with x hx
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hx i k

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {a : E → RateCoefficientIndex → HarmonicLp 1} {w : E → RateIndex → RateSource}

private theorem contDiffOn_apply_bilinear {F G H : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (B : F →L[ℂ] G →L[ℂ] H) {f : E → F} {g : E → G}
    (hf : ContDiffOn ℝ (∞ : ℕ∞ω) f U) (hg : ContDiffOn ℝ (∞ : ℕ∞ω) g U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => B (f x) (g x)) U :=
  ((B.bilinearRestrictScalars ℝ).contDiff.contDiffOn.comp hf (Set.mapsTo_univ _ _)).clm_apply hg

theorem contDiffOn_residualValueLoad (s : ℕ) (c : Constants) (j : AuxiliarySlot) (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => a x i) U)
    (hw : ∀ i, ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => w x i) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => residualValueLoad s c (a x) (w x) j) U := by
  have hPart {p : ℝ≥0∞} [Fact (1 ≤ p)] (hY : ModeYoungBound s 1 p p)
      {P : E → RateIndex → RateIndex → SourceIntersection p}
      (hP : ∀ i k, ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => P x i k) U) :
      ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => residualValuePart s c hY (a x) (P x) j) U := by
    unfold residualValuePart
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro k _
    exact ((hP i k).const_smul _).add
      (contDiffOn_apply_bilinear (coefficientProductCLM s hY) (ha _) (hP i k))
  apply valueLoad_smooth hU
  · change ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun x => residualValuePart s c (normalizedModeYoung_L2 s) (a x)
        (fun i k => rateProductL2 s (w x i) (w x k)) j) U
    apply hPart
    intro i k
    exact contDiffOn_apply_bilinear (coefficientProductCLM s (normalizedModeYoung_L2 s))
      (((firstSourceCLM 2).restrictScalars ℝ).contDiff.contDiffOn.comp (hw i) (Set.mapsTo_univ _ _)) (hw k)
  · change ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun x => residualValuePart s c (normalizedModeYoung_L1_Linfty s) (a x)
        (fun i k => rateProductLinf s (w x i) (w x k)) j) U
    apply hPart
    intro i k
    exact contDiffOn_apply_bilinear (mixedSourceProductCLM s (normalizedModeYoung_Linfty s)) (hw i) (hw k)

theorem contDiffOn_residualFluxLoad (s : ℕ) (j : AuxiliarySlot × Axis)
    (ha : ∀ i, ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => a x i) U)
    (hw : ∀ i, ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => w x i) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun x => residualFluxLoad s (a x) (w x) j) U := by
  unfold residualFluxLoad
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro k _
  exact contDiffOn_apply_bilinear (coefficientProductCLM s (normalizedModeYoung_L2 s))
    (ha _) (((hw k).const_smul _).add ((hw i).const_smul _))

end Smooth

end QG.Scalar.Geometry.AuxiliaryPrice
