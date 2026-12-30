import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedSourceReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedCoefficient

/-! The zero-harmonic norm of the integration-by-parts rows. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open private modeNorm_sub_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

private abbrev density (u : CylinderL2) : ModeDensity := fun l k => u (l,k)

private theorem density_measurable (u : CylinderL2) (l : ℤ) : Measurable (density u l) :=
  (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)

private abbrev meanPrice (s : ℕ) (u : CylinderL2) : ℝ≥0∞ :=
  modeSourceNorm s 1 (carrierMeanMode (density u))

private theorem meanPrice_eq_section (s : ℕ) (u : CylinderL2) :
    meanPrice s u = eLpNorm (weightedMode s (density u) 0) 1 volume := by
  unfold meanPrice modeSourceNorm
  rw [tsum_eq_single (0 : ℤ)]
  · rfl
  intro l hl
  have he : weightedMode s (carrierMeanMode (density u)) l = 0 := by
    funext k
    simp [weightedMode,carrierMeanMode,hl]
  rw [he,eLpNorm_zero]

private theorem carrierMeanMode_congr_zero {f g : ModeDensity}
    (h : f 0 =ᵐ[volume] g 0) (l : ℤ) :
    carrierMeanMode f l =ᵐ[volume] carrierMeanMode g l := by
  by_cases hl : l = 0
  · subst l
    simpa only [carrierMeanMode,ite_true] using h
  · simp [carrierMeanMode,hl]

private theorem meanPrice_add_le (s : ℕ) (u v : CylinderL2) :
    meanPrice s (u+v) ≤ meanPrice s u + meanPrice s v := by
  have h : carrierMeanMode (density (u+v)) 0 =ᵐ[volume]
      (carrierMeanMode (density u) + carrierMeanMode (density v)) 0 := by
    filter_upwards [cylinder_ae_section (Lp.coeFn_add u v) 0] with k hk
    simpa only [density,carrierMeanMode,ite_true,Pi.add_apply] using hk
  have he : ∀ l, carrierMeanMode (density (u+v)) l =ᵐ[volume]
      (carrierMeanMode (density u) + carrierMeanMode (density v)) l := by
    intro l
    by_cases hl : l = 0
    · rwa [hl]
    · simp [carrierMeanMode,hl]
  simp only [meanPrice,modeSourceNorm_congr_ae he]
  exact modeSourceNorm_add_le s le_rfl _ _

private theorem meanPrice_sub_le (s : ℕ) (u v : CylinderL2) :
    meanPrice s (u-v) ≤ meanPrice s u + meanPrice s v := by
  have h : carrierMeanMode (density (u-v)) 0 =ᵐ[volume]
      (carrierMeanMode (density u) - carrierMeanMode (density v)) 0 := by
    filter_upwards [cylinder_ae_section (Lp.coeFn_sub u v) 0] with k hk
    simpa only [density,carrierMeanMode,ite_true,Pi.sub_apply] using hk
  have he : ∀ l, carrierMeanMode (density (u-v)) l =ᵐ[volume]
      (carrierMeanMode (density u) - carrierMeanMode (density v)) l := by
    intro l
    by_cases hl : l = 0
    · rwa [hl]
    · simp [carrierMeanMode,hl]
  simp only [meanPrice,modeSourceNorm_congr_ae he]
  exact modeNorm_sub_le s le_rfl _ _

private theorem meanPrice_sum_le {ι : Type*} (s : ℕ) (I : Finset ι) (u : ι → CylinderL2) :
    meanPrice s (∑ i ∈ I, u i) ≤ ∑ i ∈ I, meanPrice s (u i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,meanPrice_eq_section]
    have h : weightedMode s (density (0 : CylinderL2)) 0 =ᵐ[volume] 0 := by
      filter_upwards [cylinder_ae_section (Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure) 0]
        with k hk
      change (↑(auxModeWeight s 0 k) : ℂ) * (0 : CylinderL2) (0,k) = _
      change (0 : CylinderL2) (0,k) = (0 : ℂ) at hk
      rw [hk,mul_zero]
      rfl
    rw [eLpNorm_congr_ae h,eLpNorm_zero]
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (meanPrice_add_le s _ _).trans (add_le_add le_rfl ih)

private theorem meanPrice_cut_le (s n : ℕ) (u : CylinderL2) :
    meanPrice s (cylinderCut n u) ≤ meanPrice s u := by
  rw [meanPrice_eq_section,meanPrice_eq_section]
  refine eLpNorm_mono_ae (weightedMode_measurable (density_measurable (cylinderCut n u) 0).aestronglyMeasurable) ?_
  filter_upwards [cylinder_ae_section (cylinderCut_ae n u) 0] with k hk
  change cylinderCut n u (0,k) = _ at hk
  by_cases h : ((0 : ℤ),k) ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem h] at hk
    simp [density,weightedMode,hk]
  · simp only [Set.indicator_of_notMem h] at hk
    simp [density,weightedMode,hk, mul_nonneg]

private theorem auxModeMultiplier_harmonic_zero (Q : ℝ) (i : Axis) (k : Space3) :
    auxModeMultiplier Q i 0 k = auxModeMultiplier 0 i 0 k := by
  simp [auxModeMultiplier]

/-- A lifted divergence contributes only the ordinary derivative on
the zero harmonic, with a weight cost independent of the carrier. -/
theorem meanPrice_cutDerivative_le (s n : ℕ) (Q : ℝ) (i : Axis) (u : CylinderL2) :
    meanPrice s (cylinderCutDerivative Q n i u) ≤ meanPrice (s+1) u := by
  let f := carrierMeanMode (density (cylinderCut n u))
  have he : ∀ l, carrierMeanMode (density (cylinderCutDerivative Q n i u)) l =ᵐ[volume]
      phaseModeDerivative 0 i f l := by
    intro l
    by_cases hl : l = 0
    · subst l
      filter_upwards [cylinder_ae_section (cylinderCutDerivative_ae Q n i u) 0,
        cylinder_ae_section (cylinderCut_ae n u) 0] with k hD hP
      change cylinderCutDerivative Q n i u (0,k) = _ at hD
      change cylinderCut n u (0,k) = _ at hP
      by_cases hp : ((0 : ℤ),k) ∈ cylinderCutSet n
      · simp only [Set.indicator_of_mem hp] at hD hP
        simp only [carrierMeanMode,ite_true,density,phaseModeDerivative,f,hD,hP,auxModeMultiplier_harmonic_zero]
      · simp only [Set.indicator_of_notMem hp] at hD hP
        simp only [carrierMeanMode,ite_true,density,phaseModeDerivative,f,hD,hP,mul_zero]
    · exact .of_forall fun k => by simp [carrierMeanMode,hl,phaseModeDerivative,f]
  change modeSourceNorm s 1 (carrierMeanMode (density (cylinderCutDerivative Q n i u))) ≤ _
  rw [modeSourceNorm_congr_ae he]
  have hh := modeSourceNorm_phaseModeDerivative_le 0 i s
    (carrierMeanMode_measurable (density_measurable (cylinderCut n u)))
  simp at hh
  exact hh.trans (meanPrice_cut_le (s+1) n u)

private theorem meanPrice_cut_entry_divergence_le (s m n : ℕ) (Q : ℝ) (i : Axis)
    (u : CylinderL2) (a : HarmonicLp 1)
    (h : ∀ l, density u l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s a) l) :
    meanPrice m (cylinderCutDerivative Q n i u) ≤
      modeSourceNorm (m+2) 1 (carrierMeanMode (sourceDensity s a)) := by
  have hEq : ∀ l, carrierMeanMode (density u) l =ᵐ[volume]
      phaseModeDerivative 0 i (carrierMeanMode (sourceDensity s a)) l := by
    intro l
    by_cases hl : l = 0
    · subst l
      filter_upwards [h 0] with k hk
      simpa only [phaseModeDerivative,carrierMeanMode,ite_true,auxModeMultiplier_harmonic_zero] using hk
    · exact .of_forall fun k => by simp [carrierMeanMode,hl,phaseModeDerivative]
  refine (meanPrice_cutDerivative_le m n Q i u).trans ?_
  change modeSourceNorm (m+1) 1 (carrierMeanMode (density u)) ≤ _
  rw [modeSourceNorm_congr_ae hEq]
  simpa [show m+1+1 = m+2 by omega] using
    modeSourceNorm_phaseModeDerivative_le 0 i (m+1)
      (carrierMeanMode_measurable (sourceDensity_measurable s a))

private theorem sub_flat_add_entry {E : Type*} [AddCommGroup E] (flat p q t : E) :
    flat + p + q - (flat - t) = (p+q)+t := by abel

/-- The projected part of the actual unprojected flat source, including the
fixed entrance divergence, is priced by its exact integration-by-parts
rows and the original configuration's zero harmonic. -/
theorem meanPrice_projected_actual_flatSource_le_of_rows
    {c : Constants} (P : ReducedTaylorData c) (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (v₀ : ReducedRate → CylinderL2) (j : ReducedComponent)
    (hGrad : ∀ i l, density (v₀ (i.succ,j)) l =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l)
    {A C D E : ℝ≥0∞}
    (hA : modeSourceNorm 14 1 (carrierMeanMode (sourceDensity s (a j))) ≤ A)
    (hRows :
      let Z := configurationSources s n a u
      let V b := cylinderCut n (u (.inr (b,j)))
      let F (i : Axis) b := coefficientTail P s Z (.inl (i,b))
      (∀ i b, meanPrice 13 (cylinderConvolution
        (normalizedCylinderCoefficient s (F i b)) (V b)) ≤ C) ∧
      (∀ i b, meanPrice 12 (cylinderConvolution
        (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (V b)) ≤ D) ∧
      (∀ k l, meanPrice 12 (accelerationToCylinder s
        (applyCoefficient P s Z (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤ E)) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let T := ∑ i : Axis, cylinderCutDerivative Q n i (v₀ (i.succ,j))
    let g := (∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))) - T
    meanPrice 12 (cylinderCut n (f-g)) ≤
      (∑ _i : Axis, ∑ _b : Index, (C+D)) + (∑ _ : ReducedRate, ∑ _ : ReducedRate, E) + ∑ _ : Axis, A := by
  intro f T g
  let Z := configurationSources s n a u
  let V (b : Index) := cylinderCut n (u (.inr (b,j)))
  let F (i : Axis) (b : Index) := coefficientTail P s Z (.inl (i,b))
  let G (i : Axis) (b : Index) := cylinderCutDerivative Q n i (cylinderConvolution
    (normalizedCylinderCoefficient s (F i b)) (V b)) -
    cylinderCut n (cylinderConvolution (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (V b))
  let W (k l : ReducedRate) := accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l))
    (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
  let B := ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
  let L (k l : ReducedRate) := applyCoefficient P s Z (.inr (j,k,l))
    (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
  let Q₁ := cylinderCut n (∑ k, ∑ l, W k l)
  have hMap : accelerationToCylinder s (∑ k, ∑ l, L k l) = ∑ k, ∑ l, W k l :=
    (map_sum (accelerationToCylinder s) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_sum (accelerationToCylinder s) _ _)
  have hEq : cylinderCut n (f-g) = ((∑ i, ∑ b, G i b) + Q₁) + T := by
    have hD := cylinderCut_reducedAcceleration_eq_divergence P s n hs Q a u j
    change cylinderCut n f = B + (∑ i, ∑ b, G i b) +
      cylinderCut n (accelerationToCylinder s (∑ k, ∑ l, L k l)) at hD
    rw [hMap] at hD
    change cylinderCut n f = B + (∑ i, ∑ b, G i b) + Q₁ at hD
    have hB : cylinderCut n B = B := by simp only [B,map_sum,cylinderCut_cutDerivative]
    have hT : cylinderCut n T = T := by simp only [T,map_sum,cylinderCut_cutDerivative]
    change cylinderCut n (f-(B-T)) = _
    rw [map_sub,map_sub,hB,hT,hD]
    exact sub_flat_add_entry _ _ _ _
  rw [hEq]
  refine (meanPrice_add_le 12 _ _).trans (add_le_add ?_ ?_)
  · refine (meanPrice_add_le 12 _ _).trans (add_le_add ?_ ?_)
    · refine (meanPrice_sum_le 12 (Finset.univ : Finset Axis) _).trans ?_
      refine Finset.sum_le_sum (f := fun i : Axis => meanPrice 12 (∑ b, G i b))
        (g := fun _ : Axis => ∑ _b : Index, (C+D)) fun i _ => ?_
      refine (meanPrice_sum_le 12 (Finset.univ : Finset Index) _).trans ?_
      refine Finset.sum_le_sum (f := fun b : Index => meanPrice 12 (G i b))
        (g := fun _ : Index => C+D) fun b _ => ?_
      refine (meanPrice_sub_le 12 _ _).trans (add_le_add ?_ ?_)
      · exact (meanPrice_cutDerivative_le 12 n Q i _).trans (hRows.1 i b)
      · exact (meanPrice_cut_le 12 n _).trans (hRows.2.1 i b)
    · change meanPrice 12 (cylinderCut n (∑ k, ∑ l, W k l)) ≤ _
      refine (meanPrice_cut_le 12 n _).trans ((meanPrice_sum_le 12 _ _).trans ?_)
      exact Finset.sum_le_sum fun k _ =>
        (meanPrice_sum_le 12 _ _).trans (Finset.sum_le_sum fun l _ => hRows.2.2 k l)
  · refine (meanPrice_sum_le 12 (Finset.univ : Finset Axis) _).trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => ?_)
    exact (meanPrice_cut_entry_divergence_le s 12 n Q i _ _ (hGrad i)).trans hA

end QG.Scalar.Geometry.AuxiliaryPrice
