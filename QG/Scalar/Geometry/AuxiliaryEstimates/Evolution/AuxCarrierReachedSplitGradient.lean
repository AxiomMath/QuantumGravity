import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoefficientGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassGradient

/-! The exact derivative-coefficient term of the signed Duhamel equation. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le carrierRescaledNorm_neg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private split_coefficient_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

/-- Read the actual shifted entrance derivative from its compatible
order-45 rate. The price transfers without a factor of `Q`. -/
theorem modeSourceNorm_entranceGradient_le_of_compatible_rate {m s : ℕ}
    (hms : 2*m ≤ 45) (Q : ℝ) (a : HarmonicLp 1) (i : Axis) (z g : CylinderL2)
    (G : ModeDensity) {B : ℝ≥0∞} (hG : modeSourceNorm 45 1 G ≤ B)
    (hz : ⇑z =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s a p.1 p.2)
    (hg : ⇑g =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2)
    (hComp : ∀ n : ℕ, cylinderCut n g = cylinderCutDerivative Q n i (cylinderCut n z)) :
    modeSourceNorm (2*m) 1 (phaseModeDerivative Q i (sourceDensity s a)) ≤ B := by
  have hExact := phaseModeDerivative_entrance_ae_of_cutoff_compatible s Q a i z g hz hComp
  rw [modeSourceNorm_congr_ae (fun l => (hExact l).symm.trans (cylinder_ae_section hg l))]
  exact (modeSourceNorm_order_mono hms 1 G).trans hG

/-- The developed spatial gradient is the difference of the attained rate
and the projected entrance gradient. The discarded entrance tail cancels
in this difference. -/
theorem carrierRescaledNorm_reached_gradient_sub_entrance_le
    (ε : ℝ) (m s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (i : Axis) (j : ReducedComponent) (g : CylinderL2)
    (hg : ∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hCompat : u (.inr (i.succ,j)) = cylinderCut n g + cylinderCutDerivative Q n i (u (.inl j))) :
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
    carrierRescaledNorm ε m (phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j)) -
      phaseModeDerivative Q i (sourceDensity s (a j))) ≤
      N (u (.inr (i.succ,j))) + N (cylinderCut n g) := by
  intro N
  let v := u (.inr (i.succ,j))
  let G := cylinderCut n g
  let d := phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j))
  let d₀ := phaseModeDerivative Q i (sourceDensity s (a j))
  have hd := phaseModeDerivative_reachedConfiguration_ae s n Q a u i j g hg hCompat
  have hg' := cylinder_ae_of_mode
    (fun _ => (Lp.stronglyMeasurable g).measurable.comp (measurable_const.prodMk measurable_id))
    (phaseModeDerivative_measurable Q i (sourceDensity_measurable s (a j))) hg
  have he : (fun p : PhaseFrequency => (d-d₀) p.1 p.2) =ᵐ[phaseFrequencyMeasure] ⇑(v-G) := by
    filter_upwards [hd,hg',Lp.coeFn_add v (g-G),Lp.coeFn_sub g G,Lp.coeFn_sub v G]
      with p hdp hgp ha hs hv
    change d p.1 p.2 = (v + (g-G)) p at hdp
    change g p = d₀ p.1 p.2 at hgp
    change (g-G) p = _ at hs
    rw [Pi.sub_apply, Pi.sub_apply, hdp, ← hgp, ha, hv, Pi.add_apply, hs]
    simp only [Pi.sub_apply]
    abel
  calc
    _ = N (v-G) := eLpNorm_congr_ae (he.mono fun p hp => by
      change _ * (d-d₀) p.1 p.2 = _ * (v-G) (p.1,p.2)
      change (d-d₀) p.1 p.2 = (v-G) (p.1,p.2) at hp
      rw [hp])
    _ ≤ _ := by
      rw [sub_eq_add_neg]
      exact (carrierRescaledNorm_add_le ε m v (-G)).trans_eq
        (congrArg (N v + ·) (carrierRescaledNorm_neg ε m G))

set_option maxHeartbeats 2400000 in
/-- Actual derivative row at every fixed rescaled order. The entrance
prices are Fourier L¹, and the reached gradient increment is paid by
the high attained rate and the high projected entrance rate. -/
theorem exists_reached_derivativeCoefficient_split_row {c : Constants}
    (P : ReducedTaylorData c) (i : Axis) (b : Index) (m : ℕ) (hm : 3 ≤ m) :
    ∃ δ : ℝ≥0∞, ∃ K L : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g : ReducedComponent → CylinderL2) (j : ReducedComponent)
      {B E E₀ F : ℝ} {h : ℝ≥0∞},
    0 ≤ B → 0 ≤ E → 0 ≤ E₀ → 0 ≤ F → h ≤ δ → ENNReal.ofReal F ≤ h →
    let Z := configurationSources s n a u
    let q : ReducedCoefficient := .inl (i,b)
    let dC := normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s Z q)
    let dA := normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s a q)
    let v := u (.inr (b,j))
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
    let H := carrierReachedConfigurationHigh ε m n u
    P.Fits s Z → P.Fits s a →
    (∀ k, ModeConjugateSymmetric (sourceDensity s (Z k))) →
    (∀ k, ModeConjugateSymmetric (sourceDensity s (a k))) →
    (∀ t x, (fun k => (evalMode Q (sourceDensity s (Z k)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) (P.radius q)) →
    (∀ t x, (fun k => (evalMode Q (sourceDensity s (a k)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) (P.radius q)) →
    (∀ k, modeSourceNorm 0 1 (liftedCoefficientInputs s Q i Z k) ≤ h) →
    (∀ k, modeSourceNorm (2*m) 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal F) →
    (∀ k l, (fun ξ => g k (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a k)) l) →
    (∀ k, u (.inr (i.succ,k)) = cylinderCut n (g k) + cylinderCutDerivative Q n i (u (.inl k))) →
    (∀ k, N (u (.inr (i.succ,k))) ≤ ENNReal.ofReal E) →
    (∀ k, N (cylinderCut n (g k)) ≤ ENNReal.ofReal E₀) →
    ModeConjugateSymmetric (carrierCutJetDensity n v) →
    (∀ t x, ‖(evalMode 0 (fun l ξ => (dC-dA) (l,ξ)) t x).re‖ ≤ B) →
    (∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ B) →
    N (cylinderCut n v) ≤ ENNReal.ofReal E →
    N (cylinderConvolution dC (cylinderCut n v)) ≤
      ENNReal.ofReal ((2:ℝ)^m * L * F * E + K * B * (E + L*(H + E + E₀))) := by
  obtain ⟨δ,L,hδ,hL,hGrad⟩ := exists_normalizedCoefficientDerivative_frozen_split P (.inl (i,b)) m
  obtain ⟨K,hK,hConv⟩ := exists_reached_convolution_le_of_split_coefficient m hm
  refine ⟨δ,K,L.toReal,hδ,hK,ENNReal.toReal_nonneg,?_⟩
  intro ε hε hε₁ s hs n Q a u g j B E E₀ F h hB hE hE₀ hF hSmall hFh Z q dC dA v N H
    hZ ha hZr har hZball haball hLow hFixed hg hCompat hRate hRate₀ hvr hds hv hVE
  have hNonneg : 0 ≤ H := norm_nonneg _
  have hD (k : Bool × ReducedComponent) :
      carrierRescaledNorm ε m (liftedCoefficientInputs s Q i Z k -
        liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (H + E + E₀) := by
    rcases k with ⟨k,j⟩
    cases k
    · exact (carrierRescaledNorm_reached_source_sub_entrance ε m s n a u j).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · refine (carrierRescaledNorm_reached_gradient_sub_entrance_le ε m s n Q a u i j (g j)
        (hg j) (hCompat j)).trans ((add_le_add (hRate j) (hRate₀ j)).trans ?_)
      rw [← ENNReal.ofReal_add hE hE₀]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hCr,hAr,hA,hDiff⟩ := hGrad (by rwa [abs_of_pos hε]) hs Q i Z a hSmall hFh
    ENNReal.ofReal_lt_top hZ ha hZr har hZball haball hLow hFixed hD
  rw [← ENNReal.ofReal_toReal hL.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hA hDiff
  refine (hConv hε hε₁ n dC dA v (mul_nonneg ENNReal.toReal_nonneg hF) hB hE
    (by positivity) hA (split_coefficient_reality hCr hAr) hvr hds hv hDiff hVE).trans_eq ?_
  congr 1
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
