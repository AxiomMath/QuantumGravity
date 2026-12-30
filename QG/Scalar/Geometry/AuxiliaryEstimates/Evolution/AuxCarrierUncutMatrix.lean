import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderUncutSources
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The full undivided matrix equation on the actual uncut carrier. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private matrixTime_apply_of_fixed from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
open private cylinderStateCut_apply cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private coefficientProductCLM from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceResidual

private theorem tendsto_cylinderCut_apply {f : ℕ → CylinderL2} {w : CylinderL2}
    (hf : Tendsto f atTop (𝓝 w)) : Tendsto (fun n => cylinderCut n (f n)) atTop (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hf _ hε₂,
    Metric.tendsto_nhds.mp (tendsto_cylinderCut w) _ hε₂] with n hn hCut
  have hnorm : dist (cylinderCut n (f n)) (cylinderCut n w) ≤ dist (f n) w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((cylinderCut n).le_opNorm _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg (f n-w)))
  exact (dist_triangle _ (cylinderCut n w) _).trans_lt (by linarith)

private theorem tendsto_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
    (bilinear : E →L[ℂ] F →L[ℂ] G) {a : ℕ → E} {b : ℕ → F} {A : E} {B : F}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => bilinear (a n) (b n)) atTop (𝓝 (bilinear A B)) :=
  (bilinear.continuous₂.tendsto (A,B)).comp (ha.prodMk_nhds hb)

set_option maxHeartbeats 3000000 in
private theorem tendsto_cylinderConvolution {a : ℕ → CylinderL1} {b : ℕ → CylinderL2}
    {A : CylinderL1} {B : CylinderL2} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => cylinderConvolution (a n) (b n)) atTop (𝓝 (cylinderConvolution A B)) :=
  tendsto_bilinear cylinderConvolution ha hb

/-- Passage through the exact Galerkin projection and matrix time block.
Every undivided coefficient is taken in cylindrical L¹, and every
state, derivative and forcing entry is taken in cylindrical L². -/
theorem cylinderMatrixEquation_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Axis → ι → ι → ℝ)
    (A : ℕ → Axis → ι → ι → CylinderL1) (B : ℕ → ι → ι → CylinderL1)
    (d : ℕ → Axis → ι → CylinderL2) (v f : ℕ → ι → CylinderL2)
    (Alim : Axis → ι → ι → CylinderL1) (Blim : ι → ι → CylinderL1)
    (dlim : Axis → ι → CylinderL2) (vlim flim : ι → CylinderL2)
    (hA : ∀ i b k, Tendsto (fun n => A n i b k) atTop (𝓝 (Alim i b k)))
    (hB : ∀ b k, Tendsto (fun n => B n b k) atTop (𝓝 (Blim b k)))
    (hd : ∀ i b, Tendsto (fun n => d n i b) atTop (𝓝 (dlim i b)))
    (hv : ∀ b, Tendsto (fun n => v n b) atTop (𝓝 (vlim b)))
    (hf : ∀ b, Tendsto (fun n => f n b) atTop (𝓝 (flim b)))
    (hCut : ∀ᶠ n in atTop, ∀ b, cylinderCut n (v n b) = v n b)
    (hFlow : ∀ᶠ n in atTop, ∀ b,
      (∑ k, cylinderMatrixTimeBlock n (B n) b k (v n k)) =
        cylinderCut n (cylinderMatrixRow K (A n) (d n) b + f n b)) :
    ∀ b, vlim b + cylinderMatrixTimeVariable Blim vlim b = cylinderMatrixRow K Alim dlim b + flim b := by
  intro b
  have hTime : Tendsto (fun n => cylinderMatrixTimeVariable (B n) (v n) b) atTop
      (𝓝 (cylinderMatrixTimeVariable Blim vlim b)) := by
    unfold cylinderMatrixTimeVariable
    exact tendsto_finsetSum _ fun k _ => tendsto_cylinderConvolution (hB b k) (hv k)
  have hRow : Tendsto (fun n => cylinderMatrixRow K (A n) (d n) b) atTop
      (𝓝 (cylinderMatrixRow K Alim dlim b)) := by
    unfold cylinderMatrixRow
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      ((hd i k).const_smul (K i b k : ℂ)).add (tendsto_cylinderConvolution (hA i b k) (hd i k))
  have hL := (hv b).add (tendsto_cylinderCut_apply hTime)
  have hR := tendsto_cylinderCut_apply (hRow.add (hf b))
  have he : (fun n => v n b + cylinderCut n (cylinderMatrixTimeVariable (B n) (v n) b))
      =ᶠ[atTop] (fun n => cylinderCut n (cylinderMatrixRow K (A n) (d n) b + f n b)) := by
    filter_upwards [hCut,hFlow] with n hCut hFlow
    exact (matrixTime_apply_of_fixed n (B n) (v n) hCut b).symm.trans (hFlow b)
  exact tendsto_nhds_unique hL (hR.congr' he.symm)

/-- The original forcing with its original harmonic rate arguments.
This formula applies to both cutoff and uncut rates. -/
def cylinderCarrierForcingOfRates {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) (Z : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (r : ReducedRate → RateSource) : CylinderReducedState
  | .inl j => u (.inr (0,j))
  | .inr (b,j) => if b = 0 then
      ∑ k : ReducedRate, ∑ l : ReducedRate,
        let d := accelerationToCylinder s (rateProductL2 s (r k) (r l))
        (reducedQuadratic c 0 j k l : ℂ) • d + cylinderConvolution
          (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) d
    else 0

theorem cylinderCarrierForcingOfRates_eq_cutoff {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) :
    cylinderCarrierForcingOfRates P M s (configurationSources s n a u) u (sourceRate s n u) =
      cylinderCarrierFullForcing P M s n a u := by
  funext b
  rcases b with j | ⟨b,j⟩ <;> rfl

private theorem tendsto_carrierRateBlock {F : Type*} [TopologicalSpace F] [Zero F]
    {A : ℕ → Index → Index → F} {B : Index → Index → F}
    (h : ∀ j k, Tendsto (fun n => A n j k) atTop (𝓝 (B j k))) (b k : ReducedState) :
    Tendsto (fun n => carrierRateBlock (A n) b k) atTop (𝓝 (carrierRateBlock B b k)) := by
  rcases b with j | ⟨b,j⟩ <;> rcases k with l | ⟨k,l⟩
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · by_cases he : l = j
    · simpa only [carrierRateBlock, ite_eq_left he] using h b k
    · simp only [carrierRateBlock, ite_eq_right he]
      exact tendsto_const_nhds

private theorem tendsto_carrierTimeTail {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) {Z : ℕ → ReducedComponent → HarmonicLp 1}
    {W : ReducedComponent → HarmonicLp 1} (hZ : Tendsto Z atTop (𝓝 W))
    (hP : P.Fits s W) (hM : M.Fits s W) (b k : Index) :
    Tendsto (fun n => cylinderUndividedTimeTail P M s (Z n) b k) atTop
      (𝓝 (cylinderUndividedTimeTail P M s W b k)) := by
  have h i := (contDiffAt_cylinderUndividedCoefficient P M s W hP hM i).continuousAt.tendsto.comp hZ
  induction b using Fin.cases <;> induction k using Fin.cases
  · exact h none
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h (some (.inl (_, _)))

private theorem tendsto_carrierSpaceTail {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) {Z : ℕ → ReducedComponent → HarmonicLp 1}
    {W : ReducedComponent → HarmonicLp 1} (hZ : Tendsto Z atTop (𝓝 W))
    (hP : P.Fits s W) (hM : M.Fits s W) (i : Axis) (b k : Index) :
    Tendsto (fun n => cylinderUndividedSpaceTail P M s (Z n) i b k) atTop
      (𝓝 (cylinderUndividedSpaceTail P M s W i b k)) := by
  have h q := (contDiffAt_cylinderUndividedCoefficient P M s W hP hM q).continuousAt.tendsto.comp hZ
  induction b using Fin.cases with
  | zero => exact h (some (.inl (i,k)))
  | succ j =>
    induction k using Fin.cases
    · exact h (some (.inl (i,j.succ)))
    · exact tendsto_const_nhds

set_option maxHeartbeats 3000000 in
private theorem tendsto_rateProductL2 {f g : ℕ → RateSource} {F G : RateSource}
    (s : ℕ) (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => rateProductL2 s (f n) (g n)) atTop (𝓝 (rateProductL2 s F G)) := by
  have hFirst : Tendsto (fun n => firstSourceCLM 2 (f n)) atTop
      (𝓝 (firstSourceCLM 2 F)) := ((firstSourceCLM 2).continuous.tendsto F).comp hf
  exact tendsto_bilinear (coefficientProductCLM s (normalizedModeYoung_L2 s)) hFirst hg

set_option maxHeartbeats 3000000 in
private theorem tendsto_carrierForcingOfRates {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    {Z : ℕ → ReducedComponent → HarmonicLp 1} {W : ReducedComponent → HarmonicLp 1}
    {u : ℕ → CylinderReducedState} {U : CylinderReducedState}
    {r : ℕ → ReducedRate → RateSource} {R : ReducedRate → RateSource}
    (hZ : Tendsto Z atTop (𝓝 W)) (hP : P.Fits s W) (hM : M.Fits s W)
    (hu : ∀ b, Tendsto (fun n => u n b) atTop (𝓝 (U b)))
    (hr : ∀ k, Tendsto (fun n => r n k) atTop (𝓝 (R k))) (b : ReducedState) :
    Tendsto (fun n => cylinderCarrierForcingOfRates P M s (Z n) (u n) (r n) b) atTop
      (𝓝 (cylinderCarrierForcingOfRates P M s W U R b)) := by
  rcases b with j | ⟨b,j⟩
  · exact hu (.inr (0,j))
  · by_cases hb : b = 0
    · simp only [cylinderCarrierForcingOfRates, ite_eq_left hb]
      apply tendsto_finsetSum
      intro k _
      apply tendsto_finsetSum
      intro l _
      have hD := (accelerationToCylinder s).continuous.continuousAt.tendsto.comp
        (tendsto_rateProductL2 s (hr k) (hr l))
      have hC := (contDiffAt_cylinderUndividedCoefficient P M s W hP hM
        (some (.inr (j,k,l)))).continuousAt.tendsto.comp hZ
      exact (hD.const_smul (reducedQuadratic c 0 j k l : ℂ)).add (tendsto_cylinderConvolution hC hD)
    · simp only [cylinderCarrierForcingOfRates, ite_eq_right hb]
      exact tendsto_const_nhds

set_option maxHeartbeats 6000000 in
/-- At every date of `T`, the actual strong limits satisfy the full
uncut undivided matrix equation. The closed source bound stays in both
strict Taylor charts. The three uncut source lists are identified on
the same original counting-times-Lebesgue Fourier cylinder. -/
theorem exists_carrierUncutMatrix_of_uniform {c : Constants} {T : Set ℝ}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1)
    {u v : ℕ → ℝ → CylinderReducedState} {U V : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u U atTop T) (hv : TendstoUniformlyOn v V atTop T)
    {H : ℝ≥0∞} (hH : H < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b,
      eLpNorm (cylinderWeightedMode (s+3) (fun l k => u n t b (l,k))) 2 phaseFrequencyMeasure ≤ H)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b, cylinderCut n (u n t b) = u n t b)
    {δ : ℝ} (hChart : ∀ Z : ReducedComponent → HarmonicLp 1, ‖Z‖ ≤ δ → P.Fits s Z ∧ M.Fits s Z)
    (hSize : ∀ᶠ n in atTop, ∀ t ∈ T, ‖configurationSources s n a (u n t)‖ ≤ δ)
    (hFlow : ∀ᶠ n in atTop, ∀ t ∈ T,
      let Z := configurationSources s n a (u n t)
      ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
      (∀ b k, cylinderUndividedTimeTail P M s Z b k = cylinderUndividedTimeTail P M s Z k b) ∧
      v n t = cylinderCompressedField P M s n Q a (u n t)) :
    ∃ (g : ℝ → ReducedComponent → HarmonicLp 1) (r : ℝ → ReducedRate → RateSource)
      (d : ℝ → Axis → ReducedState → CylinderL2), ∀ t ∈ T,
      (∀ j l, sourceDensity s (g t j) l =ᵐ[volume] fun k => U t (.inl j) (l,k)) ∧
      (∀ j l, intersectionDensity s (r t j) l =ᵐ[volume] fun k => U t (.inr j) (l,k)) ∧
      (∀ i b, ⇑(d t i b) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (⇑(U t b))) ∧
      let Z : ReducedComponent → HarmonicLp 1 := fun j => a j + g t j
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
      (∀ b k, B b k = B k b) ∧
      (∀ b, V t b + cylinderMatrixTimeVariable B (V t) b =
        cylinderMatrixRow K A (d t) b + cylinderCarrierForcingOfRates P M s Z (U t) (r t) b) := by
  classical
  obtain ⟨g,r,hg,hr,hgLim,hrLim⟩ := exists_cylinderConfigurationAndRateSources_of_uniform hu s hH hHigh hCut
  have hD (i : Axis) (b : ReducedState) := exists_cylinderUncutDerivative_of_uniform Q i
    (tendstoUniformlyOn_cylinderState_apply hu b) (s+2) (by omega) hH
    (hHigh.mono fun _ hn t ht => by simpa only [show 1+(s+2) = s+3 by omega] using hn t ht b)
    (hCut.mono fun _ hn t ht => hn t ht b)
  choose d hd hdLim using hD
  refine ⟨g,r,fun t i b => d i b t,?_⟩
  intro t ht
  refine ⟨hg t ht,hr t ht,fun i b => hd i b t ht,?_⟩
  intro Z K A B
  let Zₙ (n : ℕ) := configurationSources s n a (u n t)
  have hZ : Tendsto Zₙ atTop (𝓝 Z) := tendsto_pi_nhds.mpr (fun j =>
    tendsto_const_nhds.add ((hgLim j).tendsto_at ht))
  have hZSize : ‖Z‖ ≤ δ := le_of_tendsto hZ.norm (hSize.mono fun _ hn => hn t ht)
  obtain ⟨hP,hM⟩ := hChart Z hZSize
  have hMassLim := (contDiffAt_cylinderUndividedCoefficient P M s Z hP hM none).continuousAt.tendsto.comp hZ
  have hMass : ‖cylinderMassSource M s Z‖ ≤ 1/2 :=
    le_of_tendsto hMassLim.norm (hFlow.mono fun _ hn => (hn t ht).1)
  have hA (i : Axis) := tendsto_carrierRateBlock (tendsto_carrierSpaceTail P M s hZ hP hM i)
  have hB := tendsto_carrierRateBlock (tendsto_carrierTimeTail P M s hZ hP hM)
  have hSymm (b k : ReducedState) : B b k = B k b := by
    apply tendsto_nhds_unique (hB b k)
    apply (hB k b).congr'
    exact hFlow.mono fun _ hn => carrierRateBlock_symm (hn t ht).2.1 k b
  refine ⟨hP,hM,hMass,hSymm,?_⟩
  let vₙ (n : ℕ) := v n t
  let fₙ (n : ℕ) := cylinderCarrierFullForcing P M s n a (u n t)
  have hF (b : ReducedState) : Tendsto (fun n => fₙ n b) atTop
      (𝓝 (cylinderCarrierForcingOfRates P M s Z (U t) (r t) b)) := by
    simp only [fₙ, ← cylinderCarrierForcingOfRates_eq_cutoff P M s]
    exact tendsto_carrierForcingOfRates P M s hZ hP hM
      (fun b => (tendstoUniformlyOn_cylinderState_apply hu b).tendsto_at ht)
      (tendsto_pi_nhds.mp (hrLim t ht)) b
  apply cylinderMatrixEquation_of_tendsto K
    (fun n i => carrierRateBlock (cylinderUndividedSpaceTail P M s (Zₙ n) i))
    (fun n => carrierRateBlock (cylinderUndividedTimeTail P M s (Zₙ n)))
    (fun n i b => cylinderCutDerivative Q n i (u n t b)) vₙ fₙ A B (fun i b => d i b t)
    (V t) (cylinderCarrierForcingOfRates P M s Z (U t) (r t)) hA hB
    (fun i b => (hdLim i b).tendsto_at ht)
    (fun b => (tendstoUniformlyOn_cylinderState_apply hv b).tendsto_at ht) hF
  · filter_upwards [hCut,hFlow] with n hc hf b
    rw [show vₙ n = cylinderCompressedField P M s n Q a (u n t) from (hf t ht).2.2]
    have he := congrFun (cylinderCompressedField_cut_eq P M s n Q a (u n t) (funext (hc t ht))
      ((hf t ht).1.trans_lt (by norm_num))) b
    rwa [cylinderStateCut_apply] at he
  · filter_upwards [hCut,hFlow] with n hc hf b
    have hEq : vₙ n = cylinderCompressedField P M s n Q a (u n t) := (hf t ht).2.2
    rw [hEq]
    exact cylinderCompressedField_eq_fullMatrix P M s n Q a (u n t) (hc t ht)
      ((hf t ht).1.trans_lt (by norm_num)) (hf t ht).2.1 b

/-- The uniform velocity limit is the time derivative in the interior
of the chosen comparison set. The matrix identity itself also holds
at the endpoints when the comparison set is closed. -/
theorem hasDerivAt_carrier_of_uniform {T : Set ℝ}
    {u v : ℕ → ℝ → CylinderReducedState} {U V : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u U atTop T) (hv : TendstoUniformlyOn v V atTop T)
    (hFlow : ∀ᶠ n in atTop, ∀ t ∈ T, HasDerivAt (u n) (v n t) t)
    {t : ℝ} (ht : t ∈ interior T) : HasDerivAt U (V t) t :=
  hasDerivAt_of_tendstoUniformlyOn isOpen_interior (hv.mono interior_subset)
    (hFlow.mono fun _ hn t ht => hn t (interior_subset ht))
    (fun _ ht => hu.tendsto_at (interior_subset ht)) ht

/-- The near-flat Taylor charts contain a common closed norm ball. -/
theorem exists_carrier_closedTaylorChart {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ > (0 : ℝ), ∀ Z : ReducedComponent → HarmonicLp 1, ‖Z‖ ≤ δ → P.Fits s Z ∧ M.Fits s Z := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M s)
  refine ⟨δ/2,by positivity,?_⟩
  intro Z hZ
  have hz : Z ∈ ball (0 : ReducedComponent → HarmonicLp 1) δ := by
    rw [mem_ball, dist_zero_right]
    linarith
  exact ⟨(hBall hz).1,(hBall hz).2.1⟩

/-- The same uncut limit takes the original common entrance value at
zero, with only the Galerkin projection removed. -/
theorem carrier_at_zero_of_uniform {T : Set ℝ} {u : ℕ → ℝ → CylinderReducedState}
    {U : ℝ → CylinderReducedState} (hu : TendstoUniformlyOn u U atTop T) (h0 : 0 ∈ T)
    {u₀ : CylinderReducedState} (hEntrance : ∀ᶠ n in atTop, ∀ b, u n 0 b = cylinderCut n (u₀ b)) :
    U 0 = u₀ := by
  funext b
  exact tendsto_nhds_unique ((tendstoUniformlyOn_cylinderState_apply hu b).tendsto_at h0)
    ((tendsto_cylinderCut (u₀ b)).congr' (hEntrance.mono fun _ hn => (hn b).symm))

end QG.Scalar.Geometry.AuxiliaryPrice
