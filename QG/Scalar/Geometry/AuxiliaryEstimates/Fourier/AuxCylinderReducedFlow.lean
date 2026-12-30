import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceResidual
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTaylorSmooth

/-! The local projected reduced Einstein–scalar evolution, with the
initial configuration entering as a separate weighted L¹ coefficient. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1000000

local instance cylinderReducedLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- One coefficient for each principal derivative or lower-order rate product. -/
abbrev ReducedCoefficient := (Axis × Index) ⊕ (ReducedComponent × ReducedRate × ReducedRate)

def reducedCoefficient (c : Constants) (i : ReducedCoefficient) (z : ReducedComponent → ℝ) : ℝ :=
  i.elim (fun ab => reducedPrincipal z ab.1 ab.2)
    (fun jkl => reducedQuadratic c z jkl.1 jkl.2.1 jkl.2.2)

theorem analyticAt_reducedCoefficient (c : Constants) (i : ReducedCoefficient) :
    AnalyticAt ℝ (reducedCoefficient c i) 0 := by
  cases i with
  | inl ab => exact analyticAt_reducedPrincipal ab.1 ab.2
  | inr jkl => exact analyticAt_reducedQuadratic c jkl.1 jkl.2.1 jkl.2.2

/-- A Taylor expansion of each actual velocity coefficient, with a strict
radius available for substitution in the weighted harmonic L¹ space. -/
structure ReducedTaylorData (c : Constants) where
  series : ReducedCoefficient → FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ
  radius : ReducedCoefficient → ℝ≥0∞
  inner : ReducedCoefficient → ℝ≥0
  hasSeries : ∀ i, HasFPowerSeriesOnBall (reducedCoefficient c i) (series i) 0 (radius i)
  inner_pos : ∀ i, 0 < inner i
  inner_lt : ∀ i, (inner i : ℝ≥0∞) < radius i

theorem exists_reducedTaylorData (c : Constants) : Nonempty (ReducedTaylorData c) := by
  have h (i : ReducedCoefficient) := analyticAt_reducedCoefficient c i
  choose p R hp using h
  have hinner (i : ReducedCoefficient) : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < R i := by
    obtain ⟨r, hr, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hp i).r_pos
    exact ⟨r, by exact_mod_cast hr, hR⟩
  choose r hr hR using hinner
  exact ⟨⟨p, R, r, hp, hr, hR⟩⟩

def ReducedTaylorData.Fits {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) : Prop :=
  ∀ i, normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖a‖ₑ) <
    (P.inner i : ℝ≥0∞)

def coefficientTail {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) : HarmonicLp 1 :=
  (sourceTaylorExpansion s (coordinateTaylorCoefficient (P.series i))).sum a

def multiplyCoefficient (s : ℕ) : HarmonicLp 1 →L[ℂ] RateSource →L[ℂ] RateSource :=
  (mixedSourceProductCLM s (normalizedModeYoung_L2 s)).comp diagonalSourceCLM

def applyCoefficient {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) (v : RateSource) : RateSource :=
  (reducedCoefficient c i 0 : ℂ) • v + multiplyCoefficient s (coefficientTail P s a i) v

/-- Configuration increments and the full first rate list. -/
abbrev ReducedState := ReducedComponent ⊕ ReducedRate

abbrev CylinderReducedState := ReducedState → CylinderL2

def configurationSources (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) : ReducedComponent → HarmonicLp 1 :=
  fun j => a j + cylinderCutToSource s n (Or.inl rfl) (u (.inl j))

def sourceRate (s n : ℕ) (u : CylinderReducedState) (k : ReducedRate) : RateSource :=
  cylinderCutToRate s n (u (.inr k))

def sourceRateDerivative (s n : ℕ) (Q : ℝ) (u : CylinderReducedState)
    (a : Axis) (k : ReducedRate) : RateSource :=
  cylinderCutToRate s n (cylinderCutDerivative Q n a (u (.inr k)))

/-- The full nonlinear acceleration in the harmonic source norms. -/
def cylinderReducedAcceleration {c : Constants} (P : ReducedTaylorData c) (s n : ℕ)
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) : RateSource :=
  (∑ i : Axis, ∑ b : Index, applyCoefficient P s (configurationSources s n a u)
    (.inl (i, b)) (sourceRateDerivative s n Q u i (b, j))) +
  ∑ i : ReducedRate, ∑ k : ReducedRate, applyCoefficient P s (configurationSources s n a u)
    (.inr (j, i, k)) (rateProductL2 s (sourceRate s n u i) (sourceRate s n u k))

def accelerationToCylinder (s : ℕ) : RateSource →L[ℂ] CylinderL2 :=
  (sourceToCylinder s).comp ((ContinuousLinearMap.snd ℂ _ _).comp (SourceIntersection 2).subtypeL)

/-- The field before the outer Fourier projection. -/
def cylinderReducedField {c : Constants} (P : ReducedTaylorData c) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) : CylinderReducedState :=
  fun
  | .inl j => u (.inr (0, j))
  | .inr (b, j) => Fin.cases
      (accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j))
      (fun i => cylinderCutDerivative Q n i (u (.inr (0, j)))) b

private theorem contDiffAt_apply_complex_bilinear {X F G H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (B : F →L[ℂ] G →L[ℂ] H) {f : X → F} {g : X → G} {u : X}
    (hf : ContDiffAt ℝ 1 f u) (hg : ContDiffAt ℝ 1 g u) :
    ContDiffAt ℝ 1 (fun x => B (f x) (g x)) u :=
  (((B.bilinearRestrictScalars ℝ).contDiff.contDiffAt).comp u hf).clm_apply hg

private theorem contDiffAt_configurationSources (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) : ContDiffAt ℝ 1 (configurationSources s n a) u := by
  apply contDiffAt_pi.mpr
  intro j
  exact contDiffAt_const.add (((cylinderCutToSource s n (Or.inl rfl)).restrictScalars ℝ).contDiff.contDiffAt.comp u
    ((ContinuousLinearMap.proj (.inl j) : CylinderReducedState →L[ℝ] CylinderL2).contDiff.contDiffAt))

private theorem contDiffAt_applyCoefficient {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) {u : CylinderReducedState}
    (ha : P.Fits s (configurationSources s n a u)) (i : ReducedCoefficient)
    {v : CylinderReducedState → RateSource} (hv : ContDiffAt ℝ 1 v u) :
    ContDiffAt ℝ 1 (fun x => applyCoefficient P s (configurationSources s n a x) i (v x)) u := by
  have htail : ContDiffAt ℝ 1 (fun x => coefficientTail P s (configurationSources s n a x) i) u := by
    have hsmooth := (sourceTaylorSum_smooth_and_density s (P.series i) (configurationSources s n a u)
      (P.inner_pos i) ((P.inner_lt i).trans_le (P.hasSeries i).r_le) (ha i)).1
    exact (hsmooth.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp u (contDiffAt_configurationSources s n a u)
  exact (hv.const_smul _).add (contDiffAt_apply_complex_bilinear (multiplyCoefficient s) htail hv)

theorem contDiffAt_cylinderReducedField {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) {u : CylinderReducedState}
    (ha : P.Fits s (configurationSources s n a u)) :
    ContDiffAt ℝ 1 (cylinderReducedField P s n Q a) u := by
  have hrate (k : ReducedRate) : ContDiffAt ℝ 1 (fun x => sourceRate s n x k) u :=
    ((cylinderCutToRate s n).restrictScalars ℝ).contDiff.contDiffAt.comp u
      ((ContinuousLinearMap.proj (.inr k) : CylinderReducedState →L[ℝ] CylinderL2).contDiff.contDiffAt)
  have hderiv (i : Axis) (k : ReducedRate) :
      ContDiffAt ℝ 1 (fun x => cylinderCutDerivative Q n i (x (.inr k))) u :=
    ((cylinderCutDerivative Q n i).restrictScalars ℝ).contDiff.contDiffAt.comp u
      ((ContinuousLinearMap.proj (.inr k) : CylinderReducedState →L[ℝ] CylinderL2).contDiff.contDiffAt)
  have haccel (j : ReducedComponent) :
      ContDiffAt ℝ 1 (fun v => cylinderReducedAcceleration P s n Q a v j) u := by
    unfold cylinderReducedAcceleration
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro i _
      apply ContDiffAt.sum
      intro b _
      exact contDiffAt_applyCoefficient P s n a ha (.inl (i, b))
        (((cylinderCutToRate s n).restrictScalars ℝ).contDiff.contDiffAt.comp u (hderiv i (b, j)))
    · apply ContDiffAt.sum
      intro i _
      apply ContDiffAt.sum
      intro k _
      exact contDiffAt_applyCoefficient P s n a ha (.inr (j, i, k))
        (contDiffAt_apply_complex_bilinear (multiplyCoefficient s)
          (((firstSourceCLM 2).restrictScalars ℝ).contDiff.contDiffAt.comp u (hrate i)) (hrate k))
  apply contDiffAt_pi.mpr
  intro k
  rcases k with j | ⟨b, j⟩
  · exact (ContinuousLinearMap.proj (.inr (0, j)) : CylinderReducedState →L[ℝ] CylinderL2).contDiff.contDiffAt
  · induction b using Fin.cases with
    | zero => exact ((accelerationToCylinder s).restrictScalars ℝ).contDiff.contDiffAt.comp u (haccel j)
    | succ i => exact hderiv i (0, j)

/-- For fixed carrier and cutoff there is a local projected solution of the
actual nonlinear reduced system. The time interval includes both signs. -/
theorem cylinderReduced_local_flow {c : Constants} (P : ReducedTaylorData c) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (ha : P.Fits s a) :
    ∃ ε > 0, ∃ u : ℝ → CylinderReducedState,
      (∀ j, u 0 (.inl j) = 0) ∧
      (∀ k, u 0 (.inr k) = cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-ε) ε,
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0, j))) t) ∧
        (∀ j i, HasDerivAt (fun τ => u τ (.inr (i.succ, j)))
          (cylinderCutDerivative Q n i (u t (.inr (0, j)))) t) ∧
        (∀ j, HasDerivAt (fun τ => u τ (.inr (0, j)))
          (cylinderCut n (accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j))) t) ∧
        (∀ j i, u t (.inr (i.succ, j)) = cylinderCut n (v₀ (i.succ, j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) := by
  let u₀ : CylinderReducedState := Sum.elim (fun _ => 0) v₀
  have hfit : P.Fits s (configurationSources s n a (fun k => cylinderCut n (u₀ k))) := by
    have he : configurationSources s n a (fun k => cylinderCut n (u₀ k)) = a := by
      funext j
      simp [configurationSources, u₀]
    rwa [he]
  obtain ⟨ε, hε, u, h₀, ht⟩ := cylinderCut_local_flow n (cylinderReducedField P s n Q a) u₀
    (contDiffAt_cylinderReducedField P s n Q a hfit)
  have hd (t : ℝ) (h : t ∈ Ioo (-ε) ε) (k : ReducedState) :
      HasDerivAt (fun τ => u τ k) (cylinderCut n (cylinderReducedField P s n Q a (u t) k)) t :=
    (ContinuousLinearMap.proj k : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt t (ht t h).2
  have hval₀ (j : ReducedComponent) : u 0 (.inl j) = 0 := by simp [h₀, u₀]
  have hrate₀ (k : ReducedRate) : u 0 (.inr k) = cylinderCut n (v₀ k) := by simp [h₀, u₀]
  have hval (t : ℝ) (h : t ∈ Ioo (-ε) ε) (j : ReducedComponent) :
      HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0, j))) t := by
    simpa only [cylinderReducedField, (ht t h).1] using hd t h (.inl j)
  have hgrad (t : ℝ) (h : t ∈ Ioo (-ε) ε) (j : ReducedComponent) (i : Axis) :
      HasDerivAt (fun τ => u τ (.inr (i.succ, j)))
        (cylinderCutDerivative Q n i (u t (.inr (0, j)))) t := by
    simpa only [cylinderReducedField, Fin.cases_succ, cylinderCut_cutDerivative]
      using hd t h (.inr (i.succ, j))
  refine ⟨ε, hε, u, hval₀, hrate₀, fun t h =>
    ⟨(ht t h).1, hval t h, hgrad t h, fun j => hd t h (.inr (0, j)), ?_⟩⟩
  intro j i
  let D := (cylinderCutDerivative Q n i).restrictScalars ℝ
  let w (τ : ℝ) := u τ (.inr (i.succ, j)) - D (u τ (.inl j))
  have hzero (τ : ℝ) (hτ : τ ∈ Ioo (-ε) ε) : HasDerivAt w 0 τ :=
    ((hgrad τ hτ j i).sub (D.hasFDerivAt.comp_hasDerivAt τ (hval τ hτ j))).congr_deriv (sub_self _)
  have he : EqOn w (fun _ => cylinderCut n (v₀ (i.succ, j))) (Ioo (-ε) ε) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    · exact fun τ hτ => (hzero τ hτ).differentiableAt.differentiableWithinAt
    · exact (differentiable_const _).differentiableOn
    · intro τ hτ
      rw [(hzero τ hτ).deriv, deriv_const]
    · exact ⟨neg_lt_zero.mpr hε, hε⟩
    · simp [w, hval₀, hrate₀]
  exact eq_add_of_sub_eq (he h)

end QG.Scalar.Geometry.AuxiliaryPrice
