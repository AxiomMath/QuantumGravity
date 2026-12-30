import QG.Scalar.Fields.Slices.SliceAuxiliaryUniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Compact auxiliary testing of the covariant Euler equation on the stationary slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

/-- The raised linearized Einstein–scalar Euler expressions at an Einstein
background, before any wave-gauge modification. -/
def covariantEulerVariation (c : Constants) (g : Metric4) (φ : Function4) (U : Source) :
    Source :=
  let E (p : Four) := deriv (fun s : ℝ => fieldEq c (g+s • U.1) (φ+s • U.2) p) 0
  (fun p => (E p).1, fun p => (E p).2)

/-- Read a family of strong directions in the metric and scalar slots of the
same stationary chart. -/
def stationarySliceReadDirection {c : Constants} (B : StationaryEnergy c)
    (y : ℝ → Amp) (V : ℝ → FieldInput) : Source :=
  (fun p => sliceChartMetricTangent c (coordinates 2 (y p.1), B.w (coordinates 2 (y p.1))) (V p.1) p.2,
   fun p => sliceChartScalarTangent (V p.1) p.2)

/-- The weak consequence of the first-order Legendre action identity on
compact spacetime auxiliary tests. The kinetic term has zero auxiliary
variation in the flat canonical chart, so the Hamiltonian Hessian enters
with a minus sign in the Euler expression. -/
def StationaryAuxiliaryLegendre {c : Constants} (B : StationaryEnergy c) (y : ℝ → Amp)
    (I : Set ℝ) (g : Metric4) (φ : Function4) (U : Source) (V : ℝ → FieldInput) : Prop :=
  ∀ (b : TestAux), compactAux b →
    let Z : FieldInput := (0, includeAux 2 b)
    let W := stationarySliceReadDirection B y (fun _ => Z)
    ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      (∫ t, η t * (fderiv ℝ (fderiv ℝ B.A)
          (coordinates 2 (y t), B.w (coordinates 2 (y t))) (V t) Z +
        sourcePairAt g (covariantEulerVariation c g φ U) W t)) = 0

private theorem sourcePairAt_of_negative_Euler {g : Metric4} {E J W : Source} {t : ℝ}
    (hE : ∀ r : Space3, E.1 (t,r) = -J.1 (t,r) ∧ E.2 (t,r) = -J.2 (t,r)) :
    sourcePairAt g E W t = -sourcePairAt g J W t := by
  rw [sourcePairAt, sourcePairAt, ← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [(hE r).1, (hE r).2]
  simp only [contract, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_add]

private theorem continuousOn_eq_of_compact_time_tests {I : Set ℝ} {F : ℝ → ℝ}
    (hI : IsOpen I) (hF : ContinuousOn F I)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      (∫ t, η t * F t) = 0) :
    EqOn F 0 I := by
  have ha : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ I → F t = 0 :=
    hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.locallyIntegrableOn hI.measurableSet)
      (fun η hη hηc hηI => by simpa only [smul_eq_mul] using h η hη hηc hηI)
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hI.measurableSet).mpr ha)
    hI hF continuousOn_const

private theorem stationarySliceHessian_continuousOn {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hy : ∀ t ∈ I, inBall B.radius (y t))
    (hY : ContinuousOn (coordinates 2 ∘ y) I) :
    ContinuousOn (fun t => fderiv ℝ (fderiv ℝ B.A)
      (coordinates 2 (y t), B.w (coordinates 2 (y t)))) I := by
  let q := coordinates 2 ∘ y
  let P (t : ℝ) : FieldInput := (q t, B.w (q t))
  have hW : ContinuousOn B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).continuousAt.continuousWithinAt
  have hP : ContinuousOn P I :=
    hY.prodMk (hW.comp hY (fun t ht => reading_coordinates_ball B (hy t ht)))
  have hMap : MapsTo P I (Metric.ball (0 : FieldInput) (2 * B.radius)) := by
    intro t ht
    have h := hy t ht
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm h.1).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 (y t)))).trans_lt (B.graph_in_action (y t) h)
  have hH : ContinuousOn (fderiv ℝ (fderiv ℝ B.A))
      (Metric.ball (0 : FieldInput) (2 * B.radius)) := by
    intro p hp
    have hA : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
    exact ((hA.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact hH.comp hP hMap

/-- The weak compact-spacetime Legendre identity and the Euler equation
with right side `-J` give the pointwise auxiliary Hessian equation. The
compact spatial tests are dense in the same strong auxiliary space as
the sourced stationary correction. -/
theorem stationarySlice_auxiliary_equation_of_compact_tests {c : Constants} (B : StationaryEnergy c)
    {y : ℝ → Amp} {I : Set ℝ} (hI : IsOpen I)
    (hy : ∀ t ∈ I, inBall B.radius (y t))
    (hY : ContinuousOn (coordinates 2 ∘ y) I)
    {g : Metric4} {φ : Function4} {U J : Source} {V : ℝ → FieldInput} {a : ℝ → Auxiliary 2}
    (hV : ContinuousOn V I) (ha : ContinuousOn a I)
    (hLegendre : StationaryAuxiliaryLegendre B y I g φ U V)
    (hEuler : ∀ p : Four, p.1 ∈ I →
      HasDerivAt (fun s : ℝ => fieldEq c (g+s • U.1) (φ+s • U.2) p) (-J.1 p,-J.2 p) 0)
    (haux : ∀ t ∈ I,
      let q := coordinates 2 (y t)
      let P : FieldInput := (q,B.w q)
      let ρ := fun r => massElement (g (t,r))
      ∃ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
        (hs : Integrable (sliceScalarWeight J t ρ)), ∀ u : Auxiliary 2,
        fderiv ℝ (fderiv ℝ B.A) P (0,a t) (0,u) = strongSliceLoad B J t ρ hm hs q (0,u)) :
    ∀ t ∈ I, ∀ u : Auxiliary 2,
      let P : FieldInput := (coordinates 2 (y t), B.w (coordinates 2 (y t)))
      fderiv ℝ (fderiv ℝ B.A) P (V t) (0,u) = fderiv ℝ (fderiv ℝ B.A) P (0,a t) (0,u) := by
  let H (t : ℝ) : FieldInput →L[ℝ] FieldInput →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ B.A)
    (coordinates 2 (y t), B.w (coordinates 2 (y t)))
  let A (s : ℝ) : FieldInput := (0,a s)
  have hH : ContinuousOn H I := stationarySliceHessian_continuousOn B hy hY
  have hA : ContinuousOn A I := continuousOn_const.prodMk ha
  have hApply (v : ℝ → FieldInput) (hv : ContinuousOn v I) :
      ContinuousOn (fun s => H s (v s)) I :=
    ContinuousOn.clm_apply (𝕜 := ℝ) (E := FieldInput) (F := FieldInput →L[ℝ] ℝ)
      (f := H) (g := v) hH hv
  have htest (b : TestAux) (hb : compactAux b) (t : ℝ) (ht : t ∈ I) :
      H t (V t) (0,includeAux 2 b) = H t (0,a t) (0,includeAux 2 b) := by
    let Z : FieldInput := (0,includeAux 2 b)
    let F (s : ℝ) := H s (V s) Z - H s (A s) Z
    let W := stationarySliceReadDirection B y (fun _ => Z)
    let G (s : ℝ) := H s (V s) Z + sourcePairAt g (covariantEulerVariation c g φ U) W s
    have hEval (v : ℝ → FieldInput) (hv : ContinuousOn v I) :
        ContinuousOn (fun s => H s (v s) Z) I :=
      ContinuousOn.clm_apply (𝕜 := ℝ) (E := FieldInput) (F := ℝ)
        (f := fun s => H s (v s)) (g := fun _ => Z) (hApply v hv) continuousOn_const
    have hF : ContinuousOn F I := (hEval V hV).sub (hEval A hA)
    have hSource (s : ℝ) (hs : s ∈ I) : H s (A s) Z = sourcePairAt g J W s := by
      let q := coordinates 2 (y s)
      let ρ (r : Space3) := massElement (g (s,r))
      obtain ⟨hm, hw, hAeq⟩ := haux s hs
      calc
        H s (A s) Z = strongSliceLoad B J s ρ hm hw q Z := hAeq (includeAux 2 b)
        _ = sourcePairAt g J W s :=
          strongSliceReading_fderiv_eq_chart_tangent c J s ρ hm hw (q,B.w q) Z
    have hE (s : ℝ) (hs : s ∈ I) :
        sourcePairAt g (covariantEulerVariation c g φ U) W s = -sourcePairAt g J W s :=
      sourcePairAt_of_negative_Euler (fun r => by
        have he := (hEuler (s,r) hs).deriv
        exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)
    have hZero := continuousOn_eq_of_compact_time_tests hI hF (fun η hη hηc hηI => by
      have hTest : (∫ s, η s * G s) = 0 := hLegendre b hb η hη hηc hηI
      calc
        (∫ s, η s * F s) = ∫ s, η s * G s := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro s
          change η s * F s = η s * G s
          by_cases hs : s ∈ I
          · have hFG : F s = G s := by
              simp only [F, G, sub_eq_add_neg, hE s hs, hSource s hs]
            exact congrArg (η s * ·) hFG
          · have hz : η s = 0 := image_eq_zero_of_notMem_tsupport (fun hs' => hs (hηI hs'))
            simp only [hz, zero_mul]
        _ = 0 := hTest)
    exact sub_eq_zero.mp (hZero ht)
  intro t ht u
  let R := ContinuousLinearMap.inr ℝ Phase (Auxiliary 2)
  let L₁ := (H t (V t)).comp R
  let L₂ := (H t (0,a t)).comp R
  have he (b : {b : TestAux // compactAux b}) :
      L₁ (includeAux 2 b.val) = L₂ (includeAux 2 b.val) := htest b.val b.property t ht
  exact congrFun ((dense_includeCompactAux 2).equalizer L₁.continuous L₂.continuous (funext he)) u

end QG.Scalar.Fields
