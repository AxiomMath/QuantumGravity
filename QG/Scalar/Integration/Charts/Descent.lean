import QG.Canonical.ProperChange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Closedness of the canonical pairing of the actual moved slices, and
the inputs needed for horizontal and finite descent. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical QG.Canonical.ProperChange QG.ScalarModel

/-- Derivative evidence for each slot of a canonical slice curve. -/
structure HasSliceDerivAt (A : ℝ → SliceData) (V : SliceData) (a : ℝ) : Prop where
  metric (r : Space3) (i j : Axis) :
    HasDerivAt (fun s => (A s).1 r i j) (V.1 r i j) a
  momentum (r : Space3) (i j : Axis) :
    HasDerivAt (fun s => (A s).2.1 r i j) (V.2.1 r i j) a
  scalar (r : Space3) : HasDerivAt (fun s => (A s).2.2.1 r) (V.2.2.1 r) a
  scalarMomentum (r : Space3) : HasDerivAt (fun s => (A s).2.2.2 r) (V.2.2.2 r) a

private theorem hasDerivAt_dot3 {A B : ℝ → Mat3} {V W : Mat3} {a : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (V i j) a)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (W i j) a) :
    HasDerivAt (fun s => dot3 (A s) (B s)) (dot3 V (B a) + dot3 (A a) W) a := by
  have h (i : Axis) := HasDerivAt.sum (u := Finset.univ) fun j _ => (hA i j).mul (hB i j)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  convert hs using 1
  · funext s
    simp only [dot3, Finset.sum_apply, Pi.mul_apply]
  · simp only [dot3, Finset.sum_add_distrib]

theorem HasSliceDerivAt.pairingDensity {A B : ℝ → SliceData} {V W : SliceData} {a : ℝ}
    (hA : HasSliceDerivAt A V a) (hB : HasSliceDerivAt B W a) (r : Space3) :
    HasDerivAt (fun s => ProperChange.pairingDensity (A s) (B s) r)
      (ProperChange.pairingDensity V (B a) r + ProperChange.pairingDensity (A a) W r) a := by
  have hg := hasDerivAt_dot3 (hA.metric r) (hB.momentum r)
  have hp := hasDerivAt_dot3 (hA.momentum r) (hB.metric r)
  have hφ := (hA.scalar r).mul (hB.scalarMomentum r)
  have hπ := (hA.scalarMomentum r).mul (hB.scalar r)
  convert ((hg.sub hp).add hφ).sub hπ using 1
  · rfl
  · simp only [ProperChange.pairingDensity, directionAt, QG.Geometry.Hamiltonian.pairing]
    ring

theorem pairingDensity_swap (A B : SliceData) (r : Space3) :
    pairingDensity A B r = -pairingDensity B A r := by
  simp only [pairingDensity, directionAt, QG.Geometry.Hamiltonian.pairing,
    QG.Geometry.dot3_comm (A.1 r) (B.2.1 r), QG.Geometry.dot3_comm (A.2.1 r) (B.1 r)]
  ring

private theorem parameterLine_add (y : MotionParameter) (i : Axis) (a b : ℝ) :
    parameterLine (parameterLine y i a) i b = parameterLine y i (a + b) := by
  fin_cases i <;> simp [parameterLine, add_assoc]

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
  {p : Four} {M : Motion Z u p} {O : Set MotionParameter}

/-- The mixed jets differentiate the actual tangent slots with respect to a
second motion parameter. The first axis indexes the differentiating line. -/
structure MotionMixedJets (M : Motion Z u p) (c : Constants) (O : Set MotionParameter) where
  jet : MotionParameter → Axis → Axis → SliceData
  derivative : ∀ y ∈ O, ∀ k i, HasSliceDerivAt
    (fun a => M.tangent c (parameterLine y k a) i) (jet y k i) 0
  symmetric : ∀ y ∈ O, ∀ k i, jet y k i = jet y i k

/-- The derivative density for the pairing of tangents i and j along k. -/
def MotionMixedJets.pairingRate (J : MotionMixedJets M c O)
    (y : MotionParameter) (k i j : Axis) (r : Space3) : ℝ :=
  pairingDensity (J.jet y k i) (M.tangent c y j) r +
    pairingDensity (M.tangent c y i) (J.jet y k j) r

theorem MotionMixedJets.pairingRate_cyclic (J : MotionMixedJets M c O)
    {y : MotionParameter} (hy : y ∈ O) (r : Space3) :
    J.pairingRate y 0 1 2 r = J.pairingRate y 1 0 2 r - J.pairingRate y 2 0 1 r := by
  simp only [pairingRate, J.symmetric y hy 1 0, J.symmetric y hy 2 0, J.symmetric y hy 2 1,
    pairingDensity_swap (J.jet y 0 2) (M.tangent c y 1) r]
  ring

theorem MotionMixedJets.hasDerivAt_pairingLine (J : MotionMixedJets M c O)
    {y : MotionParameter} {a : ℝ} (k i j : Axis) (hy : parameterLine y k a ∈ O) (r : Space3) :
    HasDerivAt (fun t => pairingDensity (M.tangent c (parameterLine y k t) i)
      (M.tangent c (parameterLine y k t) j) r)
      (J.pairingRate (parameterLine y k a) k i j r) a := by
  have hd := (J.derivative _ hy k i).pairingDensity (J.derivative _ hy k j) r
  have hc := hd.comp_of_eq a ((hasDerivAt_id a).sub_const a) (sub_self a).symm
  simpa only [Function.comp_def, parameterLine_add, parameterLine_zero, id_eq, add_sub_cancel,
    mul_one, pairingRate] using hc

/-- A volume-integrable bound on one parameter line. The same
parameter neighborhood works for almost every spatial point. -/
def MotionMixedJets.DominatedLine (J : MotionMixedJets M c O)
    (y : MotionParameter) (k i j : Axis) : Prop :=
  ∃ s ∈ 𝓝 (0 : ℝ), ∃ bound : Space3 → ℝ, Integrable bound ∧
    ∀ᵐ r ∂volume, ∀ a ∈ s, ‖J.pairingRate (parameterLine y k a) k i j r‖ ≤ bound r

private theorem eventually_parameterLine_mem (hO : IsOpen O) {y : MotionParameter}
    (hy : y ∈ O) (k : Axis) : ∀ᶠ a in 𝓝 0, parameterLine y k a ∈ O := by
  apply (continuous_parameterLine y k).continuousAt.eventually
  rw [parameterLine_zero]
  exact hO.mem_nhds hy

/-- Joint parameter regularity of the four moved slice slots, at each
spatial point. No spatial domination is part of this condition. -/
structure MotionSliceC2 (M : Motion Z u p) (c : Constants) (O : Set MotionParameter) : Prop where
  metric (r : Space3) (i j : Axis) : ContDiffOn ℝ 2 (fun q => (M.slice c q).1 r i j) O
  momentum (r : Space3) (i j : Axis) : ContDiffOn ℝ 2 (fun q => (M.slice c q).2.1 r i j) O
  scalar (r : Space3) : ContDiffOn ℝ 2 (fun q => (M.slice c q).2.2.1 r) O
  scalarMomentum (r : Space3) : ContDiffOn ℝ 2 (fun q => (M.slice c q).2.2.2 r) O

private def parameterVelocity (i : Axis) : MotionParameter :=
  (if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0)

private theorem hasDerivAt_parameterLine (y : MotionParameter) (i : Axis) (a : ℝ) :
    HasDerivAt (parameterLine y i) (parameterVelocity i) a := by
  have he : parameterLine y i = fun t => y + t • parameterVelocity i := by
    funext t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals fin_cases i <;> simp [parameterLine, parameterVelocity]
  rw [he]
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id a).smul_const (parameterVelocity i)).const_add y)

private theorem deriv_parameterLine {f : MotionParameter → ℝ} {y : MotionParameter}
    (hf : DifferentiableAt ℝ f y) (i : Axis) :
    deriv (fun a => f (parameterLine y i a)) 0 = fderiv ℝ f y (parameterVelocity i) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_parameterLine y i 0)
    (parameterLine_zero y i).symm).deriv

private theorem hasDerivAt_mixedParameterLine {f : MotionParameter → ℝ}
    (hf : ContDiffOn ℝ 2 f O) (hO : IsOpen O) {y : MotionParameter} (hy : y ∈ O) (k i : Axis) :
    HasDerivAt (fun a => deriv (fun b => f (parameterLine (parameterLine y k a) i b)) 0)
      (fderiv ℝ (fderiv ℝ f) y (parameterVelocity k) (parameterVelocity i)) 0 := by
  have hf' := ((hf y hy).contDiffAt (hO.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)
  have hd := hf'.differentiableAt one_ne_zero |>.hasFDerivAt
  have hl := hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_parameterLine y k 0)
    (parameterLine_zero y k).symm
  have he := (ContinuousLinearMap.apply ℝ ℝ (parameterVelocity i)).hasFDerivAt.comp_hasDerivAt 0 hl
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_parameterLine_mem hO hy k] with a ha
  exact deriv_parameterLine ((hf _ ha).contDiffAt (hO.mem_nhds ha)
    |>.differentiableAt two_ne_zero) i

private theorem fderiv_parameter_swap {f : MotionParameter → ℝ} (hf : ContDiffOn ℝ 2 f O)
    (hO : IsOpen O) {y : MotionParameter} (hy : y ∈ O) (k i : Axis) :
    fderiv ℝ (fderiv ℝ f) y (parameterVelocity k) (parameterVelocity i) =
      fderiv ℝ (fderiv ℝ f) y (parameterVelocity i) (parameterVelocity k) :=
  ((hf y hy).contDiffAt (hO.mem_nhds hy)).isSymmSndFDerivAt (by simp) _ _

/-- Pointwise Hessian symmetry supplies the mixed jets of the canonical
tangents for a jointly twice differentiable moved slice. -/
def MotionSliceC2.mixedJets (h : MotionSliceC2 M c O) (hO : IsOpen O) :
    MotionMixedJets M c O where
  jet y k i :=
    let second (f : MotionParameter → ℝ) :=
      fderiv ℝ (fderiv ℝ f) y (parameterVelocity k) (parameterVelocity i)
    (fun r => Matrix.of fun a b => second (fun q => (M.slice c q).1 r a b),
     fun r => Matrix.of fun a b => second (fun q => (M.slice c q).2.1 r a b),
     fun r => second (fun q => (M.slice c q).2.2.1 r),
     fun r => second (fun q => (M.slice c q).2.2.2 r))
  derivative y hy k i :=
    ⟨fun r a b => hasDerivAt_mixedParameterLine (h.metric r a b) hO hy k i,
      fun r a b => hasDerivAt_mixedParameterLine (h.momentum r a b) hO hy k i,
      fun r => hasDerivAt_mixedParameterLine (h.scalar r) hO hy k i,
      fun r => hasDerivAt_mixedParameterLine (h.scalarMomentum r) hO hy k i⟩
  symmetric y hy k i := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext r
      exact Matrix.ext fun a b => fderiv_parameter_swap (h.metric r a b) hO hy k i
    · funext r
      exact Matrix.ext fun a b => fderiv_parameter_swap (h.momentum r a b) hO hy k i
    · funext r
      exact fderiv_parameter_swap (h.scalar r) hO hy k i
    · funext r
      exact fderiv_parameter_swap (h.scalarMomentum r) hO hy k i

/-- Derivative measurability follows from the measurable nearby pairings
by taking the limit of difference quotients. -/
theorem MotionMixedJets.pairingRate_measurable (J : MotionMixedJets M c O) (hO : IsOpen O)
    {y : MotionParameter} (hy : y ∈ O) {k i j : Axis}
    (hμ : ∀ q ∈ O,
      AEStronglyMeasurable (pairingDensity (M.tangent c q i) (M.tangent c q j)) volume) :
    AEStronglyMeasurable (J.pairingRate y k i j) volume := by
  classical
  let f := fun a => pairingDensity (M.tangent c (parameterLine y k a) i)
    (M.tangent c (parameterLine y k a) j)
  let Q := fun a r => if parameterLine y k a ∈ O then a⁻¹ * (f a r - f 0 r) else 0
  have h₀ : AEStronglyMeasurable (f 0) volume := by
    simpa only [f, parameterLine_zero] using hμ y hy
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (f := Q) ?_ (.of_forall fun r => ?_)
  · intro a
    by_cases ha : parameterLine y k a ∈ O
    · simp only [Q, ite_eq_left ha]
      change AEStronglyMeasurable ((fun _ : Space3 => a⁻¹) * (f a - f 0)) volume
      exact aestronglyMeasurable_const.mul ((hμ _ ha).sub h₀)
    · simp only [Q, ite_eq_right ha]
      exact aestronglyMeasurable_const
  · have hd := J.hasDerivAt_pairingLine k i j (a := 0)
      (by simpa only [parameterLine_zero] using hy) r
    have hs := hd.tendsto_slope_zero
    simp only [parameterLine_zero, zero_add, smul_eq_mul] at hs
    apply hs.congr'
    filter_upwards [(eventually_parameterLine_mem hO hy k).filter_mono nhdsWithin_le_nhds]
      with a ha
    simp only [Q, ite_eq_left ha, f, parameterLine_zero]

theorem MotionMixedJets.integral_derivative (J : MotionMixedJets M c O) (hO : IsOpen O)
    {y : MotionParameter} (hy : y ∈ O) {k i j : Axis} (h : J.DominatedLine y k i j)
    (hi : ∀ q ∈ O, Integrable (pairingDensity (M.tangent c q i) (M.tangent c q j))) :
    Integrable (J.pairingRate y k i j) ∧
      HasDerivAt (fun a => ∫ r, pairingDensity (M.tangent c (parameterLine y k a) i)
        (M.tangent c (parameterLine y k a) j) r) (∫ r, J.pairingRate y k i j r) 0 := by
  obtain ⟨s, hs, bound, hb, hbound⟩ := h
  have hmem := eventually_parameterLine_mem hO hy k
  have hμ := J.pairingRate_measurable hO hy (k := k) (fun q hq => (hi q hq).aestronglyMeasurable)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (inter_mem hs hmem) (hmem.mono fun q hq => (hi _ hq).aestronglyMeasurable)
    (by simpa only [parameterLine_zero] using hi y hy)
    (by simpa only [parameterLine_zero] using hμ)
    (hbound.mono fun r hr a ha => hr a ha.1) hb
    (.of_forall fun r a ha => J.hasDerivAt_pairingLine k i j ha.2 r)
  simpa only [parameterLine_zero] using hd

structure MotionMixedJets.PairingLines (J : MotionMixedJets M c O) : Prop where
  transverse (y : MotionParameter) (hy : y ∈ O) : J.DominatedLine y 0 1 2
  first (y : MotionParameter) (hy : y ∈ O) : J.DominatedLine y 1 0 2
  second (y : MotionParameter) (hy : y ∈ O) : J.DominatedLine y 2 0 1

/-- Use the actual spatial volume integrals as the values of the closed
pairing patch. Only the three lines in the exterior derivative are
differentiated. -/
def MotionMixedJets.toPairingPatch (J : MotionMixedJets M c O) (hO : IsOpen O)
    (hI : ∀ y ∈ O, ∀ i j, Integrable (pairingDensity (M.tangent c y i) (M.tangent c y j)))
    (h : J.PairingLines) : M.PairingPatch c .integrable O where
  form i j y := ∫ r, pairingDensity (M.tangent c y i) (M.tangent c y j) r
  measured y hy i j := ⟨hI y hy i j, rfl⟩
  closed y hy := by
    obtain ⟨_, hd₀⟩ := J.integral_derivative hO hy (h.transverse y hy) (fun q hq => hI q hq 1 2)
    obtain ⟨hi₁, hd₁⟩ := J.integral_derivative hO hy (h.first y hy) (fun q hq => hI q hq 0 2)
    obtain ⟨hi₂, hd₂⟩ := J.integral_derivative hO hy (h.second y hy) (fun q hq => hI q hq 0 1)
    have he : (∫ r, J.pairingRate y 0 1 2 r) =
        (∫ r, J.pairingRate y 1 0 2 r) - ∫ r, J.pairingRate y 2 0 1 r := by
      rw [← integral_sub hi₁ hi₂]
      exact integral_congr_ae (.of_forall (J.pairingRate_cyclic hy))
    exact ⟨_, _, he ▸ hd₀, hd₁, hd₂⟩

section Hamiltonian

variable {old new : Set Four} {G F : ConstrainedFamily c Z u old new p}

/-- The moving slice of the gauge curve has the canonical generator at its
base slice. The smearing includes the motion of the marked time. -/
def GaugeGeneratorAlignment (G : ConstrainedFamily c Z u old new p) : Prop :=
  G.movedTangent = sliceGenerator c (G.movedSlice 0) G.smearing

/-- Hamiltonian integration by parts for the test curve at that fixed
smearing, using the measured charge difference for the surface term. -/
def MeasuredHamiltonVariation (G F : ConstrainedFamily c Z u old new p) : Prop :=
  let X := sliceGenerator c (F.movedSlice 0) G.smearing
  ∃ surfaceTest : Four →L[ℝ] ℝ,
    Integrable (pairingDensity X F.movedTangent) ∧
      HasDerivAt (fun a => smeared c (F.movedSlice a) G.smearing +
        surfaceTest (F.after a - F.before a)) (∫ r, pairingDensity X F.movedTangent r) 0

theorem hamiltonVariation_of_alignment (hG : Vertical G) (hF : SliceVariation F)
    (ha : GaugeGeneratorAlignment G) (hv : MeasuredHamiltonVariation G F) :
    ∃ surfaceTest, HamiltonVariation G F .integrable (fun _ => G.smearing) surfaceTest := by
  obtain ⟨surfaceTest, hi, hv⟩ := hv
  refine ⟨surfaceTest, hG.1, hF, rfl, ?_, _, ⟨hi, rfl⟩, hv⟩
  unfold GaugeGeneratorAlignment at ha
  rw [G.movedSlice_zero, ← F.movedSlice_zero] at ha
  exact ha

theorem horizontal_descent_of_alignment (hp : ProperAt c Z u old new p) (hG : Vertical G)
    (hF : SliceVariation F) (ha : GaugeGeneratorAlignment G)
    (hv : MeasuredHamiltonVariation G F) {b : ℝ}
    (hb : CanonicalPairing .integrable G.movedTangent F.movedTangent b) : b = 0 := by
  obtain ⟨_, H⟩ := hamiltonVariation_of_alignment hG hF ha hv
  exact hb.unique (hp.canonical_horizontal H)

theorem hamiltonAt_of_regularPair {y : MotionParameter} {i : Axis}
    (hr : M.regularPair c y i)
    (h : ∀ old new, ProperAt c (M.original y.2.1 y.2.2) (M.changes y) old new
        (M.mark y.2.1 y.2.2) →
      ∀ G F : ConstrainedFamily c (M.original y.2.1 y.2.2) (M.changes y) old new
        (M.mark y.2.1 y.2.2), Vertical G → SliceVariation F →
        M.Represents G y 0 → M.Represents F y i →
        GaugeGeneratorAlignment G ∧ MeasuredHamiltonVariation G F) :
    M.HamiltonAt c .integrable y i := by
  obtain ⟨old, new, hp, G, F, hG, hF, hg, hf⟩ := hr
  obtain ⟨ha, hv⟩ := h old new hp G F hG hF hg hf
  obtain ⟨surfaceTest, H⟩ := hamiltonVariation_of_alignment hG hF ha hv
  exact ⟨old, new, hp, G, F, (fun _ => G.smearing), surfaceTest, H, hg, hf⟩

end Hamiltonian

private theorem pairingDensity_self (A : SliceData) (r : Space3) :
    pairingDensity A A r = 0 := by
  have he := pairingDensity_swap A A r
  linarith

private theorem integrable_pairingDensity_swap {A B : SliceData}
    (h : Integrable (pairingDensity A B)) : Integrable (pairingDensity B A) := by
  simpa only [show pairingDensity B A = -pairingDensity A B from
    funext (pairingDensity_swap B A)] using h.neg

/-- The mixed horizontal identities supply their own integrability. It
suffices to separately control the transverse pairing on the open patch. -/
theorem integrable_motion_pairings {y : MotionParameter}
    (hH : M.HamiltonAt c .integrable y 1 ∧ M.HamiltonAt c .integrable y 2)
    (hI : Integrable (pairingDensity (M.tangent c y 1) (M.tangent c y 2))) (i j : Axis) :
    Integrable (pairingDensity (M.tangent c y i) (M.tangent c y j)) := by
  have h01 := (hH.1.horizontal M).1
  have h02 := (hH.2.horizontal M).1
  have hdiag (i : Axis) : Integrable (pairingDensity (M.tangent c y i) (M.tangent c y i)) := by
    simp only [show pairingDensity (M.tangent c y i) (M.tangent c y i) = 0 from
      funext (pairingDensity_self _), integrable_zero]
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact h01
  · exact h02
  · exact integrable_pairingDensity_swap h01
  · exact hdiag 1
  · exact hI
  · exact integrable_pairingDensity_swap h02
  · exact integrable_pairingDensity_swap hI
  · exact hdiag 2

/-- Finite descent on the actual slices, with the two endpoint values
identified by uniqueness of the canonical integral. -/
theorem finite_descent_of_mixedJets (J : MotionMixedJets M c O) (hO : IsOpen O)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s,0,0) ∈ O)
    (hH : ∀ y ∈ O, M.HamiltonAt c .integrable y 1 ∧ M.HamiltonAt c .integrable y 2)
    (hI : ∀ y ∈ O, Integrable (pairingDensity (M.tangent c y 1) (M.tangent c y 2)))
    (h : J.PairingLines) {a b : ℝ}
    (ha : CanonicalPairing .integrable (M.tangent c (0,0,0) 1) (M.tangent c (0,0,0) 2) a)
    (hb : CanonicalPairing .integrable (M.tangent c (1,0,0) 1) (M.tangent c (1,0,0) 2) b) :
    b = a := by
  let P := J.toPairingPatch hO (fun y hy => integrable_motion_pairings (hH y hy) (hI y hy)) h
  have h₀ := P.measured _ (hpath 0 (by simp)) 1 2
  have h₁ := P.measured _ (hpath 1 (by simp)) 1 2
  exact (hb.unique h₁).trans ((M.finite_descent P hO hpath hH).trans (h₀.unique ha))

/-- The two certified descent clauses follow from the geometric and
analytic inputs on their respective actual wait variations and motions. -/
theorem descent_of_suppliers {x : Realized c} (e : Canonical.Background x)
    (horizontal : ∀ d, Regular e d → ∀ i, i < d.length →
      ∀ p : Four, p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
      ∀ u old new, ProperAt c (waitDevelopment e d i) u old new p →
      ∀ G F : ConstrainedFamily c (waitDevelopment e d i) u old new p,
        Vertical G → SliceVariation F → ∀ b,
        CanonicalPairing .integrable G.movedTangent F.movedTangent b →
        GaugeGeneratorAlignment G ∧ MeasuredHamiltonVariation G F)
    (motion : ∀ d, Regular e d → ∀ i, i < d.length →
      ∀ p : Four, p.1 ∈ Set.uIcc (0 : ℝ) (waitTime d i) →
      ∀ u (M : Motion (waitDevelopment e d i) u p) O, IsOpen O →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (t,0,0) ∈ O) →
      (∀ y ∈ O, M.regularPair c y 1 ∧ M.regularPair c y 2) →
      M.Admissible c O →
      ∀ a b, CanonicalPairing .integrable (M.tangent c (0,0,0) 1) (M.tangent c (0,0,0) 2) a →
      CanonicalPairing .integrable (M.tangent c (1,0,0) 1) (M.tangent c (1,0,0) 2) b →
      (∀ y ∈ O, M.HamiltonAt c .integrable y 1 ∧ M.HamiltonAt c .integrable y 2) ∧
      (∀ y ∈ O, Integrable (pairingDensity (M.tangent c y 1) (M.tangent c y 2))) ∧
      ∃ J : MotionMixedJets M c O, J.PairingLines) : Descent e where
  horizontal d hd i hi p hp u old new hP G F hG hF b hb := by
    obtain ⟨ha, hv⟩ := horizontal d hd i hi p hp u old new hP G F hG hF b hb
    exact horizontal_descent_of_alignment hP hG hF ha hv hb
  finite d hd i hi p hp u M O hO hpath hr hadm a b ha hb := by
    obtain ⟨hH, hI, J, hJ⟩ := motion d hd i hi p hp u M O hO hpath hr hadm a b ha hb
    exact finite_descent_of_mixedJets J hO hpath hH hI hJ ha hb

end QG.Scalar.Integration
