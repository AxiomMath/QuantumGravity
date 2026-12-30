import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressionDefect

/-! The bounded Duhamel formula on the projected reduced Einstein–scalar
flow, with the spatial gradient constraint retained. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- The forcing of the flat reconstructed wave, on the same compressed
trajectory. The flat spatial term is applied to the actual rates. -/
def cylinderCompressedWaveForcing {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) : CylinderL2 :=
  cylinderCompressedField P M s n Q a u (.inr (0, j)) -
    ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ, j)))

/-- Separating the time compression defect leaves the projected
divergence and the first-order products of the divided equation. -/
theorem cylinderCompressedWaveForcing_eq_divergence {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (hs : 0 < s) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let V (b : Index) := cylinderCut n (u (.inr (b, j)))
    let F (i : Axis) (b : Index) := coefficientTail P s A (.inl (i, b))
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    cylinderCompressedWaveForcing P M s n Q a u j =
      (∑ i : Axis, ∑ b : Index,
        (cylinderCutDerivative Q n i (cylinderConvolution
          (normalizedCylinderCoefficient s (F i b)) (V b)) -
        cylinderCut n (cylinderConvolution
          (normalizedCylinderCoefficientDerivative s hs Q i (F i b)) (V b)))) +
      cylinderCut n (accelerationToCylinder s (∑ k : ReducedRate, ∑ l : ReducedRate,
        applyCoefficient P s A (.inr (j, k, l))
          (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) +
      (cylinderCompressedField P M s n Q a u (.inr (0, j)) - cylinderCut n f) := by
  dsimp only
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  let A := cylinderCompressedField P M s n Q a u (.inr (0,j))
  let L := ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
  have he := cylinderCut_reducedAcceleration_eq_divergence P s n hs Q a u j
  calc
    _ = (cylinderCut n f - L) + (A - cylinderCut n f) := by
      change A - L = _
      abel
    _ = _ := by
      refine (congrArg (fun g : CylinderL2 => (g - L) + (A - cylinderCut n f)) he).trans ?_
      dsimp only at ⊢
      unfold L A f
      abel

/-- The divided wave formula holds on a closed signed subinterval of the
compressed trajectory with the compatible original spatial rates. -/
theorem cylinderCompressedValue_eq_duhamel {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q t : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (j : ReducedComponent) (z₀ : CylinderL2)
    (v₀ : ReducedRate → CylinderL2)
    (hproj : cylinderCut n (u t (.inl j)) = u t (.inl j))
    (h₀ : u 0 (.inl j) = 0) (hv₀ : u 0 (.inr (0, j)) = cylinderCut n (v₀ (0,j)))
    (hgrad₀ : ∀ i : Axis,
      cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n z₀))
    (htraj : ∀ x ∈ uIcc 0 t,
      P.Fits s (configurationSources s n a (u x)) ∧
      M.Fits s (configurationSources s n a (u x)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u x))‖ < 1 ∧
      (∀ k, HasDerivAt (fun y => u y (.inl k)) (u x (.inr (0,k))) x) ∧
      (∀ k i, u x (.inr (i.succ,k)) = cylinderCut n (v₀ (i.succ,k)) +
        cylinderCutDerivative Q n i (u x (.inl k))) ∧
      (∀ k, HasDerivAt (fun y => u y (.inr (0,k)))
        (cylinderCompressedField P M s n Q a (u x) (.inr (0,k))) x)) :
    cylinderCut n z₀ + u t (.inl j) =
      cylinderCutWaveCos Q n t (cylinderCut n z₀) +
      cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))) +
      ∫ x in 0..t, cylinderCutWaveSine Q n (t-x)
        (cylinderCompressedWaveForcing P M s n Q a (u x) j) := by
  let z (x : ℝ) := cylinderCut n z₀ + u x (.inl j)
  let v (x : ℝ) := u x (.inr (0,j))
  let F (x : ℝ) := cylinderCompressedWaveForcing P M s n Q a (u x) j
  have hz (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt z (v x) x :=
    ((htraj x hx).2.2.2.1 j).const_add _
  have hg (x : ℝ) (hx : x ∈ uIcc 0 t) (i : Axis) :
      u x (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z x) := by
    rw [(htraj x hx).2.2.2.2.1 j i, hgrad₀]
    exact ((cylinderCutDerivative Q n i).map_add _ _).symm
  have hv (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (z x) + F x) x := by
    refine ((htraj x hx).2.2.2.2.2 j).congr_deriv ?_
    change _ = _ + (cylinderCompressedField P M s n Q a (u x) (.inr (0,j)) - _)
    rw [show (∑ i : Axis, cylinderCutDerivative Q n i (u x (.inr (i.succ,j)))) =
      (∑ i : Axis, cylinderCutDerivative Q n i (cylinderCutDerivative Q n i (z x))) from
      Finset.sum_congr rfl fun i _ => congrArg (cylinderCutDerivative Q n i) (hg x hx i),
      sum_cylinderCutDerivative_sq]
    abel
  have hc (x : ℝ) (hx : x ∈ uIcc 0 t) : ContinuousWithinAt u (uIcc 0 t) x := by
    apply continuousWithinAt_pi.mpr
    intro k
    rcases k with k | ⟨b,k⟩
    · exact ((htraj x hx).2.2.2.1 k).continuousAt.continuousWithinAt
    · induction b using Fin.cases with
      | zero => exact ((htraj x hx).2.2.2.2.2 k).continuousAt.continuousWithinAt
      | succ i =>
        apply ContinuousWithinAt.congr
          (f := fun y => cylinderCut n (v₀ (i.succ,k)) +
            cylinderCutDerivative Q n i (u y (.inl k)))
        · exact (continuousAt_const.add ((cylinderCutDerivative Q n i).continuous.continuousAt.comp
            ((htraj x hx).2.2.2.1 k).continuousAt)).continuousWithinAt
        · exact fun y hy => (htraj y hy).2.2.2.2.1 k i
        · exact (htraj x hx).2.2.2.2.1 k i
  have hF : ContinuousOn F (uIcc 0 t) := by
    intro x hx
    have h := htraj x hx
    have hfield := (contDiffAt_cylinderCompressedField P M s n Q a h.1 h.2.1 h.2.2.1).continuousAt.comp_continuousWithinAt (hc x hx)
    have hsum : ContinuousOn
        (fun y => ∑ i : Axis, cylinderCutDerivative Q n i (u y (.inr (i.succ,j)))) (uIcc 0 t) :=
      continuousOn_finsetSum _ fun i _ y hy =>
        (cylinderCutDerivative Q n i).continuous.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_pi.mp (hc y hy) (.inr (i.succ,j)))
    exact (continuousWithinAt_pi.mp hfield (.inr (0,j))).sub (hsum x hx)
  have hp : cylinderCut n (z t) = z t := by simp [z, map_add, cylinderCut_idem, hproj]
  simpa only [z, v, F, h₀, hv₀, add_zero] using cylinderCutValue_eq_duhamel Q n t z v F hp hz hv hF

/-- The local compressed flow itself supplies the Duhamel trajectory
for compatible projected data and all times of either sign in its local
existence interval. -/
theorem exists_cylinderCompressed_duhamel {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    (ha : P.Fits s a) (hm : M.Fits s a) (hM : ‖cylinderMassSource M s a‖ < 1)
    (hgrad₀ : ∀ (i : Axis) (j : ReducedComponent),
      cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) :
    ∃ T > 0, ∃ u : ℝ → CylinderReducedState,
      (∀ j, u 0 (.inl j) = 0) ∧ (∀ k, u 0 (.inr k) = cylinderCut n (v₀ k)) ∧
      ∀ t ∈ Ioo (-T) T, ∀ j,
        HasDerivAt (fun x => u x (.inl j)) (u t (.inr (0,j))) t ∧
        HasDerivAt (fun x => u x (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u t) (.inr (0,j))) t ∧
        cylinderCut n (z₀ j) + u t (.inl j) =
          cylinderCutWaveCos Q n t (cylinderCut n (z₀ j)) +
          cylinderCutWaveSine Q n t (cylinderCut n (v₀ (0,j))) +
          ∫ x in 0..t, cylinderCutWaveSine Q n (t-x)
            (cylinderCompressedWaveForcing P M s n Q a (u x) j) := by
  obtain ⟨T, hT, u, hz, hv, ht⟩ := cylinderCompressed_local_flow P M s n Q a v₀ ha hm hM
  have htraj (x : ℝ) (hx : x ∈ Ioo (-T) T) :=
    (ht x hx).2.2.2.2.2.2.1
  refine ⟨T, hT, u, hz, hv, fun t ht' j => ⟨(ht t ht').2.2.2.2.1 j, htraj t ht' j, ?_⟩⟩
  apply cylinderCompressedValue_eq_duhamel P M s n Q t a u j (z₀ j) v₀
    ((ht t ht').2.2.2.1 _) (hz j) (hv (0,j)) (fun i => hgrad₀ i j)
  have hsub : uIcc 0 t ⊆ Ioo (-T) T :=
    ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hT, hT⟩ ht'
  intro x hx
  obtain ⟨p, m, q, _, du, g, dv, _⟩ := ht x (hsub hx)
  exact ⟨p, m, q, du, g, dv⟩

end QG.Scalar.Geometry.AuxiliaryPrice
