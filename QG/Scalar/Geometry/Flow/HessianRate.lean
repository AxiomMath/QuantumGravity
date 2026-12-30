import QG.Scalar.Geometry.Flow.ScaleLinearization
import QG.Scalar.Geometry.Flow.ScaleSlope

/-! The base-point derivative of the linearized Hamiltonian velocity. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.PhaseGradient
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {c : Constants} {B : StationaryEnergy c}

/-- On the smooth energy ball the base derivative of the linearized velocity
is one smooth energy amplitude, with the same parameter regularity in every
weighted coordinate. -/
theorem velocity_rate (G : PhaseGradient B) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set P} {n : ℕ} {y a v : P → Amp}
    (hy : ∀ p ∈ O, inBall G.radius (y p) ∧ SmoothEnergy (y p))
    (ha : ∀ p ∈ O, SmoothEnergy (a p)) (hv : ∀ p ∈ O, SmoothEnergy (v p))
    (cy : ∀ m, ContDiffOn ℝ n (coordinates m ∘ y) O)
    (ca : ∀ m, ContDiffOn ℝ n (coordinates m ∘ a) O)
    (cv : ∀ m, ContDiffOn ℝ n (coordinates m ∘ v) O) :
    ∃ b : P → Amp, (∀ p ∈ O, SmoothEnergy (b p)) ∧
      (∀ m, ContDiffOn ℝ n (coordinates m ∘ b) O) ∧
      ∀ p ∈ O, ∀ z : ℝ → Amp, z 0 = y p →
        (∀ᶠ h in 𝓝 (0 : ℝ), inBall G.radius (z h) ∧ SmoothEnergy (z h)) →
        (∀ m, HasDerivAt (coordinates m ∘ z) (coordinates m (a p)) 0) →
        ∀ m, HasDerivAt (fun h => coordinates m (vectorField (G.linearization (z h) (v p))))
          (coordinates m (b p)) 0 := by
  let q (m : ℕ) := 2 + (m + 1)
  let D (m : ℕ) : Phase → Phase →L[ℝ] Phase := fderiv ℝ (G.gradScale (m + 1))
  let L : Phase →L[ℝ] Phase := scaleHamiltonian ∘L (scaleBase ∘L scaleBase)
  let rate (m : ℕ) (p : P) : Phase :=
    L (fderiv ℝ (D m) (coordinates (q m) (y p)) (coordinates (q m) (a p)) (coordinates (q m) (v p)))
  have hD (m : ℕ) : AnalyticOnNhd ℝ (D m) ((scaleDrop (m + 1)) ⁻¹' Metric.ball 0 G.radius) :=
    fun x hx => (G.gradScale_analyticAt (m + 1) hx).fderiv
  have hmap (m : ℕ) : MapsTo (coordinates (q m) ∘ y) O
      ((scaleDrop (m + 1)) ⁻¹' Metric.ball 0 G.radius) := by
    intro p hp
    change scaleDrop (m + 1) (coordinates (2 + (m + 1)) (y p)) ∈ Metric.ball (0 : Phase) G.radius
    rw [scaleDrop_coordinates (m + 1) (hy p hp).2]
    exact G.coordinates_mem (hy p hp).1
  have hrate (m : ℕ) : ContDiffOn ℝ n (rate m) O := by
    have hA : AnalyticOnNhd ℝ (fderiv ℝ (D m)) ((scaleDrop (m + 1)) ⁻¹' Metric.ball 0 G.radius) :=
      fun x hx => (hD m x hx).fderiv
    have hc := hA.contDiffOn_of_completeSpace.comp (cy (q m)) (hmap m)
    exact L.contDiff.comp_contDiffOn ((hc.clm_apply (ca (q m))).clm_apply (cv (q m)))
  have hcoord (m : ℕ) {x w : Amp} (hb : inBall G.radius x) (hx : SmoothEnergy x)
      (hw : SmoothEnergy w) :
      coordinates m (vectorField (G.linearization x w)) =
        L (D m (coordinates (q m) x) (coordinates (q m) w)) := by
    let u := G.linearization x w
    have hu := G.linearization_smoothEnergy hb hx hw
    rw [coordinates_vectorField (hu (m + 1))]
    change scaleHamiltonian (coordinates (m + 1) u) =
      scaleHamiltonian (scaleBase (scaleBase
        (fderiv ℝ (G.gradScale (m + 1)) (coordinates (q m) x) (coordinates (q m) w))))
    rw [← G.linearization_coordinates_succ (m + 1) hb hx hw]
    rw [Nat.add_comm 2 (m + 1), ← coordinates_lower (hu ((m + 1) + 2)),
      ← coordinates_lower (hu ((m + 1) + 1))]
  have hpath (p : P) (hp : p ∈ O) (z : ℝ → Amp) (hz0 : z 0 = y p)
      (hz : ∀ᶠ h in 𝓝 (0 : ℝ), inBall G.radius (z h) ∧ SmoothEnergy (z h))
      (hd : ∀ m, HasDerivAt (coordinates m ∘ z) (coordinates m (a p)) 0) (m : ℕ) :
      HasDerivAt (fun h => coordinates m (vectorField (G.linearization (z h) (v p)))) (rate m p) 0 := by
    have hA := hD m (coordinates (q m) (y p)) (hmap m hp)
    have hDz := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd (q m)) (by
      rw [Function.comp_apply, hz0])
    let K := L ∘L ContinuousLinearMap.apply ℝ Phase (coordinates (q m) (v p))
    have hK := K.hasFDerivAt.comp_hasDerivAt 0 hDz
    change HasDerivAt (fun h => L (D m (coordinates (q m) (z h)) (coordinates (q m) (v p))))
      (rate m p) 0 at hK
    apply hK.congr_of_eventuallyEq
    filter_upwards [hz] with h hh
    exact hcoord m hh.1 hh.2 (hv p hp)
  have hreal (p : P) : ∃ b : Amp, p ∈ O → SmoothEnergy b ∧ ∀ m, coordinates m b = rate m p := by
    by_cases hp : p ∈ O
    · let z (h : ℝ) := y p + h • a p
      have hzS (h : ℝ) : SmoothEnergy (z h) :=
        fun m => x_add ((hy p hp).2 m) (x_smul h (ha p hp m))
      have hz : ∀ᶠ h in 𝓝 (0 : ℝ), inBall G.radius (z h) ∧ SmoothEnergy (z h) :=
        (energy_ray_ball (hy p hp).1 (ha p hp 2)).mono fun h hh => ⟨hh, hzS h⟩
      have hzD (m : ℕ) : HasDerivAt (coordinates m ∘ z) (coordinates m (a p)) 0 := by
        have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates m (a p))).const_add (coordinates m (y p))
        apply (by simpa only [one_smul] using hline :
          HasDerivAt (fun h : ℝ => coordinates m (y p) + h • coordinates m (a p)) (coordinates m (a p)) 0).congr_of_eventuallyEq
        exact Eventually.of_forall fun h => by
          simp only [Function.comp_apply, z, coordinates_add ((hy p hp).2 m) (x_smul h (ha p hp m)),
            coordinates_smul h (ha p hp m)]
      have hvel : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (vectorField (G.linearization (z h) (v p))) := by
        filter_upwards [hz] with h hh
        have hs := G.linearization_smoothEnergy hh.1 hh.2 (hv p hp)
        exact fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hs (m + 1))).1)).1
      obtain ⟨b, hb⟩ := smooth_derivative hvel (hpath p hp z (by simp [z]) hz hzD)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun hh => (hp hh).elim⟩
  choose b hb using hreal
  refine ⟨b, fun p hp => (hb p hp).1, fun m => (hrate m).congr (fun p hp => (hb p hp).2 m), ?_⟩
  intro p hp z hz0 hz hd m
  rw [(hb p hp).2 m]
  exact hpath p hp z hz0 hz hd m

end QG.Scalar.Geometry.Dirichlet.PhaseGradient
