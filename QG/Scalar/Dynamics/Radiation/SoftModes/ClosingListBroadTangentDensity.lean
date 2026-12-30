import QG.Boson.Cyclic
import QG.Boson.LabelBounds
import QG.Boson.Ordinary
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! Extension of tangent covariance and strong convergence from weighted labels. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Covariance on labels with every weight extends to the full amplitude space. -/
theorem broad_tangent_density {H : Hilbert} (S : Sectors H)
    (T : amplitudeSpace ≃L[ℝ] amplitudeSpace) (V : Unitary H H)
    (h : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      T (amplitudePoint hf) = amplitudePoint hg →
      ∀ v, S.displacement g (V v) = V (S.displacement f v))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : T (amplitudePoint hf) = amplitudePoint hg) (v : H.E) :
    S.displacement g (V v) = V (S.displacement f v) := by
  obtain ⟨z, hz⟩ := label_approx (h := 1) zero_lt_one hf
  let hZ (n : ℕ) := amplitude_valid (h := 1) zero_lt_one (z n)
  have hInput : Tendsto (fun n => amplitudePoint (hZ n)) atTop (𝓝 (amplitudePoint hf)) :=
    tendsto_subtype_rng.mpr hz
  choose b hb hTb using fun n => point_repr (T (amplitudePoint (hZ n)))
  have hImage : Tendsto (fun n => T (amplitudePoint (hZ n))) atTop (𝓝 (T (amplitudePoint hf))) :=
    T.continuous.continuousAt.tendsto.comp hInput
  rw [he] at hImage
  have hOutput : Tendsto (fun n => ampLp (b n)) atTop (𝓝 (ampLp g)) :=
    (tendsto_subtype_rng.mp hImage).congr (fun n =>
      congrArg (fun p : amplitudeSpace => (p : RealFrameAmbient)) (hTb n).symm)
  have hLeft := S.displacement_tendsto hb hg hOutput (V v)
  have hRight : Tendsto (fun n => V (S.displacement (amplitude 1 (z n)) v)) atTop
      (𝓝 (V (S.displacement f v))) :=
    V.continuous.continuousAt.tendsto.comp (S.displacement_tendsto hZ hf hz v)
  refine tendsto_nhds_unique hLeft (hRight.congr (fun n => ?_))
  exact (h (hZ n) (hb n) (fun m => weighted_amplitude_valid m zero_lt_one (z n))
    (hTb n).symm v).symm

/-- An eventual uniform bound on the inverse maps extends strong
convergence from the weighted labels to every amplitude. -/
theorem broad_tangent_limit {T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hT : ∀ᶠ n in atTop, ‖(T n).symm.toContinuousLinearMap‖ ≤ 2)
    (h : ∀ {f : Amp} (hf : Amplitude f), (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Tendsto (fun n => (T n).symm (amplitudePoint hf)) atTop (𝓝 (amplitudePoint hf)))
    (v : amplitudeSpace) : Tendsto (fun n => (T n).symm v) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf, he⟩ := point_repr v
  obtain ⟨z, hz⟩ := label_dense (h := 1) zero_lt_one hf (show 0 < ε / 6 by positivity)
  let hzValid := amplitude_valid (h := 1) zero_lt_one z
  let w := amplitudePoint hzValid
  have hApprox : ‖w - v‖ < ε / 6 := by
    rw [← he]
    change ‖ampLp (amplitude 1 z) - ampLp f‖ < _
    rwa [← ampLp_sub hzValid hf, ampLp_norm (amplitude_sub hzValid hf)]
  have hClose := Metric.tendsto_nhds.mp
    (h hzValid (fun m => weighted_amplitude_valid m zero_lt_one z)) (ε / 2) (by positivity)
  filter_upwards [hT, hClose] with n hn hNear
  rw [dist_eq_norm] at hNear ⊢
  let A := (T n).symm.toContinuousLinearMap
  change ‖A w - w‖ < _ at hNear
  change ‖A v - v‖ < _
  have hEq : A v - v = A (v - w) + (A w - w) + (w - v) := by
    rw [map_sub]
    abel
  have hNorm : ‖A (v - w)‖ ≤ 2 * ‖v - w‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  calc
    ‖A v - v‖ ≤ ‖A (v - w)‖ + ‖A w - w‖ + ‖w - v‖ := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * ‖v - w‖ + ‖A w - w‖ + ‖w - v‖ :=
      add_le_add (add_le_add hNorm le_rfl) le_rfl
    _ < ε := by
      rw [norm_sub_rev v w]
      calc
        _ < 2 * (ε / 6) + ε / 2 + ε / 6 :=
          add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hApprox (by norm_num)) hNear) hApprox
        _ = ε := by ring

end QG.Scalar.Dynamics.Radiation
