import QG.Boson.Ordinary
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed
import QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed

/-! Strong convergence of a fixed-scale physical flight on the prescribed seed box. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Witness QG.Scalar.Measurements.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open private entranceSeedPlane entranceSeedParameters entranceSeedParameters_continuous
  from QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed
open private flightUnitary from QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

private theorem seedSequence_scaled {l : ℝ} (hl : 0 < l) (r : ℝ)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (h : Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp g))) :
    L2Limit atTop (fun n => r • dilate l (f n)) (r • dilate l g) := by
  have hD (n : ℕ) := dilate_valid hl (hf n)
  have hG := dilate_valid hl hg
  refine ⟨amplitude_smul (r : ℂ) hG,
    Eventually.of_forall fun n => amplitude_smul (r : ℂ) (hD n), ?_⟩
  have hNorm (n : ℕ) :
      normAmp (r • dilate l (f n) - r • dilate l g) =
        ‖(r : ℂ)‖ * normAmp (f n - g) := by
    have hSub : dilate l (f n) - dilate l g = dilate l (f n - g) := by
      funext k j
      simp only [dilate, Pi.sub_apply, mul_sub]
    have hA := amplitude_sub (hD n) hG
    rw [← smul_sub]
    change normAmp ((r : ℂ) • (dilate l (f n) - dilate l g)) = _
    rw [← ampLp_norm (amplitude_smul (r : ℂ) hA), ampLp_smul _ hA, norm_smul, ampLp_norm hA,
      hSub, normAmp, normAmp, dilate_pair hl]
  simpa only [hNorm, mul_zero] using ((ampLp_tendsto hf hg).mp h).const_mul ‖(r : ℂ)‖

/-- At fixed positive scale the physical flight pull converges strongly when the seed parameter,
flight date and valid comoving amplitude converge. -/
theorem flight_seed_sequence {c : Constants} {x : Realized c} (w : Field x)
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}
    (B : SeedBox e hχ b τ p) {l : ℝ} (hl : 0 < l)
    {θ : ℕ → ↥(Metric.closedBall p B.r)} {β : ↥(Metric.closedBall p B.r)}
    (hθ : Tendsto θ atTop (𝓝 β)) {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s))
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (h : Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp g))) (v : x.H.E) :
    Tendsto (fun n => (QG.Scalar.Laboratory.faceFlight w (B.z (θ n).val) l (t n)).pull
      (unitaryOp (w.W (dilate l (f n)))) v) atTop
      (𝓝 ((QG.Scalar.Laboratory.faceFlight w (B.z β.val) l s).pull (unitaryOp (w.W (dilate l g))) v)) := by
  let A : Label →ₗ[ℝ] RealFrameAmbient :=
    { toFun z := ampLp (amplitude c.hbar z)
      map_add' z y := by
        rw [amplitude_add_label, ampLp_add (amplitude_valid c.quantum z) (amplitude_valid c.quantum y)]
      map_smul' r z := by
        rw [RingHom.id_apply, amplitude_smul_label]
        exact ampLp_smul (r : ℂ) (amplitude_valid c.quantum z) }
  let seedPlane := A.comp (entranceSeedPlane χ)
  have hSeed : Continuous (fun q : Param => ampLp (amplitude c.hbar (seedLabel c χ q))) := by
    change Continuous (seedPlane ∘ entranceSeedParameters c)
    exact seedPlane.continuous_of_finiteDimensional.comp (entranceSeedParameters_continuous c)
  have hLabel (q : ↥(Metric.closedBall p B.r)) : B.z q.val = seedLabel c χ q.val :=
    B.label q.val (B.covers q.property)
  let a (n : ℕ) := amplitude c.hbar (B.z (θ n).val)
  let a₀ := amplitude c.hbar (B.z β.val)
  have hA : Tendsto (fun n => ampLp (a n)) atTop (𝓝 (ampLp a₀)) := by
    simp only [a, a₀, hLabel]
    exact (hSeed.tendsto β.val).comp ((continuous_subtype_val.tendsto β).comp hθ)
  have hEntrance (u : x.H.E) :
      Tendsto (fun n => entrance w (B.z (θ n).val) l u) atTop
        (𝓝 (entrance w (B.z β.val) l u)) :=
    w.strong _ _ (seedSequence_scaled hl l
      (fun n => amplitude_valid c.quantum (B.z (θ n).val))
      (amplitude_valid c.quantum (B.z β.val)) hA) (x.J (x.F.scaling l u))
  let V (n : ℕ) := flightUnitary w (B.z (θ n).val) l (t n)
  let V₀ := flightUnitary w (B.z β.val) l s
  have hV (u : x.H.E) : Tendsto (fun n => V n u) atTop (𝓝 (V₀ u)) := by
    have hWait (y : x.H.E) : Tendsto (fun n => x.wait (l * t n) y) atTop (𝓝 (x.wait (l*s) y)) :=
      ((marked_wait_strong x y).tendsto (l*s)).comp (ht.const_mul l)
    change Tendsto (fun n => x.wait (l * t n) (entrance w (B.z (θ n).val) l u)) atTop
      (𝓝 (x.wait (l*s) (entrance w (B.z β.val) l u)))
    exact unitary_tendsto_apply hWait (hEntrance u)
  have hProbe (u : x.H.E) :
      Tendsto (fun n => w.W (dilate l (f n)) u) atTop (𝓝 (w.W (dilate l g) u)) := by
    simpa only [one_smul] using w.strong _ _ (seedSequence_scaled hl 1 hf hg h) u
  simp only [QG.Scalar.Laboratory.faceFlight, rotationPull]
  exact unitary_tendsto_apply (tendsto_unitary_symm_apply hV) (unitary_tendsto_apply hProbe (hV v))

end QG.Scalar.Fields
