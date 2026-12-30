import QG.Scalar.BlackHoles.Records.Release.ReleasedActivationComparison

/-! The native load-date propagation preserves the original regular band
and the raw exterior spectral powers on that band. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding bandProject
open QG.Canonical.BH (bandProject)
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Records

open private bandProject_idempotent centeredClip centeredClip_borel
  from QG.Scalar.BlackHoles.Records.Release.ReleasedRestoredEnergy

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

theorem releaseAdvance_preserves_regular_band (j : ℕ) (t : ℝ) (v : (B.clock.H j).E)
    (hv : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v) :
    (B.clock.join j).left.pull (bandProject B.clock.data j) (releaseAdvance B j t v) =
      releaseAdvance B j t v := by
  let d := B.clock.data
  let E := d.C.P (Icc (r j / 2) (2 * r j))
  let U := d.C.bounded (forward 1 t)
  let W := B.clock.join j
  let L := W.left.pull (bandProject d j)
  have hP : Commute d.P U :=
    QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C ⟨d.projected.2.1, d.projected.1⟩
      d.form.2.2.1 (forwardBB 1 t)
  have hEcut (S : Set ℝ) (hS : MeasurableSet S) : Commute E (d.C.P S) := by
    show E * d.C.P S = d.C.P S * E
    rw [← d.C.inter _ _ measurableSet_Icc hS, ← d.C.inter _ _ hS measurableSet_Icc, inter_comm]
  have hE : Commute E U := by
    apply QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C _ hEcut (forwardBB 1 t)
    refine ⟨?_, d.C.symm _ measurableSet_Icc⟩
    change d.C.P _ * d.C.P _ = E
    rw [← d.C.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  have hCom : Commute (bandProject d j) U := hE.mul_left hP
  have he : L * releaseAdvance B j t = releaseAdvance B j t * L := by
    apply onTotal (QG.Witness.pairTotal W)
    rintro ⟨u, a⟩
    simp only [L, releaseAdvance, mul_apply_eq_comp, Split.first, Split.second, W]
    exact congrArg (fun z => (B.clock.join j).pair z _)
      (DFunLike.congr_fun hCom.eq u)
  change (L * releaseAdvance B j t) v = _
  rw [he, mul_apply_eq_comp, hv]

/-- The two free phases are exactly the native exterior phase on the
original regular band of the joined block. -/
theorem releaseAdvance_eq_exterior_phase (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ)
    (v : (B.clock.H j).E)
    (hv : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v) :
    releaseAdvance B j t v = (releaseExteriorSpectrum B j hj).bounded (forward 1 t) v := by
  let W := B.clock.join j
  let E := bandProject B.clock.data j
  let L := W.left.pull E
  let P := (releaseExteriorSpectrum B j hj).bounded (forward 1 t)
  have he : releaseAdvance B j t * L = P * L := by
    apply onTotal (QG.Witness.pairTotal W)
    rintro ⟨u, a⟩
    have hu : E (E u) = E u := DFunLike.congr_fun (bandProject_idempotent B j) u
    have hPhase := releaseExteriorSpectrum_pair_phase B j hj t (E u) a hu
    simpa only [W, L, P, releaseAdvance, mul_apply_eq_comp, Split.first, Split.second] using
      hPhase.symm
  have h := DFunLike.congr_fun he v
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hv] at h

private theorem releaseExteriorPhase_norm (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ)
    (u : (B.clock.H j).E) :
    ‖(releaseExteriorSpectrum B j hj).bounded (forward 1 t) u‖ = ‖u‖ := by
  have hUnit : star (forward 1 t) * forward 1 t = 1 := by
    funext p
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_mul', Pi.one_apply,
      forwardWave, waveNorm, one_pow, Complex.ofReal_one]
  exact (QG.Spectral.unitaryPhase _ (forwardBB 1 t) hUnit).norm_map u

/-- The raw exterior graph output ages by the exterior phase with its
norm unchanged. This includes unbounded centered powers when they exist. -/
theorem releaseAdvance_raw_exterior_graph (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ)
    {g : ℝ → ℂ} (hg : Measurable g) {v vG : (B.clock.H j).E}
    (hv : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v)
    (hG : Graph ((releaseExteriorSpectrum B j hj).mult g) v vG) :
    let P := (releaseExteriorSpectrum B j hj).bounded (forward 1 t)
    Graph ((releaseExteriorSpectrum B j hj).mult g) (releaseAdvance B j t v) (P vG) ∧
      ‖P vG‖ = ‖vG‖ := by
  rw [releaseAdvance_eq_exterior_phase B j hj t v hv]
  exact ⟨QG.Spectral.boundedPreserves hg (forwardBB 1 t) hG,
    releaseExteriorPhase_norm B j hj t vG⟩

/-- The clipped centered exterior moment appearing in the release
estimate can be budgeted at activation on the same regular profile. -/
theorem releaseAdvance_raw_exterior_moment (R : ℝ) (hR : 0 ≤ R)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (t : ℝ) (n : ℕ) (v : (B.clock.H j).E)
    (hv : (B.clock.join j).left.pull (bandProject B.clock.data j) v = v) :
    ‖releaseUnwoundClockMoment B R j n (releaseExteriorSpectrum B j hj)
      (releaseAdvance B j t v)‖ =
      ‖releaseUnwoundClockMoment B R j n (releaseExteriorSpectrum B j hj) v‖ := by
  let D := releaseExteriorSpectrum B j hj
  let g := centeredClip (R / 50) R n
  have hBB : IsBoundedBorel g :=
    centeredClip_borel measurable_id (by positivity : 0 ≤ R / 50) R n
  have h := releaseAdvance_raw_exterior_graph B j hj t hBB.1 hv (QG.Spectral.graphBounded D hBB v)
  have hOut := h.1
  rw [D.agrees g hBB] at hOut
  have hEq := hOut.2
  change releaseUnwoundClockMoment B R j n D (releaseAdvance B j t v) =
    D.bounded (forward 1 t) (D.bounded g v) at hEq
  rw [hEq]
  exact h.2

end QG.Scalar.Records
