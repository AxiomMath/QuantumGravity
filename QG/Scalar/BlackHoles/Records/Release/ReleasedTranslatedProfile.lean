import QG.Scalar.BlackHoles.Records.Release.ReleasedRestoredEnergy
import QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
import QG.Canonical.BlackHoles.ClockChart

/-! The original positive comparison row advances in its native position
coordinate, with the same two phases as the stopped occupation chart. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre bandProject blockVector
open QG.Canonical.BH QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open private lineFibre_pull_left from QG.Scalar.BlackHoles.Records.Release.ReleasedLowMass
open private lineFibre_right_position from QG.Scalar.BlackHoles.Records.Release.ReleasedShiftTail
open private releaseClockJoint_bounded from QG.Scalar.BlackHoles.Records.Release.ReleasedRestoredEnergy
open private forward_star from QG.Oscillator.Dynamics

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

private theorem lineFibre_momentum_shift (j : ℕ) (s : ℝ)
    {v : (B.clock.H j).E} {y : ℝ → x.H.E} (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j ((B.clock.join j).right.pull (B.clock.line.P.bounded (forward 1 s)) v)
      (fun q => y (q - s)) := by
  let L := B.clock.line
  let W := B.clock.join j
  let P := L.P.bounded (forward 1 s)
  have hPres : MeasurePreserving (fun q : ℝ => q - s) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-s)
  refine ⟨hy.1.comp_measurePreserving hPres, ?_⟩
  intro u a
  have hAdj : (W.right.pull P).adjoint = W.right.pull (L.P.bounded (forward 1 (-s))) := by
    rw [← QG.Witness.pullAdjoint W.right.toOperation P]
    change W.right.pull (L.P.bounded (forward 1 s)).adjoint = _
    rw [boundedAdj L.P (forwardBB 1 s), forward_star]
  change ⟪W.pair u a, W.right.pull P v⟫_ℂ = _
  rw [← adjoint_inner_left, hAdj, W.second, hy.2]
  calc
    _ = ∫ q, conj (L.Y a (q - -s)) * ⟪u, y q⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [L.momentum (-s) a] with q hq
      rw [hq]
    _ = ∫ q, conj (L.Y a q) * ⟪u, y (q - s)⟫_ℂ := by
      have hs := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun q => conj (L.Y a q) * ⟪u, y (q - s)⟫_ℂ) s
      simpa only [sub_neg_eq_add, add_sub_cancel_right] using hs

/-- The native positive clock part of the actual occupied letter at
activation. It still lies on the original joined dyad. -/
def releaseActivationRow (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (v : Letters.E) : (B.clock.H j).E :=
  IdleLaw.originalProjection B j (blockVector B.clock j
    (IdleLaw.actualAt A i h (startTime B R) v))

/-- Advance the original joined row by the same phases as the physical
stopped comparison, before mounting that row in the readout chart. -/
def releaseAdvance (j : ℕ) (t : ℝ) : Op (B.clock.H j) :=
  (B.clock.join j).right.pull (B.clock.line.P.bounded (forward 1 (clockSpeed B.clock.s j * t))) *
    (B.clock.join j).left.pull (B.clock.data.C.bounded (forward 1 t))

private def releaseAdvancePhase (j : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  forward 1 t p.1 * forward 1 (clockSpeed B.clock.s j * t) p.2

private theorem releaseAdvancePhase_norm (j : ℕ) (t : ℝ) (p : ℝ × ℝ) :
    ‖releaseAdvancePhase B j t p‖ = 1 := by
  simp only [releaseAdvancePhase, norm_mul, forwardWave, waveNorm, one_mul]

private theorem releaseAdvancePhase_borel (j : ℕ) (t : ℝ) :
    IsBoundedBorel (releaseAdvancePhase B j t) :=
  ⟨((forwardBB 1 t).1.comp measurable_fst).mul
    ((forwardBB 1 (clockSpeed B.clock.s j * t)).1.comp measurable_snd),
    1, fun p => (releaseAdvancePhase_norm B j t p).le⟩

private theorem releaseAdvance_bounded (j : ℕ) (t : ℝ) :
    releaseAdvance B j t = (releaseClockJointSpectrum B j).bounded (releaseAdvancePhase B j t) := by
  change releaseAdvance B j t = (releaseClockJointSpectrum B j).bounded
    (fun p => forward 1 t p.1 * forward 1 (clockSpeed B.clock.s j * t) p.2)
  rw [releaseClockJoint_bounded B j
    (forwardBB 1 t) (forwardBB 1 (clockSpeed B.clock.s j * t))]
  apply onTotal (QG.Witness.pairTotal (B.clock.join j))
  rintro ⟨u, a⟩
  simp only [releaseAdvance, mul_apply_eq_comp, Split.first, Split.second]

/-- Free dating preserves every fixed power graph of native right
momentum, including the norm of its output. This applies before the
physical stopped row is mounted in the apparatus. -/
theorem releaseAdvance_right_momentum (j : ℕ) (t : ℝ) (n : ℕ)
    {v vN : (B.clock.H j).E}
    (h : Graph ((releaseRightMomentumSpectrum B j).mult (fun p : ℝ => (p : ℂ) ^ n)) v vN) :
    Graph ((releaseRightMomentumSpectrum B j).mult (fun p : ℝ => (p : ℂ) ^ n))
      (releaseAdvance B j t v) (releaseAdvance B j t vN) ∧
    ‖releaseAdvance B j t vN‖ = ‖vN‖ := by
  let S := releaseClockJointSpectrum B j
  let φ := releaseAdvancePhase B j t
  have hf : Measurable (fun p : ℝ => (p : ℂ) ^ n) := by fun_prop
  have hφ := releaseAdvancePhase_borel B j t
  rw [releaseAdvance_bounded B j t]
  constructor
  · change Graph ((marginal S measurable_snd).spectral.mult _) (S.bounded φ v) (S.bounded φ vN)
    apply (marginalGraph S measurable_snd hf _ _).mpr
    exact QG.Spectral.boundedPreserves (hf.comp measurable_snd) hφ
      ((marginalGraph S measurable_snd hf _ _).mp h)
  · have hUnit : star φ * φ = 1 := by
      funext p
      simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_mul', Pi.one_apply,
        show ‖φ p‖ = 1 from releaseAdvancePhase_norm B j t p, one_pow, Complex.ofReal_one]
    exact (QG.Spectral.unitaryPhase S hφ hUnit).norm_map vN

/-- On an active dyad this is exactly the row mounted by the canonical
stopped comparison at the load date. -/
theorem release_load_translated_eq (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : active R j) (v : Letters.E) :
    IdleLaw.translated A i h j (loadTime R) v = f.binding.symm (f.placement.symm
      (B.clock.put j (releaseAdvance B j (loadTime R - startTime B R)
        (releaseActivationRow B A i R h j v)))) := by
  rw [IdleLaw.translated, ite_eq_left hj]
  rfl

/-- The bare activation row is the unloaded physical pulse itself at the
activation date, with the original positive and regular test applied. -/
theorem releaseActivationRow_bare_eq (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) :
    releaseActivationRow B A i R h j (ket 0) =
      IdleLaw.originalProjection B j (blockVector B.clock j
        (actual B.pair w i R (startTime B R))) := by
  unfold releaseActivationRow QG.Canonical.BH.IdleLaw.actualAt
  rw [(A.cols i R h).atTime_bare]

/-- The exact whole-line profile on a joined clock after the two free
phases. The clock displacement is the native speed times elapsed time. -/
theorem releaseAdvance_lineFibre (j : ℕ) (t : ℝ) {v : (B.clock.H j).E}
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j (releaseAdvance B j t v)
      (fun q => B.clock.data.C.bounded (forward 1 t) (y (q - clockSpeed B.clock.s j * t))) :=
  lineFibre_momentum_shift B j (clockSpeed B.clock.s j * t)
    (lineFibre_pull_left B j hy (B.clock.data.C.bounded (forward 1 t)))

/-- Read the literal original positive row at activation for any of the
three physical letters. Both cuts remain in the profile before dating. -/
theorem releaseActivationRow_lineFibre (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (k : Fin 3) :
    ∃ y : ℝ → x.H.E,
      LineFibre B.clock j (blockVector B.clock j
        (IdleLaw.actualAt A i h (startTime B R) (ket k))) y ∧
      LineFibre B.clock j (releaseActivationRow B A i R h j (ket k))
        ((Ioi (3 * Δ B.clock.s j)).indicator fun q => bandProject B.clock.data j (y q)) := by
  obtain ⟨y, hy, _⟩ := (B.Y.actualLaw (startTime B R)
    (IdleLaw.actualAt A i h (startTime B R) (ket k))).2.2.2 j hj
  exact ⟨y, hy, lineFibre_right_position j (lineFibre_pull_left B j hy _) measurableSet_Ioi⟩

/-- The bare and both axial stopped letters have the same exact clock
translation rule. The input profiles are allowed to differ by letter. -/
theorem release_load_translated_lineFibre (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (hj : B.clock.s.floor ≤ j) (k : Fin 3) :
    let t := loadTime R - startTime B R
    ∃ y : ℝ → x.H.E,
      LineFibre B.clock j (blockVector B.clock j
        (IdleLaw.actualAt A i h (startTime B R) (ket k))) y ∧
      LineFibre B.clock j (releaseAdvance B j t (releaseActivationRow B A i R h j (ket k)))
        (fun q => B.clock.data.C.bounded (forward 1 t)
          ((Ioi (3 * Δ B.clock.s j)).indicator (fun u => bandProject B.clock.data j (y u))
            (q - clockSpeed B.clock.s j * t))) := by
  intro t
  obtain ⟨y, hy, hyCut⟩ := releaseActivationRow_lineFibre B A i R h j hj k
  exact ⟨y, hy, releaseAdvance_lineFibre B j t hyCut⟩

end QG.Scalar.Records
