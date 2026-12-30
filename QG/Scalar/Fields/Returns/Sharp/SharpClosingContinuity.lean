import QG.Scalar.Fields.Returns.Sharp.SharpClosingReturns
import QG.Boson.Cylinder
import QG.Scalar.Fields.Operators.Continuity

/-! Strong continuity of the exact two-kick exit as its duration varies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

theorem annular_freeFlight_continuous {f : Amp} (hf : Annular f) :
    Continuous fun s : ℝ => ampLp (freeFlight s f) := by
  obtain ⟨r, R, hr, hR, hzero⟩ := hf.2.2
  have hR₀ : 0 ≤ R := hr.le.trans hR.le
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hv (s : ℝ) : Amplitude (freeFlight s f) := freeFlight_valid s hf.1
  have hnorm (s : ℝ) : dist (ampLp (freeFlight s f)) (ampLp (freeFlight t f)) ≤
      (|s-t| * R) * ‖ampLp f‖ := by
    rw [dist_eq_norm, ← ampLp_sub (hv s) (hv t)]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hsub := (packFrame_memLp _ (amplitude_sub (hv s) (hv t))).coeFn_toLp
    have hbase := (packFrame_memLp _ hf.1).coeFn_toLp
    have hexpand {g : Amp} (hg : Amplitude g) : ampLp g = (packFrame_memLp g hg).toLp (packFrame g) := by
      rw [ampLp, dite_eq_left hg]
    simp only [hexpand (amplitude_sub (hv s) (hv t)), hexpand hf.1]
    filter_upwards [hsub, hbase] with k hk hbase
    rw [hk,hbase]
    have he : packFrame (freeFlight s f - freeFlight t f) k =
      (wave (-s) ‖k‖ - wave (-t) ‖k‖) • packFrame f k := by
      ext i
      change freeFlight s f k i - freeFlight t f k i =
        (wave (-s) ‖k‖ - wave (-t) ‖k‖) * f k i
      have hneg (u : ℝ) : wave (-u) ‖k‖ = Complex.exp (-Complex.I * (u*‖k‖ : ℝ)) := by
        unfold wave
        congr 1
        push_cast
        ring
      simp only [freeFlight, hneg, sub_mul]
    rw [he, norm_smul]
    by_cases hRk : ‖k‖ ≤ R
    · have hh := wave_sub_bound ‖k‖ (-s) (-t)
      have hphase : ‖wave (-s) ‖k‖ - wave (-t) ‖k‖‖ ≤ |s-t| * R := calc
        _ = ‖wave ‖k‖ (-s) - wave ‖k‖ (-t)‖ := by
          congr 2 <;> unfold wave <;> congr 1 <;> push_cast <;> ring
        _ ≤ _ := hh.trans (by
          rw [abs_of_nonneg (norm_nonneg k), neg_sub_neg, abs_sub_comm, mul_comm ‖k‖]
          exact mul_le_mul_of_nonneg_left hRk (abs_nonneg _))
      exact mul_le_mul_of_nonneg_right hphase (norm_nonneg _)
    · have hz : packFrame f k = 0 := by
        unfold packFrame
        rw [hzero k (fun h => hRk h.2)]
        rfl
      simp [hz]
  refine squeeze_zero (fun _ => dist_nonneg) hnorm ?_
  have hc : Continuous (fun s : ℝ => |s-t|) := (continuous_id.sub continuous_const).abs
  have hlim := (hc.continuousAt (x := t)).tendsto
  simpa only [sub_self, abs_zero, zero_mul] using (hlim.mul_const R).mul_const ‖ampLp f‖

private theorem field_continuous_of_ampLp {c : Constants} {x : Realized c}
    (w : Field x) {f : ℝ → Amp} (hf : ∀ t, Amplitude (f t))
    (h : Continuous fun t => ampLp (f t)) (v : x.H.E) :
    Continuous fun t => w.W (f t) v := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  exact w.strong _ _ ⟨hf t, Eventually.of_forall fun n => hf (s n),
    (ampLp_tendsto (fun n => hf (s n)) (hf t)).mp (h.continuousAt.tendsto.comp hs)⟩ v

private theorem wait_continuous {c : Constants} {x : Realized c} (v : x.H.E) :
    Continuous fun t => x.wait t v := by
  simp only [Realized.wait, Dynamics.wait]
  refine continuousBoundedOrbit x.D.energy v ?_ zero_le_one ?_
  · unfold Function.uncurry forward
    fun_prop
  · intro t e
    rw [forwardWave, waveNorm]

private theorem moving_unitary_continuous {H : Hilbert} {U : ℝ → Unitary H H}
    (hU : ∀ v, Continuous fun t => U t v) {z : ℝ → H.E} (hz : Continuous z) :
    Continuous fun t => U t (z t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (hz.continuousAt (x := t))
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((hU (z t)).continuousAt (x := t))
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) (by simpa only [zero_add] using h₁.add h₂)
  calc
    _ ≤ dist (U s (z s)) (U s (z t)) + dist (U s (z t)) (U t (z t)) :=
      dist_triangle _ _ _
    _ = _ := by rw [(U s).isometry.dist_eq]

/-- Strong continuity in duration for each fixed dilation, strength and incident vector. -/
theorem closingPulse_exit_continuous {c : Constants} {x : Realized c} (w : Field x)
    (z : Label) (hz : Annular (amplitude c.hbar z)) {L : ℝ} (hL : 0 < L)
    (b : ℝ) (v : x.H.E) :
    Continuous fun T => exitRun w (closingPulse c T z hz) L b v := by
  simp_rw [closingPulse_exit_apply]
  let f := amplitude c.hbar z
  let g (T : ℝ) := (L*b) • dilate L (-freeFlight T f)
  apply moving_unitary_continuous (U := fun T => w.W (g T))
  · intro u
    have hg (t : ℝ) : Amplitude (g t) :=
      line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid t hz.1))) _
    apply field_continuous_of_ampLp w hg
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto (fun s => ampLp (g s)) (𝓝 t) (𝓝 (ampLp (g t)))
    apply (ampLp_tendsto hg (hg t)).mpr
    have hnorm (s : ℝ) : normAmp (g s - g t) =
        |L*b| * normAmp (freeFlight s f - freeFlight t f) := by
      have he : g s - g t = (-(L*b) : ℂ) • dilate L (freeFlight s f - freeFlight t f) := by
        funext k i
        simp only [g, dilate, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
          smul_eq_mul, Complex.ofReal_mul]
        ring
      have hv := amplitude_sub (freeFlight_valid s hz.1) (freeFlight_valid t hz.1)
      have hd := dilate_valid hL hv
      rw [he, ← ampLp_norm (amplitude_smul _ hd), ampLp_smul _ hd, norm_smul,
        norm_neg, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hd]
      simp only [normAmp, dilate_pair hL, f]
    simp_rw [hnorm]
    simpa only [mul_zero] using
      ((ampLp_tendsto (fun s => freeFlight_valid s hz.1) (freeFlight_valid t hz.1)).mp
        ((annular_freeFlight_continuous hz).continuousAt (x := t)).tendsto).const_mul |L*b|
  · exact (wait_continuous _).comp (continuous_const.mul continuous_id)

/-- Both of the physical exit families used for sharpness are strongly
continuous in the duration, including after undilation. -/
theorem sharpPhysicalExit_continuous {c : Constants} {x : Realized c} (w : Field x)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (large : Bool) (n : ℕ) (v : x.H.E) :
    Continuous fun t : ℝ => sharpPhysicalExit w z hz large n t v := by
  have hL : 0 < sharpScale n := by unfold sharpScale; positivity
  have h := closingPulse_exit_continuous w z hz hL (sharpStrength large n) (x.F.scaling (sharpScale n) v)
  cases large
  · exact (x.F.scaling (sharpScale n)).symm.continuous.comp h
  · exact h

end QG.Scalar.Fields
