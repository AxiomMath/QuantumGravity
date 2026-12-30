import QG.Canonical.AreaSource
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
import QG.Scalar.Fields.Operators.Extension
import QG.Boson.SmoothCut
import QG.Spectral.Calculus
import QG.Recognition.Fourier

/-! The physical spectral shift of the sourced area probes. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Boson Canonical.AreaSource
open Recognition (wave waveBB waveDetermines boundedDiag freq freqMeas)

variable {c : Constants} {x : Realized c}

private theorem wave_translate (t s e : ℝ) : wave t (e + s) = wave t s * wave t e := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem weyl_stone_law_translate (w : Field x) {f z : Amp}
    (hf : Amplitude f) (hz : Amplitude z) (v : x.H.E) :
    (w.Φ f).law (w.W z v) =
      Measure.map (fun e => e + 2 * (pairAmp z f).im) ((w.Φ f).law v) := by
  let D := w.Φ f
  let s := 2 * (pairAmp z f).im
  let := D.finite (w.W z v)
  let := D.finite v
  change D.law (w.W z v) = Measure.map (fun e => e + s) (D.law v)
  apply waveDetermines
  intro t
  have hm : Measurable (fun e : ℝ => e + s) := by fun_prop
  rw [integral_map hm.aemeasurable (waveBB t).1.aestronglyMeasurable]
  simp_rw [wave_translate t s, integral_const_mul]
  have hStone (u : x.H.E) : D.bounded (wave t) u = w.W (t • f) u :=
    ((w.physical f hf).1 t u).symm
  rw [← boundedDiag D (waveBB t), ← boundedDiag D (waveBB t), hStone, hStone]
  have ht : Amplitude (t • f) := amplitude_smul (t : ℂ) hf
  have hPhase : ordinaryPhase (t • f) z = wave t s * ordinaryPhase z (t • f) := by
    rw [ordinaryPhase_eq, ordinaryPhase_eq, wave, ← Complex.exp_add]
    congr 1
    change (pairAmp z ((t : ℂ) • f) - pairAmp ((t : ℂ) • f) z) / 2 =
      Complex.I * (t * s : ℝ) +
        (pairAmp ((t : ℂ) • f) z - pairAmp z ((t : ℂ) • f)) / 2
    simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal, s]
    push_cast
    linear_combination -(t : ℂ) * pair_skew z f
  have hComm : w.W (t • f) (w.W z v) = wave t s • w.W z (w.W (t • f) v) := by
    rw [fixed_mark_weyl w ht hz, fixed_mark_weyl w hz ht, add_comm z (t • f),
      smul_smul, hPhase]
  rw [hComm, inner_smul_right, LinearIsometryEquiv.inner_map_map]

/-- The actual physical law, with its spectral coordinate multiplied by
`ℏ`, translates by the signed Weyl pairing. -/
theorem weyl_fieldLaw_translate (w : Field x) {f z : Amp}
    (hf : Amplitude f) (hz : Amplitude z) (v : x.H.E) :
    fieldLaw (w.Φ f) (w.W z v) =
      Measure.map (fun e => e + 2 * c.hbar * (pairAmp z f).im) (fieldLaw (w.Φ f) v) := by
  have hScale : Measurable (fun e : ℝ => c.hbar * e) := by fun_prop
  have hRaw : Measurable (fun e : ℝ => e + 2 * (pairAmp z f).im) := by fun_prop
  have hPhysical : Measurable (fun e : ℝ => e + 2 * c.hbar * (pairAmp z f).im) := by fun_prop
  rw [fieldLaw, weyl_stone_law_translate w hf hz v, fieldLaw,
    Measure.map_map hScale hRaw, Measure.map_map hPhysical hScale]
  congr 1
  funext e
  simp only [Function.comp_apply]
  ring

/-- Positive dilation preserves the pairing in the physical spectral translation. -/
theorem dilated_fieldLaw_translate (w : Field x) {L : ℝ} (hL : 0 < L) {f z : Amp}
    (hf : Amplitude f) (hz : Amplitude z) (v : x.H.E) :
    fieldLaw (w.Φ (dilate L f)) (w.W (dilate L z) v) =
      Measure.map (fun e => e + 2 * c.hbar * (pairAmp z f).im)
        (fieldLaw (w.Φ (dilate L f)) v) := by
  simpa only [dilate_pair hL] using weyl_fieldLaw_translate w (dilate_valid hL hf)
    (dilate_valid hL hz) v

private theorem translated_fourth {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun e => |e| ^ 4) μ) (s : ℝ) :
    Integrable (fun e => |e| ^ 4) (Measure.map (fun e : ℝ => e + s) μ) := by
  have hm : Measurable (fun e : ℝ => e + s) := by fun_prop
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  have hBound : Integrable (fun e : ℝ => 8 * (|e|^4 + s^4)) μ :=
    (h.add (integrable_const (s^4))).const_mul 8
  refine hBound.mono' (by fun_prop) (ae_of_all _ fun e => ?_)
  change ‖|e+s|^4‖ ≤ 8 * (|e|^4 + s^4)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
  have hSq : (e+s)^2 ≤ 2*(e^2+s^2) := by nlinarith [sq_nonneg (e-s)]
  calc
    ((e+s)^2)^2 ≤ (2*(e^2+s^2))^2 := pow_le_pow_left₀ (sq_nonneg _) hSq _
    _ ≤ 8*((e^2)^2+(s^2)^2) := by nlinarith [sq_nonneg (e^2-s^2)]

/-- The blank fourth moment is enough for the two moment conditions in
`Shift`. The displaced moment follows from the actual translated law. -/
theorem dilated_areaSource_shift (w : Field x) {L : ℝ} (hL : 0 < L) {f z : Amp}
    (hf : Amplitude f) (hz : Amplitude z)
    (hBlank : Integrable (fun e => |e|^4) (fieldLaw (w.Φ (dilate L f)) x.o)) :
    Shift (w.Φ (dilate L f)) (w.W (dilate L z) x.o) (2 * c.hbar * (pairAmp z f).im) := by
  have hLaw := dilated_fieldLaw_translate w hL hf hz x.o
  refine ⟨hBlank, ?_, hLaw⟩
  rw [hLaw]
  let := (w.Φ (dilate L f)).finite x.o
  let : IsFiniteMeasure (fieldLaw (w.Φ (dilate L f)) x.o) := by
    unfold fieldLaw
    infer_instance
  exact translated_fourth hBlank _

/-- The fourth moment in physical units is exactly the domain condition
for the spectral square of the Stone generator. -/
theorem fieldLaw_fourth_iff_square_domain (D : Spectrum x.H) (v : x.H.E) :
    Integrable (fun e => |e|^4) (fieldLaw D v) ↔
      v ∈ (D.mult (fun e : ℝ => ((e^2 : ℝ) : ℂ))).domain := by
  have hScale : Measurable (fun e : ℝ => c.hbar * e) := by fun_prop
  have hSq : Measurable (fun e : ℝ => ((e^2 : ℝ) : ℂ)) := by fun_prop
  rw [fieldLaw, integrable_map_measure (by fun_prop) hScale.aemeasurable, D.domain _ hSq]
  have hLeft : (fun e : ℝ => |c.hbar * e| ^ 4) = fun e => c.hbar ^ 4 * e ^ 4 := by
    funext e
    rw [abs_mul, abs_of_pos c.quantum, mul_pow, show |e|^4 = e^4 by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]]
  have hRight : (fun e : ℝ => ‖((e^2 : ℝ) : ℂ)‖^2) = fun e => e^4 := by
    funext e
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg e), ← pow_mul]
  change Integrable (fun e : ℝ => |c.hbar * e|^4) (D.law v) ↔
    Integrable (fun e : ℝ => ‖((e^2 : ℝ) : ℂ)‖^2) (D.law v)
  rw [hLeft, hRight]
  exact integrable_const_mul_iff (IsUnit.pow 4 (isUnit_iff_ne_zero.mpr c.quantum.ne')) _

/-- On the installed cut-field representation the blank has an actual
fourth moment for every Schwartz Cauchy label. The physical blank is the
image of the sector vacuum under the installed field identification. -/
theorem installed_label_fieldLaw_fourth (w : Field x) (a : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary S b)
    (hBlank : x.J S.vac = x.o) (q : Label) :
    Integrable (fun e => |e|^4) (fieldLaw (w.Φ (amplitude c.hbar q)) x.o) := by
  let A := (S.fock c.hbar).energy
  have hPower : PowerScale S c.hbar A := S.energyScale c.quantum
  have hVac : SmoothFamily A (fun _ : Unit => S.vac) := hPower.vacuum
  obtain ⟨y, hy, hFirst⟩ := a.smooth_field b hPower
    (z := fun _ : Unit => q) continuous_const hVac
  obtain ⟨u, _, hSecond⟩ := a.smooth_field b hPower
    (z := fun _ : Unit => q) continuous_const hy
  have hSquare := (Spectral.graphProduct freqMeas freqMeas (hFirst ())).mp (hSecond ())
  have hLaw : (w.Φ (amplitude c.hbar q)).law x.o = (a.field S b q).law S.vac := by
    rw [← hBlank]
    refine Fields.stone_law (a.stone S b q) (canonical_generators w q).1 x.J ?_ S.vac
    intro t v
    rw [Realized.kick, x.Q.fields, LinearIsometryEquiv.symm_apply_apply, hBoundary]
    rfl
  have hSq : Measurable (fun e : ℝ => ((e^2 : ℝ) : ℂ)) := by fun_prop
  apply (fieldLaw_fourth_iff_square_domain _ _).mpr
  rw [(w.Φ (amplitude c.hbar q)).domain _ hSq, hLaw,
    ← (a.field S b q).domain _ hSq]
  have hFreq : freq * freq = (fun e : ℝ => ((e^2 : ℝ) : ℂ)) := by
    funext e
    change (e : ℂ) * (e : ℂ) = _
    rw [← Complex.ofReal_mul, ← pow_two]
  rw [← hFreq]
  exact hSquare.choose

/-- The actual `Shift` follows for a dilated probe represented by a
Schwartz Cauchy label in an installed cut field with its sector vacuum. -/
theorem dilated_areaSource_shift_of_installed_label (w : Field x) (a : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary S b)
    (hBlank : x.J S.vac = x.o) {L : ℝ} (hL : 0 < L) {f z : Amp}
    (hf : Amplitude f) (hz : Amplitude z) (q : Label) (hLabel : dilate L f = amplitude c.hbar q) :
    Shift (w.Φ (dilate L f)) (w.W (dilate L z) x.o) (2 * c.hbar * (pairAmp z f).im) := by
  apply dilated_areaSource_shift w hL hf hz
  rw [hLabel]
  exact installed_label_fieldLaw_fourth w a S b hBoundary hBlank q

end QG.Scalar.Laboratory
