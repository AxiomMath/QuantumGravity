import QG.Canonical.BlackHoles.Exchange
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPulseEnvelope
import QG.Recognition.Actions
import QG.Recognition.NecessaryContinuity

/-! The degenerate private register and the smooth, uniformly bounded write pulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Interval Topology

namespace QG.Scalar.Binding.PrivatePulse

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral
open ReceiptPulseEnvelope (envelope envelope_smooth envelope_strict_support envelope_le_peak
  envelope_unit envelope_variation peak peak_pos)

variable {c : Constants} {x : Realized c} {d : ℕ} {K : Hilbert}

private abbrev equipmentBasis (d : ℕ) : HilbertBasis (Fin d) ℂ (Dits d).E :=
  (EuclideanSpace.basisFun (Fin d) ℂ).toHilbertBasis

/-- All register letters have energy zero on the full equipment space. -/
def equipmentSpectrum (d : ℕ) : Spectrum (Dits d) :=
  basisSpectrum (equipmentBasis d) (fun _ => 0)

theorem equipmentSpectrum_event (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    (equipmentSpectrum d).P B = if 0 ∈ B then 1 else 0 := by
  apply onTotal (basisTotal (equipmentBasis d))
  intro i
  unfold equipmentSpectrum
  rw [basisDiagonal (equipmentBasis d) (fun _ => (0 : ℝ)) B hB i]
  by_cases h : (0 : ℝ) ∈ B <;> simp [h]

private theorem equipmentSpectrum_nonnegative (d : ℕ) : (equipmentSpectrum d).nonnegative :=
  (basisDiagonal (equipmentBasis d) (fun _ => (0 : ℝ))).nonnegative
    (basisTotal (equipmentBasis d)) (fun _ => le_rfl)

private theorem equipment_wait (d : ℕ) (hbar t : ℝ) :
    (equipmentSpectrum d).bounded (forward hbar t) = 1 := by
  apply onTotal (basisTotal (equipmentBasis d))
  intro i
  unfold equipmentSpectrum
  rw [(basisDiagonal (equipmentBasis d) (fun _ => (0 : ℝ))).boundedAt (forwardBB hbar t)]
  simp [forward]

/-- The input equipment is the same d-letter register on the chosen split. -/
def apparatus (x : Realized c) (J : Split x.H (Dits d) K) : Apparatus x :=
  QG.Scalar.Integration.apparatus J (equipmentSpectrum d) (equipmentSpectrum_nonnegative d)

def letterIso (x : Realized c) (J : Split x.H (Dits d) K) : Iso (Dits d) (apparatus x J).equipment :=
  LinearIsometry.id

theorem apparatus_action (x : Realized c) (J : Split x.H (Dits d) K)
    (t : ℝ) (v : x.H.E) (a : (Dits d).E) :
    (apparatus x J).free t (J.pair v a) = J.pair (x.wait t v) a := by
  calc
    _ = J.pair (x.wait t v) ((equipmentSpectrum d).bounded (forward c.hbar t) a) :=
      (apparatus x J).action t v a
    _ = _ := by rw [equipment_wait]; rfl

theorem apparatus_free_op (x : Realized c) (J : Split x.H (Dits d) K) (t : ℝ) :
    (show Op K from unitaryOp ((apparatus x J).free t)) = J.left.pull (unitaryOp (x.wait t)) := by
  apply onTotal (pairTotal J)
  rintro ⟨v, a⟩
  calc
    _ = J.pair (x.wait t v) a := apparatus_action x J t v a
    _ = _ := (J.first (unitaryOp (x.wait t)) v a).symm

theorem apparatus_energy_zero (x : Realized c) (J : Split x.H (Dits d) K) (v : (Dits d).E) :
    (apparatus x J).A.P {0} (letterIso x J v) = letterIso x J v := by
  change (equipmentSpectrum d).P {0} (letterIso x J v) = _
  rw [equipmentSpectrum_event d _ (measurableSet_singleton 0)]
  simp
  rfl

theorem apparatus_free_continuous (x : Realized c) (J : Split x.H (Dits d) K) (v : K.E) :
    Continuous (fun t => (apparatus x J).free t v) := by
  let W : ℝ → Unitary K K := (apparatus x J).free
  change Continuous (fun t => W t v)
  refine continuous_iff_continuousAt.mpr fun t => strongOnTotal (pairTotal J) W (W t) ?_ v
  rintro ⟨u, a⟩
  have hW (s : ℝ) : W s (J.pair u a) = J.pair (x.wait s u) a := apparatus_action x J s u a
  simp_rw [hW]
  exact ((pairWith J a).continuous.comp (waitContinuous x.C u)).continuousAt

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

private theorem hbar_scale (c : Constants) : c.hbar * (1 / c.length) = c.mass := by
  have hmul : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  rw [one_div, ← hmul, mul_assoc, mul_inv_cancel₀ (length_pos c).ne', mul_one]

/-- Dimensionless coefficient for both control norm and absolute work. -/
def costConstant : ℝ := Real.pi * max peak ReceiptPulseEnvelope.variation

theorem costConstant_nonneg : 0 ≤ costConstant :=
  mul_nonneg Real.pi_pos.le (peak_pos.le.trans (le_max_left _ _))

variable (P : Apparatus x)

/-- A single local generator driven for one unit of physical end time. -/
def drive (G : Op P.H) (t : ℝ) : Op P.H :=
  (c.hbar * envelope (1 / c.length) 0 t) • G

theorem drive_smooth (G : Op P.H) (n : ℕ∞) : ContDiff ℝ n (drive P G) :=
  (contDiff_const.mul (envelope_smooth _ _ n)).smul contDiff_const

theorem drive_support (G : Op P.H) : tsupport (drive P G) ⊆ Ioo 0 c.length := by
  have h : Function.support (drive P G) ⊆ Function.support (envelope (1 / c.length) 0) := by
    intro t ht he
    exact ht (by rw [drive, he, mul_zero, zero_smul])
  have hs : tsupport (envelope (1 / c.length) 0) ⊆ Ioo 0 c.length := by
    simpa using envelope_strict_support (one_div_pos.mpr (length_pos c)) 0
  exact (closure_mono h).trans hs

theorem envelope_integral (c : Constants) :
    (∫ t in 0..c.length, envelope (1 / c.length) 0 t) = 1 := by
  simpa using envelope_unit (one_div_pos.mpr (length_pos c)) 0

theorem drive_mem_lab {M : Algebra x.H} (G : Op P.H) (hG : G ∈ P.lab M) (t : ℝ) :
    drive P G t ∈ P.lab M := by
  intro B hB
  exact (hG B hB).smul_left (c.hbar * envelope (1 / c.length) 0 t)

theorem drive_selfAdjoint (G : Op P.H) (hG : IsSelfAdjoint G) (t : ℝ) :
    IsSelfAdjoint (drive P G t) := by
  simp [drive, IsSelfAdjoint, star_smul, hG.star_eq]

theorem drive_norm (G : Op P.H) (hG : ‖G‖ ≤ Real.pi) (t : ℝ) :
    ‖drive P G t‖ ≤ costConstant * c.mass := by
  have hφ := envelope_le_peak (one_div_nonneg.mpr (length_pos c).le) 0 t
  have hm : 0 ≤ c.mass := Real.sqrt_nonneg _
  rw [drive, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg c.quantum.le]
  calc
    _ ≤ c.hbar * ((1 / c.length) * peak) * Real.pi :=
      mul_le_mul (mul_le_mul_of_nonneg_left hφ c.quantum.le) hG (norm_nonneg _)
        (mul_nonneg c.quantum.le (mul_nonneg (one_div_nonneg.mpr (length_pos c).le) peak_pos.le))
    _ = (Real.pi * peak) * c.mass := by
      rw [← mul_assoc c.hbar, hbar_scale]
      ring
    _ ≤ costConstant * c.mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) Real.pi_pos.le) hm

theorem drive_derivative (G : Op P.H) (t : ℝ) :
    deriv (drive P G) t = (c.hbar * deriv (envelope (1 / c.length) 0) t) • G := by
  exact ((((envelope_smooth (1 / c.length) 0 1).differentiable_one t).hasDerivAt).const_mul
    c.hbar |>.smul_const G).deriv

/-- Work on every state of any isometrically embedded input, including joint inputs. -/
theorem drive_work (G : Op P.H) (hGnorm : ‖G‖ ≤ Real.pi) (U : ℝ → Unitary P.H P.H)
    (hU : ∀ v, Continuous (fun t => U t v)) {L : Hilbert} (e : Iso L P.H) (ρ : State L) :
    BH.Body.work P 0 c.length (drive P G) U (isometry e) ρ (costConstant * c.mass) := by
  let A := drive P G
  let φ := envelope (1 / c.length) 0
  let σ (t : ℝ) : State P.H :=
    { vec := fun n => U t (e (ρ.vec n))
      trace_one := by simpa only [(U t).norm_map, e.norm_map] using ρ.trace_one }
  have hread (t : ℝ) :
      ρ.read (isometry e (pullOp (U t) (deriv A t))) = (σ t).read (deriv A t) := by
    apply tsum_congr
    intro n
    change ⟪ρ.vec n, sandwich e.toContinuousLinearMap (pullOp (U t) (deriv A t)) (ρ.vec n)⟫_ℂ = _
    rw [sandwichEntry, ← rotationPull, rotationInner]
    rfl
  have hA : Continuous (deriv A) := ((drive_smooth P G 1).deriv' (n := 0)).continuous
  let g (t : ℝ) : ℝ := ((σ t).read (deriv A t)).re
  have hMeas : Measurable (fun t => (σ t).read (deriv A t)) := by
    unfold Density.read
    apply Measurable.tsum
    intro n
    exact ((hU (e (ρ.vec n))).inner (hA.clm_apply (hU (e (ρ.vec n))))).measurable
  have hg : Measurable g := hMeas.re
  let B (t : ℝ) : ℝ := (Real.pi * c.hbar) * |deriv φ t|
  have hB : Continuous B := continuous_const.mul (((envelope_smooth _ _ 1).deriv' (n := 0)).continuous.abs)
  have hbound (t : ℝ) : |g t| ≤ B t := by
    refine (Complex.abs_re_le_norm _).trans ((readBound _ _).trans ?_)
    change ‖deriv (drive P G) t‖ ≤ _
    rw [drive_derivative, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg c.quantum.le]
    exact (mul_le_mul_of_nonneg_left hGnorm (mul_nonneg c.quantum.le (abs_nonneg _))).trans_eq (by
      change c.hbar * |deriv φ t| * Real.pi = _
      unfold B
      ring)
  have hBi := hB.intervalIntegrable (μ := volume) 0 c.length
  have hgi : IntervalIntegrable g volume 0 c.length :=
    hBi.mono_fun' hg.aestronglyMeasurable (ae_of_all _ fun t => hbound t)
  change IntervalIntegrable (fun t => (ρ.read (isometry e (pullOp (U t) (deriv A t)))).re)
    volume 0 c.length ∧ (∫ t in 0..c.length, |(ρ.read (isometry e (pullOp (U t) (deriv A t)))).re|) ≤ _
  simp_rw [hread]
  change IntervalIntegrable g volume 0 c.length ∧ (∫ t in 0..c.length, |g t|) ≤ _
  refine ⟨hgi, (intervalIntegral.integral_mono_on (length_pos c).le hgi.abs hBi (fun t _ => hbound t)).trans ?_⟩
  have hvar : (∫ t in 0..c.length, |deriv φ t|) = (1 / c.length) * ReceiptPulseEnvelope.variation := by
    simpa [φ] using envelope_variation (one_div_pos.mpr (length_pos c)) 0
  change (∫ t in 0..c.length, (Real.pi * c.hbar) * |deriv φ t|) ≤ _
  rw [intervalIntegral.integral_const_mul, hvar]
  calc
    _ = (Real.pi * ReceiptPulseEnvelope.variation) * c.mass := by
      rw [← mul_assoc, mul_assoc Real.pi, hbar_scale]
      ring
    _ ≤ costConstant * c.mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) Real.pi_pos.le)
        (Real.sqrt_nonneg _)

theorem exists_pulse (hFree : ∀ v, Continuous (fun t => P.free t v))
    {M : Algebra x.H} (G : Op P.H) (hGmem : G ∈ P.lab M) (hGself : IsSelfAdjoint G)
    (hGnorm : ‖G‖ ≤ Real.pi) :
    ContDiff ℝ 1 (drive P G) ∧ tsupport (drive P G) ⊆ Ioo 0 c.length ∧
    (∀ t, drive P G t ∈ P.lab M ∧ ‖drive P G t‖ ≤ costConstant * c.mass) ∧
    ∃ U : ℝ → Unitary P.H P.H, Evolved P (drive P G) 0 c.length U ∧
      (∀ v, Continuous (fun t => U t v)) ∧
      ∀ {L : Hilbert} (e : Iso L P.H) (ρ : State L),
        BH.Body.work P 0 c.length (drive P G) U (isometry e) ρ (costConstant * c.mass) := by
  have hnorm := drive_norm P G hGnorm
  obtain ⟨U, hU, hc⟩ := ReceiptBoundedEvolution.exists_evolved_of_strong P hFree (length_pos c).le
    (B := (costConstant * c.mass).toNNReal)
    (fun t _ => (hnorm t).trans (Real.le_coe_toNNReal _))
    (fun v => ((drive_smooth P G 1).continuous.clm_apply (continuous_const (y := v))).continuousOn)
    (fun t _ => drive_selfAdjoint P G hGself t)
  exact ⟨drive_smooth P G 1, drive_support P G, fun t => ⟨drive_mem_lab P G hGmem t, hnorm t⟩,
    U, hU, hc, drive_work P G hGnorm U hc⟩

end QG.Scalar.Binding.PrivatePulse
