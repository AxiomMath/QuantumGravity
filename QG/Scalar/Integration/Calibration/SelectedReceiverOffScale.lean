import QG.Scalar.Integration.Calibration.SelectedCutCenteredColumns
import QG.Scalar.Fields.Energy.Traces.CorrectedSeries

/-! Higher centered moments and off-aperture free readings for the selected receiver. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Witness Boson Recognition QG.Spectral
open Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian

variable {H : Hilbert} {c : Constants}

private theorem movingCorePower_zero {A : Spectrum H} (v : movingEnergyCore A) :
    movingCorePower A 0 v = v.1 := by
  apply graphUnique (movingCorePower_graph A 0 v)
  simpa only [Nat.cast_zero] using (powerZero A v.1 v.1).mpr rfl

private theorem bound_power {A : Spectrum H} (T : Module.End ℂ (movingEnergyCore A))
    {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hT : ∀ m < n, movingCoreBound T m (m+1) b) :
    movingCoreBound (T ^ n) 0 n (b ^ n) := by
  induction n with
  | zero => simp [movingCoreBound]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact movingCoreBound_mul (pow_nonneg hb _) (ih fun m hm => hT m (hm.trans n.lt_succ_self))
      (hT n n.lt_succ_self)

private theorem graph_power {A : Spectral H ℝ} {M : Submodule ℂ H.E}
    (K : Module.End ℂ M) (D : Unitary H H) {d : ℝ → ℂ} (hd : Measurable d)
    (hK : ∀ v, Graph (A.mult d) (D v.1) (D (K v).1)) (n : ℕ) (v : M) :
    Graph (A.mult (d ^ n)) (D v.1) (D ((K ^ n) v).1) := by
  induction n generalizing v with
  | zero => simpa using graphOne A (D v.1)
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply]
    exact (graphProduct hd (hd.pow_const n) (hK v)).mp (ih (K v))

/-- On the displaced original centered column the complete inverse-scale
power is obtained from the noncommutative free and linear Stone insertions. -/
theorem selectedReceiver_centeredMoment {x : Realized c} (E : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 1 ≤ L) {g : Amp} (hg : Amplitude g) (s : Amp)
    (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hf : Amplitude (selectedCutCenter E L g))
    (hf₁ : Amplitude (weightAmp (labelWeight 1) (selectedCutCenter E L g)))
    (hw : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (selectedCutCenter E L g)))
    (hw₁ : Amplitude (weightAmp (fun k => c.hbar * ‖k‖)
      (weightAmp (labelWeight 1) (selectedCutCenter E L g))))
    {X : Spectrum x.H}
    (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (selectedCutCenter E L g)))))
    (T : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy))
    (hT : ∀ v, Graph X.operator v.1 (T v).1)
    (hBound : ∀ m < n, movingCoreBound T m (m+1) b)
    {u : x.H.E} (hu : selectedCutResidual E S B L g s u ∈
      movingEnergyCore (S.fock c.hbar).energy) :
    let a := (pairAmp (selectedCutCenter E L g)
      (weightAmp (fun k => c.hbar * ‖k‖) (selectedCutCenter E L g))).re
    let d (t : ℝ) := ((t / L - a : ℝ) : ℂ) ^ n
    let y := E.W S B g (x.F.D s u)
    Integrable (fun t => ‖d t‖ ^ 2) (x.F.energy.law y) ∧
      (∫ t, ‖d t‖ ^ 2 ∂x.F.energy.law y) ≤
        (((b + 2) / L) ^ n * ‖movingCorePower (S.fock c.hbar).energy n ⟨_, hu⟩‖) ^ 2 := by
  intro a d y
  let P := (S.fock c.hbar).energy
  let f := selectedCutCenter E L g
  let e : ℝ := L⁻¹
  let D := S.displacement (L • f)
  let v : movingEnergyCore P := ⟨_, hu⟩
  let q (t : ℝ) := ((e^2 * t - a : ℝ) : ℂ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have he : 0 < e := inv_pos.mpr hL₀
  obtain ⟨A, hA, hAb⟩ := movingCore_free S c.quantum
  let K := (e : ℂ) • T + (e : ℂ)^2 • A
  have hq : Measurable q := by fun_prop
  have heInv : e⁻¹ = L := inv_inv L
  have hOne (w : movingEnergyCore P) : Graph (P.mult q) (D w.1) (D (K w).1) := by
    simpa only [one_smul, one_mul, Complex.ofReal_one, heInv] using
      (movingCore_centered_pair S c.quantum hf hf₁ hw hw₁ he (β := 1) hX A T hA hT w).1
  have hGraph := graph_power K D hq hOne n v
  have hStep (m : ℕ) (hm : m < n) : movingCoreBound K m (m+1) (e * (b + 2)) := by
    have h := movingCoreBound_add (movingCoreBound_smul (e : ℂ) (hBound m hm))
      (movingCoreBound_smul ((e : ℂ)^2) (hAb m))
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg he.le] at h
    apply movingCoreBound_mono _ h
    have he₁ : e ≤ 1 := inv_le_one_of_one_le₀ hL
    have he₂ : e ^ 2 ≤ e := by simpa only [pow_two] using mul_le_of_le_one_right he.le he₁
    linarith
  have hN := bound_power K (mul_nonneg he.le (by linarith)) hStep v
  rw [movingCorePower_zero] at hN
  obtain ⟨γ, hγ, hWord⟩ := selectedCut_centeredWord E S B hL₀ hg s
  have hy : y = γ • S.scaling L (D v.1) := by
    dsimp [y, D, v, f]
    rw [hF, hWord]
  have hPhase (w : x.H.E) : P.law (γ • w) = P.law w := by
    let := P.finite (γ • w)
    let := P.finite w
    apply finiteMeasureExt
    intro J hJ
    rw [P.mass _ _ hJ, P.mass _ _ hJ, map_smul, norm_smul, hγ, one_mul]
  have hLaw : P.law (D v.1) = (x.F.energy.law y).map (fun t => L * t) := by
    rw [hy, hF, hPhase]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      moving_free_energy_dilation_law c S hL₀ (S.scaling L (D v.1))
  have hShift (t : ℝ) : (q ^ n) (L * t) = d t := by
    change ((e^2 * (L * t) - a : ℝ) : ℂ)^n = _
    rw [show e^2 * (L * t) = t / L by dsimp [e]; field_simp]
  have hMeas : Measurable (fun t => ‖(q ^ n) t‖ ^ 2) := (hq.pow_const n).norm.pow_const _
  have hInt := (P.domain _ (hq.pow_const n) _).mp hGraph.choose
  have hInt' := (integrable_map_measure hMeas.aestronglyMeasurable (by fun_prop :
    Measurable (fun t : ℝ => L * t)).aemeasurable).mp (hLaw ▸ hInt)
  change Integrable (fun t => ‖(q ^ n) (L * t)‖ ^ 2) (x.F.energy.law y) at hInt'
  simp_rw [hShift] at hInt'
  refine ⟨hInt', ?_⟩
  have hNorm := graphNorm P (hq.pow_const n) hGraph
  change _ = ∫ t, ‖(q ^ n) t‖ ^ 2 ∂P.law (D v.1) at hNorm
  rw [hLaw, integral_map (by fun_prop : Measurable (fun t : ℝ => L*t)).aemeasurable
    hMeas.aestronglyMeasurable] at hNorm
  simp_rw [hShift] at hNorm
  rw [← hNorm, D.norm_map]
  apply pow_le_pow_left₀ (norm_nonneg _) _
  simpa only [show e * (b+2) = (b+2) / L by rw [div_eq_inv_mul]] using hN

/-- A multiplicative aperture controls the first-energy tail by the
centered moment of order `2 * (n+1)`. -/
theorem receiverOffScale_energy {A : Spectrum H} {y : H.E} (hA : A.nonnegative)
    {L a e : ℝ} (hL : 0 < L) (he : 0 < e) (ha : e ≤ a) (n : ℕ)
    (hMoment : Integrable (fun t => |t/L - a| ^ (2*(n+1))) (A.law y)) :
    let Q := {t : ℝ | t / L ∉ Icc (a/2) (2*a)}
    Integrable (Q.indicator (fun t => t / L)) (A.law y) ∧
      (∫ t, Q.indicator (fun t => t/L) t ∂A.law y) ≤
        (2 / (e/2) ^ (2*n+1)) * (∫ t, |t/L-a| ^ (2*(n+1)) ∂A.law y) := by
  intro Q
  have hQ : MeasurableSet Q := (measurable_id.div_const L measurableSet_Icc).compl
  have hM : 0 < (e / 2) ^ (2*n+1) := by positivity
  have hBound : ∀ᵐ t ∂A.law y, |Q.indicator (fun t => t / L) t| ≤
      (2 / (e/2) ^ (2*n+1)) * |t/L-a| ^ (2*(n+1)) := by
    filter_upwards [positiveAE hA y] with t ht
    by_cases h : t ∈ Q
    · rw [indicator_of_mem h, abs_of_nonneg (div_nonneg ht hL.le)]
      change t / L ∉ Icc (a/2) (2*a) at h
      have hgap : e / 2 ≤ |t/L-a| := by
        by_cases hlo : t/L < a/2
        · linarith [neg_abs_le (t/L-a)]
        · have hhi : 2*a < t/L := lt_of_not_ge fun hh => h ⟨le_of_not_gt hlo, hh⟩
          linarith [le_abs_self (t/L-a)]
      have hsize : t/L ≤ 2 * |t/L-a| := by
        by_cases hlo : t/L < a/2
        · linarith [neg_abs_le (t/L-a)]
        · have hhi : 2*a < t/L := lt_of_not_ge fun hh => h ⟨le_of_not_gt hlo, hh⟩
          linarith [le_abs_self (t/L-a)]
      have hp := pow_le_pow_left₀ (show 0 ≤ e/2 by positivity) hgap (2*n+1)
      rw [div_mul_eq_mul_div, le_div_iff₀ hM, show 2*(n+1) = (2*n+1)+1 by omega, pow_succ]
      calc
        _ ≤ (2 * |t/L-a|) * (e/2) ^ (2*n+1) :=
          mul_le_mul_of_nonneg_right hsize hM.le
        _ ≤ (2 * |t/L-a|) * |t/L-a| ^ (2*n+1) := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem h, abs_zero]
      positivity
  have hR := hMoment.const_mul (2 / (e/2) ^ (2*n+1))
  have hI : Integrable (Q.indicator (fun t => t / L)) (A.law y) :=
    hR.mono' ((measurable_id.div_const L).indicator hQ).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hBound)
  refine ⟨hI, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hI hR (hBound.mono fun t h => (le_abs_self _).trans h)

end QG.Scalar.Integration
