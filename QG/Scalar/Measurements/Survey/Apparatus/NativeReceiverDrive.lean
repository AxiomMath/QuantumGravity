import QG.Canonical.NativeStation
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-! Interaction-picture stability for the actual native receiver drive. -/

noncomputable section
open MeasureTheory
open scoped Interval

namespace QG.Scalar.Laboratory.NativeReceiverDrive

open QG.ScalarModel QG.Canonical

variable {c : Constants} {x : Realized c} {i : Native.Index x}
  {P : Apparatus x} {V : ℝ → Op P.H} {start stop : ℝ}

/-- Conjugate the common physical control by the supplied signed free wait. -/
def interactionGenerator (F : ℝ → Unitary P.H P.H) (V : ℝ → Op P.H)
    (start s : ℝ) : Op P.H :=
  unitaryOp (F (start - s)) * V s * unitaryOp (F (start - s)).symm

private theorem interactionGenerator_column (F : ℝ → Unitary P.H P.H) (s : ℝ) (v : P.H.E) :
    interactionGenerator F V start s (F (start - s) v) = F (start - s) (V s v) := by
  change F (start - s) (V s ((F (start - s)).symm (F (start - s) v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem interactionGenerator_apply_le (F : ℝ → Unitary P.H P.H) (s : ℝ) (v : P.H.E) :
    ‖interactionGenerator F V start s v‖ ≤ ‖V s‖ * ‖v‖ := by
  change ‖F (start - s) (V s ((F (start - s)).symm v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((V s).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- The interaction-picture difference is the integral of the difference
of the reached, driven columns, on the same physical input. -/
theorem interaction_difference (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {t : ℝ} (ht : t ∈ Set.Icc start stop) :
    D.free (start - t) (D.U t u) - P.free (start - t) (U t u) =
      (-Complex.I / c.hbar) • (∫ s in start..t,
        D.free (start - s) (V s (D.U s u)) - P.free (start - s) (V s (U s u))) := by
  obtain ⟨hni, hn⟩ := D.ordered t ht u
  obtain ⟨hci, hc⟩ := hU.2.2 t ht u
  rw [hn, hc, intervalIntegral.integral_sub hni hci, smul_sub]
  abel

private theorem physical_difference_le (D : Native.Driven i P V start stop)
    (U : ℝ → Unitary P.H P.H) (u : P.H.E) (t : ℝ) :
    ‖D.U t u - U t u‖ ≤ ‖D.free (start - t) (U t u) - P.free (start - t) (U t u)‖ +
      ‖D.free (start - t) (D.U t u) - P.free (start - t) (U t u)‖ := by
  rw [← (D.free (start - t)).norm_map (D.U t u - U t u), map_sub]
  simpa only [dist_eq_norm, norm_sub_rev (P.free (start - t) (U t u)), add_comm] using
    dist_triangle (D.free (start - t) (D.U t u)) (P.free (start - t) (U t u))
      (D.free (start - t) (U t u))

/-- The native drive error is bounded by a final free-wait discrepancy plus
the accumulated mismatch of the two reached interaction columns. -/
theorem driven_difference_le (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {t : ℝ} (ht : t ∈ Set.Icc start stop) :
    ‖D.U t u - U t u‖ ≤ ‖D.free (start - t) (U t u) - P.free (start - t) (U t u)‖ +
      (1 / c.hbar) * (∫ s in start..t,
        ‖D.free (start - s) (V s (D.U s u)) - P.free (start - s) (V s (U s u))‖) := by
  refine (physical_difference_le D U u t).trans (add_le_add_right ?_ _)
  rw [interaction_difference D hU u ht, norm_smul, norm_div, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
    (div_nonneg zero_le_one c.quantum.le)

/-- In the interaction picture the forcing term is the difference of the
two conjugated controls applied to the actual continuum driven column.
The remaining term is proportional to the current error. -/
theorem interaction_forcing_le (D : Native.Driven i P V start stop)
    (U : ℝ → Unitary P.H P.H) (u : P.H.E) (s : ℝ) :
    ‖D.free (start - s) (V s (D.U s u)) - P.free (start - s) (V s (U s u))‖ ≤
      ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
        (P.free (start - s) (U s u))‖ +
      ‖V s‖ * ‖D.free (start - s) (D.U s u) - P.free (start - s) (U s u)‖ := by
  let yn := D.free (start - s) (D.U s u)
  let yp := P.free (start - s) (U s u)
  let Kn := interactionGenerator D.free V start s
  let Kp := interactionGenerator P.free V start s
  rw [← interactionGenerator_column D.free (V := V) (start := start) s (D.U s u),
    ← interactionGenerator_column P.free (V := V) (start := start) s (U s u)]
  change ‖Kn yn - Kp yp‖ ≤ ‖(Kn - Kp) yp‖ + ‖V s‖ * ‖yn - yp‖
  have he : Kn yn - Kp yp = (Kn - Kp) yp + Kn (yn - yp) := by
    rw [sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right (interactionGenerator_apply_le D.free s _) _)

/-- Only two actual continuum columns are needed for the forcing estimate:
the reached column and the result of applying the physical drive to it. -/
theorem interaction_forcing_of_free (D : Native.Driven i P V start stop)
    (U : ℝ → Unitary P.H P.H) (u : P.H.E) (s : ℝ) :
    ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
        (P.free (start - s) (U s u))‖ ≤
      ‖D.free (start - s) (V s (U s u)) - P.free (start - s) (V s (U s u))‖ +
      ‖V s‖ * ‖D.free (start - s) (U s u) - P.free (start - s) (U s u)‖ := by
  let F := D.free (start - s)
  let G := P.free (start - s)
  let v := U s u
  rw [sub_apply, interactionGenerator_column]
  change ‖F (V s (F.symm (G v))) - G (V s v)‖ ≤ _
  have he : F (V s (F.symm (G v))) - G (V s v) =
      (F (V s v) - G (V s v)) + F (V s (F.symm (G v) - v)) := by
    rw [map_sub (V s), map_sub F]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [F.norm_map]
  refine ((V s).le_opNorm _).trans_eq ?_
  rw [← F.norm_map (F.symm (G v) - v), map_sub, F.apply_symm_apply, norm_sub_rev]

/-- The closed ordered interval supplies continuity of the two interaction
columns directly from their integral equations. -/
theorem interaction_columns_continuous (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U) (u : P.H.E) :
    ContinuousOn (fun t => D.free (start - t) (D.U t u)) (Set.Icc start stop) ∧
      ContinuousOn (fun t => P.free (start - t) (U t u)) (Set.Icc start stop) := by
  have ht : stop ∈ Set.Icc start stop := ⟨hU.1, le_rfl⟩
  constructor
  · have hc := intervalIntegral.continuousOn_primitive_interval'
      (D.ordered stop ht u).1 Set.left_mem_uIcc
    rw [Set.uIcc_of_le hU.1] at hc
    exact (continuousOn_const.add (continuousOn_const.smul hc)).congr
      (fun t ht' => (D.ordered t ht' u).2)
  · have hc := intervalIntegral.continuousOn_primitive_interval'
      (hU.2.2 stop ht u).1 Set.left_mem_uIcc
    rw [Set.uIcc_of_le hU.1] at hc
    exact (continuousOn_const.add (continuousOn_const.smul hc)).congr
      (fun t ht' => (hU.2.2 t ht' u).2)

/-- The integrated forcing and the feedback term control the interaction
error. The forcing is measured on the continuum receiver's reached input. -/
theorem interaction_error_le (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {t : ℝ} (ht : t ∈ Set.Icc start stop)
    (hmajor : IntervalIntegrable (fun s =>
      ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
        (P.free (start - s) (U s u))‖ +
      ‖V s‖ * ‖D.free (start - s) (D.U s u) - P.free (start - s) (U s u)‖)
      volume start t) :
    ‖D.free (start - t) (D.U t u) - P.free (start - t) (U t u)‖ ≤
      (1 / c.hbar) * (∫ s in start..t,
        ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
          (P.free (start - s) (U s u))‖ +
        ‖V s‖ * ‖D.free (start - s) (D.U s u) - P.free (start - s) (U s u)‖) := by
  have hminor := ((D.ordered t ht u).1.sub (hU.2.2 t ht u).1).norm
  rw [interaction_difference D hU u ht, norm_smul, norm_div, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one c.quantum.le)
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 hminor hmajor
      (fun s _ => interaction_forcing_le D U u s))

/-- A uniform forcing bound on the actual continuum trajectory controls the
full ordered interaction error throughout the receiver's dated interval. -/
theorem interaction_gronwall_le (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (control : ∀ s ∈ Set.Icc start stop, ‖V s‖ ≤ B)
    (forcing : ∀ s ∈ Set.Icc start stop,
      ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
        (P.free (start - s) (U s u))‖ ≤ ε) :
    ∀ t ∈ Set.Icc start stop,
      ‖D.free (start - t) (D.U t u) - P.free (start - t) (U t u)‖ ≤
        gronwallBound 0 (B / c.hbar) (ε / c.hbar) (t - start) := by
  let d (s : ℝ) := ‖D.free (start - s) (D.U s u) - P.free (start - s) (U s u)‖
  obtain ⟨hD, hP⟩ := interaction_columns_continuous D hU u
  have hd : ContinuousOn d (Set.Icc start stop) := (hD.sub hP).norm
  let d₀ := Set.IccExtend hU.1 (Set.domRestrict (Set.Icc start stop) d)
  have hd₀ : Continuous d₀ :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hd)
  have hsame {s : ℝ} (hs : s ∈ Set.Icc start stop) : d₀ s = d s := Set.IccExtend_of_mem _ _ hs
  let g (s : ℝ) := ε / c.hbar + (B / c.hbar) * d₀ s
  have hg : Continuous g := continuous_const.add (continuous_const.mul hd₀)
  let G (t : ℝ) := ∫ s in start..t, g s
  have hGder (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable start t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hquantum : 0 ≤ 1 / c.hbar := div_nonneg zero_le_one c.quantum.le
  have hle (t : ℝ) (ht : t ∈ Set.Icc start stop) : d t ≤ G t := by
    let f (s : ℝ) := D.free (start - s) (V s (D.U s u)) - P.free (start - s) (V s (U s u))
    have hf : IntervalIntegrable f volume start t := (D.ordered t ht u).1.sub (hU.2.2 t ht u).1
    have hstep (s : ℝ) (hs : s ∈ Set.Icc start t) : (1 / c.hbar) * ‖f s‖ ≤ g s := by
      have hs' : s ∈ Set.Icc start stop := ⟨hs.1, hs.2.trans ht.2⟩
      calc
        _ ≤ (1 / c.hbar) * (ε + B * d s) := mul_le_mul_of_nonneg_left
          ((interaction_forcing_le D U u s).trans
            (add_le_add (forcing s hs') (mul_le_mul_of_nonneg_right (control s hs') (norm_nonneg _))))
          hquantum
        _ = g s := by rw [show g s = ε / c.hbar + (B / c.hbar) * d₀ s from rfl, hsame hs']; ring
    change ‖D.free (start - t) (D.U t u) - P.free (start - t) (U t u)‖ ≤ G t
    rw [interaction_difference D hU u ht, norm_smul, norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
    change (1 / c.hbar) * ‖∫ s in start..t, f s‖ ≤ G t
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
      hquantum).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 (hf.norm.const_mul _) (hg.intervalIntegrable _ _) hstep
  have hG₀ : ‖G start‖ ≤ 0 := by simp [G]
  have hderiv (s : ℝ) (hs : s ∈ Set.Ico start stop) :
      ‖g s‖ ≤ (B / c.hbar) * ‖G s‖ + ε / c.hbar := by
    have hs' : s ∈ Set.Icc start stop := ⟨hs.1, hs.2.le⟩
    have hGnonneg := (norm_nonneg _).trans (hle s hs')
    have hcoef : 0 ≤ B / c.hbar := div_nonneg hB c.quantum.le
    have hgs : 0 ≤ g s := by
      change 0 ≤ ε / c.hbar + (B / c.hbar) * d₀ s
      rw [hsame hs']
      exact add_nonneg (div_nonneg hε c.quantum.le) (mul_nonneg hcoef (norm_nonneg _))
    rw [Real.norm_of_nonneg hgs, Real.norm_of_nonneg hGnonneg,
      show g s = ε / c.hbar + (B / c.hbar) * d₀ s from rfl, hsame hs', add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hle s hs') hcoef) _
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hGder t).continuousAt.continuousWithinAt)
    (fun t _ => (hGder t).hasDerivWithinAt) hG₀ hderiv
  intro t ht
  exact (hle t ht).trans ((le_abs_self (G t)).trans (by simpa only [Real.norm_eq_abs] using hb t ht))

/-- The driven wait is controlled by the two free-wait discrepancies on the
actual continuum column and its image under the drive, at every stop. -/
theorem driven_gronwall_of_free (D : Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {B a b : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (control : ∀ s ∈ Set.Icc start stop, ‖V s‖ ≤ B)
    (onReached : ∀ s ∈ Set.Icc start stop,
      ‖D.free (start - s) (U s u) - P.free (start - s) (U s u)‖ ≤ a)
    (onApplied : ∀ s ∈ Set.Icc start stop,
      ‖D.free (start - s) (V s (U s u)) - P.free (start - s) (V s (U s u))‖ ≤ b) :
    ∀ t ∈ Set.Icc start stop, ‖D.U t u - U t u‖ ≤
      a + gronwallBound 0 (B / c.hbar) ((b + B * a) / c.hbar) (t - start) := by
  have forcing (s : ℝ) (hs : s ∈ Set.Icc start stop) :
      ‖(interactionGenerator D.free V start s - interactionGenerator P.free V start s)
        (P.free (start - s) (U s u))‖ ≤ b + B * a :=
    (interaction_forcing_of_free D U u s).trans (add_le_add (onApplied s hs)
      (mul_le_mul (control s hs) (onReached s hs) (norm_nonneg _) hB))
  intro t ht
  exact (physical_difference_le D U u t).trans (add_le_add (onReached t ht)
    (interaction_gronwall_le D hU u hB (add_nonneg hb (mul_nonneg hB ha)) control forcing t ht))


end QG.Scalar.Laboratory.NativeReceiverDrive
