import QG.Scalar.Measurements.Laboratory.SelectedProjection
import QG.Scalar.Integration.Calibration.CalibrationCountPower

/-! Pay the count and energy exits on position sections. Only the
high exit needs a position difference estimate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab
open private FrameL2 from QG.Scalar.Laboratory.Communication.Controllers.FrameTranslation

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem inverse_comp_integrable (Q : Op x.H) {g : Forty → x.H.E}
    (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    (frameFourier x j).symm (Q.compLpL 2 volume (h₂.toLp g)) =
      Q.compLpL 2 volume ((frameFourier x j).symm (h₂.toLp g)) := by
  have hQ : Q.compLpL 2 volume (h₂.toLp g) = (Q.comp_memLp' h₂).toLp (Q ∘ g) := by
    apply Lp.ext
    exact (Q.coeFn_compLpL _).trans ((h₂.coeFn_toLp.fun_comp Q).trans
      (Q.comp_memLp' h₂).coeFn_toLp.symm)
  rw [hQ]
  apply Lp.ext
  filter_upwards [frameFourier_symm_toLp_ae (j := j) (g := Q ∘ g) (Q.integrable_comp h₁) (Q.comp_memLp' h₂),
    Q.coeFn_compLpL ((frameFourier x j).symm (h₂.toLp g)),
    frameFourier_symm_toLp_ae (j := j) h₁ h₂] with X hX hQX hInv
  have hI : Integrable (fun p => positionRow c (physicalS j) p X • g p) := by
    have hM : Continuous (fun p => positionRow c (physicalS j) p X) := by
      unfold positionRow cis
      fun_prop
    refine (h₁.norm.const_mul ‖(↑((physicalS j*c.length/(2*Real.pi))^60 : ℝ) : ℂ)‖).mono'
      (hM.aestronglyMeasurable.smul h₁.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    simp only [positionRow, norm_smul, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one, le_refl]
  rw [hX, hQX, hInv, ← Q.integral_comp_comm hI]
  simp only [map_smul, Function.comp_apply]

theorem frameFourier_comp (Q : Op x.H) (v : FrameL2 x) :
    frameFourier x j (Q.compLpL 2 volume v) = Q.compLpL 2 volume (frameFourier x j v) := by
  let T := (frameFourier x j).symm
  let M : FrameL2 x →L[ℂ] FrameL2 x := Q.compLpL 2 volume
  have h : ∀ f : FrameL2 x, T (M f) = M (T f) := by
    refine Lp.induction ENNReal.ofNat_ne_top (fun f => T (M f) = M (T f)) ?_ ?_
      (isClosed_eq (T.continuous.comp M.continuous) (M.continuous.comp T.continuous))
    · intro b s hs hμ
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact inverse_comp_integrable Q ((integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne))
        (memLp_indicator_const 2 hs.nullMeasurableSet b (.inr hμ.ne))
    · intro f g hf hg _ hf' hg'
      rw [map_add, map_add, map_add, map_add, hf', hg']
  apply T.injective
  change T (frameFourier x j (M v)) = T (M (frameFourier x j v))
  rw [h]
  simp only [T, LinearIsometryEquiv.symm_apply_apply]

private def lowPlane (x : Realized c) (j : ℕ) : Op x.H :=
  x.F.energy.P (Iic (c.mass/2)) * x.F.number.P (Iic ((j^2 : ℕ) : ℝ))

private theorem fixed_energy (z : x.H.E) :
    x.F.energy.P (Iic (c.mass / 2)) (lowPlane x j z) = lowPlane x j z := by
  unfold lowPlane
  change (x.F.energy.P _ * (x.F.energy.P _ * x.F.number.P _)) z = _
  rw [← mul_assoc, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

private theorem fixed_number (z : x.H.E) :
    x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (lowPlane x j z) = lowPlane x j z := by
  unfold lowPlane
  change (x.F.number.P _ * (x.F.energy.P _ * x.F.number.P _)) z = _
  rw [← mul_assoc, (QG.Scalar.Integration.fockNumber_event_commutes_energy x.F measurableSet_Iic measurableSet_Iic).eq,
    mul_assoc, ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

private theorem lowPlane_error (z : x.H.E) :
    ‖z - lowPlane x j z‖^2 ≤
      2 * (‖z - x.F.energy.P (Iic (c.mass/2)) z‖^2 +
        ‖z - x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) z‖^2) := by
  let P := x.F.energy.P (Iic (c.mass/2))
  let Q := x.F.number.P (Iic ((j^2 : ℕ) : ℝ))
  have hP : IsStarProjection P := ⟨by
    change P * P = P
    unfold P
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self],
    x.F.energy.symm _ measurableSet_Iic⟩
  have hZ : ‖P z - lowPlane x j z‖ ≤ ‖z - Q z‖ := by
    change ‖P z - P (Q z)‖ ≤ _
    rw [← map_sub]
    exact (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le_norm_sub_add_norm_sub z (P z) (lowPlane x j z)).trans
      (add_le_add le_rfl hZ)) 2).trans ?_
  nlinarith only [sq_nonneg (‖z - P z‖ - ‖z - Q z‖)]

def omittedMass (Q : Op x.H) (u : ℕ → Forty → x.H.E) : ℝ≥0∞ :=
  ∑' i, ∫⁻ X, ENNReal.ofReal (‖u i X - Q (u i X)‖^2)

private theorem lowPlane_mass (u : ℕ → Forty → x.H.E) (hu : ∀ i, MemLp (u i) 2 volume) :
    omittedMass (lowPlane x j) u ≤
      2 * (omittedMass (x.F.energy.P (Iic (c.mass/2))) u +
        omittedMass (x.F.number.P (Iic ((j^2 : ℕ) : ℝ))) u) := by
  unfold omittedMass
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have hm (Q : Op x.H) : AEMeasurable (fun X =>
      ENNReal.ofReal (‖u i X - Q (u i X)‖^2)) volume :=
    (((hu i).sub (Q.comp_memLp' (hu i))).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' (hm _), ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono
  intro X
  dsimp only
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (lowPlane_error _)

/-- Full multiplier loss at the sharp count and energy cuts, for all
density indices together. The low exits are measured before Fourier
transformation, including when these columns depend on every position. -/
theorem multiplierLoss_le (D : Labels x j) (hj : 5 ≤ j)
    {u : ℕ → Forty → x.H.E} {b : ℕ → x.H.E} (h : ∀ i, highColumn D (u i) (b i))
    {B : ℝ≥0∞} (hd : ∀ (i : Fin 40) (k : Axis), ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑' l, ENNReal.ofReal (‖frameTranslate x (Function.update 0 i (r • axis k)) ((h l).1.toLp _) -
        cis (physicalS j * side i * bandSlot j i * (r • axis k) 2) • (h l).1.toLp _‖ ^ 2)) ≤
        ENNReal.ofReal (r ^ 2) * B) :
    multiplierLoss u b ≤ ENNReal.ofReal (120 * (j : ℝ)^6 / (physicalS j)^2) * B +
      2 * (omittedMass (x.F.energy.P (Iic (c.mass/2))) u +
        omittedMass (x.F.number.P (Iic ((j^2 : ℕ) : ℝ))) u) := by
  have hHigh := frameFourier_high_exit (fun i => (h i).1.toLp _) hj hd
  refine le_trans ?_ (add_le_add hHigh (lowPlane_mass u (fun i => (h i).1)))
  unfold multiplierLoss omittedMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  let Q := lowPlane x j
  refine (selected_projection_loss D (by omega) Q fixed_energy fixed_number (h i)).trans_eq ?_
  congr 1
  rw [← frameFourier_comp, ← map_sub, LinearIsometryEquiv.norm_map]
  let f := u i - Q ∘ u i
  have hf : MemLp f 2 volume := (h i).1.sub (Q.comp_memLp' (h i).1)
  have he : (h i).1.toLp (u i) - Q.compLpL 2 volume ((h i).1.toLp _) = hf.toLp f := by
    change _ = ((h i).1.sub (Q.comp_memLp' (h i).1)).toLp _
    rw [MemLp.toLp_sub (h i).1 (Q.comp_memLp' (h i).1)]
    congr 1
  rw [he]
  exact (sectionMass_eq hf).symm

end QG.Scalar.Measurements.Laboratory
