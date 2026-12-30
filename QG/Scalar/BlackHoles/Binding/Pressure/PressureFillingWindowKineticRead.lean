import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingKineticOrbit
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilationOrbit
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingKineticRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowLocalization

/-! Reading the final window on the original coherent short-flight range. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral Set
open scoped FourierTransform SchwartzMap

namespace QG.Scalar.Binding.PressureFillingWindowKineticRead

open PressureFillingDilation (momentumDilation)
open PressureFillingDilationOrbit (free_dilation translation_dilation)
open PressureFillingEnergyFilter (energyFilter)
open PressureFillingFinalWindow (windowOp)
open PressureFillingKineticOrbit (energyTime kineticFilter_read)
open PressureFillingKineticRange (kineticFilter_norm)
open PressureFillingMomentumBump (momentumBump)
open PressureFillingNeutralFilter (filtered)
open PressureFillingNeutralOperators (neutralOp neutralOp_apply neutralBound)
open PressureFillingNeutralSpectral (translation rotation)
open PressureFillingWindowFourier (windowKernel)
open PressureFillingWindowLocalization (windowOp_read_bound)

variable {c : Constants} (x : Realized c)

private def move (A t : ℝ) (y : Space3) (v : x.H.E) : x.H.E :=
  translation x (A • y) (x.F.free (A * c.length * t) v)

private theorem move_eq (A t : ℝ) (y : Space3) (v : x.H.E) :
    move x A t y v = translations x.F.charge c.hbar
      (-(A * c.length * t), (-c.length) • (A • y)) v := by
  change translations x.F.charge c.hbar (0, (-c.length) • (A • y))
    (x.F.free (A * c.length * t) v) = _
  rw [← translations_time x.F (A * c.length * t), translations_add]
  simp

private theorem move_add (A t u : ℝ) (y z : Space3) (v : x.H.E) :
    move x A t y (move x A u z v) = move x A (t + u) (y + z) v := by
  rw [move_eq, move_eq, move_eq, translations_add]
  congr 2
  apply Prod.ext
  · change -(A * c.length * t) + -(A * c.length * u) = -(A * c.length * (t + u))
    ring
  · simp [smul_add]

private theorem move_dilation {s : ℝ} (hs : 0 < s) (A t : ℝ) (y : Space3) (v : x.H.E) :
    move x A t y (momentumDilation x s v) = momentumDilation x s (move x A (s * t) (s • y) v) := by
  rw [move, free_dilation x hs, translation_dilation x hs, move]
  congr 2
  · rw [smul_comm]
  · ring_nf

private theorem preliminary_move (A t : ℝ) (z : Space3) (v : x.H.E) :
    x.F.free (energyTime c A t) (translation x (-(A • z)) v) = move x A (2 * Real.pi * t) (-z) v := by
  change x.F.free (energyTime c A t)
    (translations x.F.charge c.hbar (0, (-c.length) • (-(A • z))) v) = _
  rw [move_eq, ← translations_time x.F (energyTime c A t), translations_add]
  congr 2
  apply Prod.ext
  · change -energyTime c A t + 0 = -(A * c.length * (2 * Real.pi * t))
    unfold energyTime
    ring
  · simp [smul_neg]

/-- Read the literal final shell window on the dilated kinetic range through
one comoving bound on the original vector. The spatial and time margins include
the full preliminary filters and the rescaled window collar. -/
theorem final_read {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ∀ {R A σ : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (T : x.H.E →L[ℂ] E) {s S r τ e target B : ℝ}, 0 < s → s ≤ S → ∀ (hr : 0 < r), 0 ≤ τ → 0 ≤ B →
        ∀ (η : 𝓢(ℝ, ℂ)), tsupport η ⊆ Icc (-τ) τ →
          (∀ u, ‖(𝓕 η : 𝓢(ℝ, ℂ)) u‖ ≤ (neutralBound hr)⁻¹) →
          ∀ (v : x.H.E),
            (∀ (t : ℝ) (y : Space3) (g : VacancySO3),
              |t| ≤ 2 * Real.pi * τ + S * ρ → ‖y‖ ≤ r + S * ρ →
                ‖T (momentumDilation x s
                  (translation x (A • y) (x.F.free (A * c.length * t) (rotation x g v))))‖ ≤ B) →
            ‖T (windowOp x target σ (momentumDilation x s (energyFilter x η A e (filtered x r A v))))‖ ≤
              (∫ z, ‖windowKernel z‖) * ((∫ t, ‖η t‖) * (∫ z, momentumBump r z) * B) +
                ‖T‖ * (C / R ^ p) * ‖v‖ := by
  obtain ⟨C, hC, hWindow⟩ := windowOp_read_bound x hδ hρ p
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ R A σ hR hA hσ hWidth T s S r τ e target B hs hS hr hτ hB η hη hNorm v hLocal
  let f := energyFilter x η A e (filtered x r A v)
  let w := momentumDilation x s f
  let L := (∫ t, ‖η t‖) * (∫ z, momentumBump r z)
  have hL : 0 ≤ L := mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg (PressureFillingMomentumBump.momentumBump_nonneg r))
  have hW : ‖w‖ ≤ ‖v‖ := by
    rw [(momentumDilation x s).norm_map]
    simpa only [f, neutralOp_apply, ContinuousLinearMap.comp_apply, one_mul] using
      ((energyFilter x η A e).comp (neutralOp x r A)).le_of_opNorm_le
        (kineticFilter_norm x hr η hNorm A e) v
  have hFlight (t : ℝ) (y : Space3) (ht : |t| < ρ) (hy : ‖y‖ < ρ) :
      ‖T (translation x (A • y) (x.F.free (-(A * c.length * t)) w))‖ ≤ L * B := by
    let M := T.comp ((unitaryOp (translation x (A • y))).comp (x.F.free (-(A * c.length * t))))
      |>.comp (unitaryOp (momentumDilation x s))
    change ‖M f‖ ≤ L * B
    apply kineticFilter_read x M hr η hη v
    intro u z g hu hz
    change ‖T (translation x (A • y) (x.F.free (-(A * c.length * t))
      (momentumDilation x s (x.F.free (energyTime c A u) (translation x (-(A • z)) (rotation x g v))))))‖ ≤ B
    rw [← mul_neg (A * c.length) t]
    change ‖T (move x A (-t) y (momentumDilation x s
      (x.F.free (energyTime c A u) (translation x (-(A • z)) (rotation x g v)))))‖ ≤ B
    rw [preliminary_move, move_dilation x hs, move_add]
    apply hLocal (s * -t + 2 * Real.pi * u) (s • y + -z) g
    · calc
        _ ≤ |s * -t| + |2 * Real.pi * u| := abs_add_le _ _
        _ = s * |t| + (2 * Real.pi) * |u| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        _ ≤ 2 * Real.pi * τ + S * ρ := by
          rw [add_comm]
          exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
            (mul_le_mul hS ht.le (abs_nonneg _) (hs.le.trans hS))
    · calc
        _ ≤ ‖s • y‖ + ‖-z‖ := norm_add_le _ _
        _ = s * ‖y‖ + ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le, norm_neg]
        _ ≤ r + S * ρ := by
          rw [add_comm]
          exact add_le_add hz.le (mul_le_mul hS hy.le (norm_nonneg _) (hs.le.trans hS))
  have hRead := hWindow hR hA hσ hWidth T target w (L * B) (mul_nonneg hL hB) hFlight
  have hTail : 0 ≤ ‖T‖ * (C / R ^ p) := by positivity
  exact hRead.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hTail))

end QG.Scalar.Binding.PressureFillingWindowKineticRead
