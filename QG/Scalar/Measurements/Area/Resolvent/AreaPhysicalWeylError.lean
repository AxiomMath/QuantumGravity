import QG.Scalar.Measurements.Area.Modular.AreaWickInfrared
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Vacuum column comparison for the literal cut Weyl and ordinary
displacement in the physical field coordinates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open private weighted_amp_of_bound normAmp_weighted_le normAmp_add_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

private theorem areaNormAmp_real_smul (t : ℝ) {f : Amp} (hf : Amplitude f) :
    normAmp (t • f) = |t| * normAmp f := by
  change normAmp ((t : ℂ) • f) = _
  rw [← ampLp_norm (amplitude_smul _ hf), ampLp_smul _ hf, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, ampLp_norm hf]

private theorem areaIncoming_weight_le (k : Space3) : areaWickIncoming k ≤ 1 + Real.sqrt ‖k‖ := by
  unfold areaWickIncoming
  by_cases hk : ‖k‖ ≤ 1
  · exact (Real.rpow_le_one (norm_nonneg _) hk (by norm_num)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hk) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem areaIncoming_weighted_price (c : Constants) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (toEnergy c f)) :
    Amplitude (weightedAmp f areaWickIncoming) ∧
      normAmp (weightedAmp f areaWickIncoming) ≤
        normAmp f + (Real.sqrt c.hbar)⁻¹ * normAmp (toEnergy c f) := by
  let m (k : Space3) := 1 + Real.sqrt ‖k‖
  let inverseQuantumRoot := (Real.sqrt c.hbar)⁻¹
  let v := f + inverseQuantumRoot • toEnergy c f
  let r (k : Space3) := areaWickIncoming k / m k
  have hInverseQuantumRoot : 0 ≤ inverseQuantumRoot := by dsimp [inverseQuantumRoot]; positivity
  have hv : Amplitude v := amplitude_add hf (line_valid hE inverseQuantumRoot)
  have hm (k : Space3) : 0 < m k := by dsimp [m]; positivity
  have hvEq : v = weightedAmp f m := by
    funext k j
    have hψ : inverseQuantumRoot * Real.sqrt (c.hbar * ‖k‖) = Real.sqrt ‖k‖ := by
      rw [Real.sqrt_mul c.quantum.le, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 c.quantum).ne',
        one_mul]
    have hψc : (↑inverseQuantumRoot : ℂ) * (↑(Real.sqrt (c.hbar * ‖k‖)) : ℂ) = ↑(Real.sqrt ‖k‖) := by
      exact_mod_cast hψ
    simp only [v, m, toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_one]
    rw [← mul_assoc, hψc, add_mul, one_mul]
  have hr : Measurable r := by unfold r m areaWickIncoming; fun_prop
  have hR (k : Space3) : |r k| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [r, areaWickIncoming]; positivity)]
    exact (div_le_one (hm k)).mpr (areaIncoming_weight_le k)
  have hwr : weightedAmp v r = weightedAmp f areaWickIncoming := by
    rw [hvEq]
    funext k j
    have hk : r k * m k = areaWickIncoming k := div_mul_cancel₀ _ (hm k).ne'
    change r k • (m k • f k j) = areaWickIncoming k • f k j
    rw [smul_smul, hk]
  rw [← hwr]
  refine ⟨weighted_amp_of_bound hv hr zero_le_one hR, ?_⟩
  refine (normAmp_weighted_le hv hr zero_le_one hR).trans ?_
  rw [one_mul]
  exact (normAmp_add_le hf (line_valid hE inverseQuantumRoot)).trans_eq
    (by rw [areaNormAmp_real_smul _ hE, abs_of_nonneg hInverseQuantumRoot])

private theorem areaIncoming_shift_commute (f : Amp) :
    weightedAmp (shiftAmp f) areaWickIncoming = shiftAmp (weightedAmp f areaWickIncoming) := by
  funext k i
  have hEven : areaWickIncoming (-k) = areaWickIncoming k := by simp [areaWickIncoming]
  by_cases hi : i = sc <;>
    simp only [weightedAmp, shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hi,
      ite_true, ite_false, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, hEven] <;> ring

private theorem areaIncoming_dilate {L : ℝ} (hL : 0 < L) (f : Amp) :
    weightedAmp (dilate L f) areaWickIncoming =
      L ^ (-1/8 : ℝ) • dilate L (weightedAmp f areaWickIncoming) := by
  have h (k : Space3) : areaWickIncoming k = L ^ (-1/8 : ℝ) * areaWickIncoming (L • k) := by
    unfold areaWickIncoming
    rw [norm_smul, Real.norm_of_nonneg hL.le, Real.mul_rpow hL.le (norm_nonneg _),
      ← mul_assoc, ← Real.rpow_add hL]
    norm_num
  funext k j
  have hc : (↑(areaWickIncoming k) : ℂ) =
      (↑(L ^ (-1/8 : ℝ)) : ℂ) * ↑(areaWickIncoming (L • k)) := by exact_mod_cast h k
  simp only [weightedAmp, dilate, Pi.smul_apply, Complex.real_smul]
  rw [hc]
  ring

private theorem areaIncoming_shift_price (c : Constants) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    let u := weightedAmp (frameRep (shift (dilate L f))) areaWickIncoming
    Amplitude u ∧ normAmp u ≤ 2 * L ^ (-1/8 : ℝ) *
      (normAmp f + (Real.sqrt c.hbar)⁻¹ * normAmp (toEnergy c f)) := by
  let g := weightedAmp f areaWickIncoming
  obtain ⟨hg, hp⟩ := areaIncoming_weighted_price c hf hE
  let Lp := L ^ (-1/8 : ℝ)
  have hLp : 0 ≤ Lp := Real.rpow_nonneg hL.le _
  have hgd : Amplitude (dilate L g) := dilate_valid hL hg
  have hv : Amplitude (weightedAmp (dilate L f) areaWickIncoming) := by
    rw [areaIncoming_dilate hL]
    exact line_valid hgd Lp
  have hSyn : weightedAmp (frameRep (shift (dilate L f))) areaWickIncoming =ᵐ[volume]
      frameRep (shift (weightedAmp (dilate L f) areaWickIncoming)) := by
    refine EventuallyEq.trans ?_ (shift_rep hv).symm
    rw [← areaIncoming_shift_commute]
    exact (shift_rep (dilate_valid hL hf)).mono fun k hk => by simp [weightedAmp, hk]
  refine ⟨amplitude_congr hSyn.symm (frameRep_real _).1, ?_⟩
  rw [norm_congr hSyn, frame_normAmp]
  refine (shift_bound hv).trans ?_
  rw [areaIncoming_dilate hL, areaNormAmp_real_smul _ hgd, abs_of_nonneg hLp,
    show normAmp (dilate L g) = normAmp g by simp only [normAmp, dilate_pair hL]]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * Lp by positivity)

/-- For a positive spatial dilation the two vacuum columns differ by the
actual Wick phase on the cut carrier. The constant is uniform over every
amplitude with the specified bare norm bound and finite half-energy. -/
theorem areaPhysicalWeyl_vacuum_error {c : Constants} {x : Realized c} (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    (hJ : x.J S.vac = S.vac) (w : Field x) :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      Amplitude (toEnergy c f) →
      ‖w.W (dilate L f) x.o - conjugate x.J (x.F.D (dilate L f)) x.o‖ ≤
        C * L ^ (-1/8 : ℝ) * (1 + normAmp f)^2 *
          (normAmp f + (Real.sqrt c.hbar)⁻¹ * normAmp (toEnergy c f)) := by
  obtain ⟨D, hD, hm⟩ := areaWick_moment_incoming A
  let C := 10 * D * |(-1 / c.hbar)|
  have hc : 0 < |(-1 / c.hbar)| := abs_pos.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  refine ⟨C, by dsimp [C]; positivity, fun {L} hL {f} hf hE => ?_⟩
  let F := dilate L f
  let d := shift F
  have hF : Amplitude F := dilate_valid hL hf
  have hdb : ‖d‖ ≤ 2 * normAmp f := by
    simpa only [d, F, normAmp, dilate_pair hL] using shift_bound hF
  obtain ⟨hIn, hPrice⟩ := areaIncoming_shift_price c hL hf hE
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rwa [hx] at h
  have hD' : x.F.D = S.displacement := by unfold Realized.F; rw [hx]; rfl
  change ‖w.W F x.o - conjugate x.J (x.F.D F) x.o‖ ≤ _
  rw [ho, ← hJ, QG.Scalar.Fields.field_action x A S b hx w hF, conjugate_apply,
    hD', A.W_apply, ← map_sub, LinearIsometryEquiv.norm_map,
    ← map_sub, LinearIsometryEquiv.norm_map]
  have hf₀ : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hE₀ : 0 ≤ normAmp (toEnergy c f) := Real.sqrt_nonneg _
  have hFac : 5 + 3 * ‖d‖ + ‖d‖^2 ≤ 5 * (1 + normAmp f)^2 := by
    calc
      _ ≤ 5 + 3 * (2 * normAmp f) + (2 * normAmp f)^2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (normAmp f)]
  calc
    _ ≤ Real.sqrt ((A.form d).moment b) * |(-1 / c.hbar)| := (A.form d).vac_bound S b _
    _ ≤ (D * normAmp (weightedAmp (frameRep d) areaWickIncoming) *
        (5 + 3 * ‖d‖ + ‖d‖^2)) * |(-1 / c.hbar)| :=
      mul_le_mul_of_nonneg_right (hm b d hIn) hc.le
    _ ≤ (D * (2 * L ^ (-1/8 : ℝ) *
        (normAmp f + (Real.sqrt c.hbar)⁻¹ * normAmp (toEnergy c f))) *
        (5 * (1 + normAmp f)^2)) * |(-1 / c.hbar)| := by
      change normAmp (weightedAmp (frameRep d) areaWickIncoming) ≤ _ at hPrice
      gcongr
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Laboratory
