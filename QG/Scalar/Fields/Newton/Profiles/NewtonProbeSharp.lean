import QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryProbe
import QG.Scalar.Fields.Newton.Profiles.NewtonProbeSquare
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Inverse-scale control of two applications of the physical commuting probe. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}

/-- The two probe insertions each contribute an inverse scale in the
comoving frame, while inverse dilation costs one scale on the input graph. -/
theorem newton_probe_square_sharp (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (h : Label)
    (hc : commutingShift h = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      let D := (w.Φ (responseProbe L (amplitude c.hbar h))).operator
      ∃ g k, Graph D u g ∧ Graph D g k ∧ ‖k‖ ≤ (C / L) * ‖y‖ := by
  let f := amplitude c.hbar h
  have hf : Amplitude f := amplitude_valid c.quantum h
  have hfW : Amplitude (weightAmp (labelWeight 1) f) := weighted_amplitude_valid 1 c.quantum h
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hf
  obtain ⟨K, hK, hLift⟩ := response_ordinary_half_energy_lift (c := c) S 1
  let P := K * normAmp (weightAmp (labelWeight 1) f)
  have hP : 0 ≤ P := mul_nonneg hK.le (Real.sqrt_nonneg _)
  refine ⟨P^2, sq_nonneg _, ?_⟩
  intro L hL u y hy
  dsimp only
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let T := (S.scaling L).trans x.J
  let R := responseProbe L f
  have hR : Amplitude R := line_valid (dilate_valid hL₀ hf) L⁻¹
  have hLine (v : x.H.E) (t : ℝ) :
      w.W (t • R) (T v) = T (S.displacement ((t * L⁻¹) • f) v) := by
    have hFactor : L * ((t * L⁻¹) * L⁻¹) = t * L⁻¹ := by
      rw [mul_comm L, mul_assoc, inv_mul_cancel₀ hL₀.ne', mul_one]
    have hLabel : (L * ((t * L⁻¹) * L⁻¹)) • dilate L f = t • R := by
      rw [hFactor]
      simp only [R, responseProbe, smul_smul]
    have hDil : dilate L ((t * L⁻¹) • f) = t • R := by
      simp only [R, responseProbe, smul_smul]
      funext k j
      simp only [dilate, Pi.smul_apply, Complex.real_smul]
      ring
    have hOrd := sharpReturn_firstKick_eq_ordinary A S B hx w h hc hL₀
      ((t * L⁻¹) * L⁻¹) (S.scaling L v)
    change w.W ((L * ((t * L⁻¹) * L⁻¹)) • dilate L f) (T v) =
      x.J (S.displacement ((L * ((t * L⁻¹) * L⁻¹)) • dilate L f) (S.scaling L v)) at hOrd
    rw [hLabel, ← hDil, ← S.scaling_displacement hL₀ (line_valid hf (t * L⁻¹))] at hOrd
    simpa only [hDil, T, LinearIsometryEquiv.trans_apply] using hOrd
  have hTransfer {v a : x.H.E} (ha : Graph X.operator v a) :
      Graph (w.Φ R).operator (T v) (T (L⁻¹ • a)) := by
    have hDeriv : HasDerivAt (fun t : ℝ => S.displacement (t • f) v) (Complex.I • a)
        (0 * L⁻¹) := by
      rw [zero_mul]
      exact (hX.2 _ _).mpr ha
    have hRescale : HasDerivAt (fun t : ℝ => S.displacement ((t * L⁻¹) • f) v)
        (Complex.I • (L⁻¹ • a)) 0 := by
      simpa only [id_eq, Function.comp_def, one_mul, smul_comm L⁻¹ Complex.I] using
        hDeriv.scomp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const L⁻¹)
    have hTransport := Cutoffs.fixedDerivative (unitaryOp T) hRescale
    change HasDerivAt _ (T (Complex.I • (L⁻¹ • a))) 0 at hTransport
    rw [map_smul] at hTransport
    exact ((w.physical R hR).2 _ _).mp
      (hTransport.congr_of_eventuallyEq (Eventually.of_forall (hLine v)))
  obtain ⟨a, ha, haN⟩ := sharpReturn_inverseScaling_power c S hL₀ zero_le_one hy
  have ha' : Graph ((S.fock c.hbar).energy.power ((1/2 : ℝ) + halfOrder))
      (T.symm u) a := by
    simpa only [T, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      show (1/2 : ℝ) + halfOrder = 1 by norm_num [halfOrder]] using ha
  have haBound : ‖a‖ ≤ L * ‖y‖ := by
    simpa only [max_eq_right hL, Real.rpow_one] using haN
  obtain ⟨g, hg, z, hz, hzN⟩ := hLift (1/2) (by norm_num) (by norm_num) hf hfW hX ha'
  have hz' : Graph ((S.fock c.hbar).energy.power (0 + halfOrder)) g z := by
    simpa only [zero_add] using hz
  obtain ⟨k, hk, q, hq, hqN⟩ := hLift 0 (by norm_num) (by norm_num) hf hfW hX hz'
  have hgPhysical := hTransfer hg
  rw [T.apply_symm_apply] at hgPhysical
  have hkScaled : Graph X.operator (L⁻¹ • g) (L⁻¹ • k) :=
    graphMem.mpr (X.operator.graph.smul_mem ((L⁻¹ : ℝ) : ℂ) (graphMem.mp hk))
  refine ⟨T (L⁻¹ • g), T (L⁻¹ • (L⁻¹ • k)), hgPhysical, hTransfer hkScaled, ?_⟩
  have hkq : k = q := (powerZero _ _ _).mp hq
  have hkN : ‖k‖ ≤ P * ‖z‖ := hkq.symm ▸ hqN
  have hkBound : ‖k‖ ≤ P * (P * (L * ‖y‖)) :=
    hkN.trans (mul_le_mul_of_nonneg_left (hzN.trans (mul_le_mul_of_nonneg_left haBound hP)) hP)
  have hInv : 0 ≤ L⁻¹ := (inv_pos.mpr hL₀).le
  simp only [T.norm_map, norm_smul, Real.norm_of_nonneg hInv]
  calc
    _ ≤ L⁻¹ * (L⁻¹ * (P * (P * (L * ‖y‖)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkBound hInv) hInv
    _ = (P^2 / L) * ‖y‖ := by field_simp [hL₀.ne']

end QG.Scalar.Fields
