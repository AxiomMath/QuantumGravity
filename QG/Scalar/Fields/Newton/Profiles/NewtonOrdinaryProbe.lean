import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! The macroscopic commuting probe on an ordinary comoving fitted column. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

variable {c : Constants} {x : Realized c}

/-- In the ordinary comoving fit, the displacement contributes its exact
character to a commuting macroscopic probe. The remaining field graph
costs inverse scale times the first ordinary energy graph before displacement. -/
theorem newton_ordinary_probe_graph (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (h : Label) (hc : commutingShift h = 0) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {v z : x.H.E},
      Graph ((S.fock c.hbar).energy.power 1) v z →
      ∀ {g : Amp}, Amplitude g → ∀ {q : ℂ}, ‖q‖ = 1 →
        let u := q • x.J (S.scaling L (S.displacement (L • g) v))
        let b := 2 * (pairAmp g (amplitude c.hbar h)).im
        ∃ y, Graph (w.Φ (responseProbe L (amplitude c.hbar h))).operator u y ∧
          ‖y - b • u‖ ≤ C / L * ‖z‖ := by
  let f := amplitude c.hbar h
  have hf : Amplitude f := amplitude_valid c.quantum h
  have hfW : Amplitude (weightAmp (labelWeight 1) f) := weighted_amplitude_valid 1 c.quantum h
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hf
  obtain ⟨K, hK, hPrice⟩ := marked_ordinary_stone_graph_price S c.quantum
  let C := K * normAmp (weightAmp (labelWeight 1) f)
  refine ⟨C, mul_nonneg hK.le (Real.sqrt_nonneg _), ?_⟩
  intro L hL v z hz g hg q hq u b
  let T := (S.scaling L).trans x.J
  let D := S.displacement (L • g)
  let R := responseProbe L f
  have hR : Amplitude R := line_valid (dilate_valid hL hf) L⁻¹
  obtain ⟨a, ha, haN⟩ := hPrice hf hfW hX hz
  have hPair : 2 * (pairAmp (L • g) f).im = L * b := by
    change 2 * (pairAmp ((L : ℂ) • g) f).im = L * b
    rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    dsimp only [b, f]
    ring
  have hDisplaced : Graph X.operator (D v) (D (a + (L * b) • v)) := by
    have hGraph := weyl_graph (W := S.displacement) (S.displacement_mul) (S.displacement_zero)
      hX hf (line_valid hg L) ha
    rw [hPair] at hGraph
    exact hGraph
  let a' := D (a + (L * b) • v)
  have hLine (t : ℝ) :
      w.W (t • R) (T (D v)) = T (S.displacement ((t * L⁻¹) • f) (D v)) := by
    have hFactor : L * ((t * L⁻¹) * L⁻¹) = t * L⁻¹ := by
      rw [mul_comm L, mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
    have hLabel : (L * ((t * L⁻¹) * L⁻¹)) • dilate L f = t • R := by
      rw [hFactor]
      simp only [R, responseProbe, smul_smul]
    have hDil : dilate L ((t * L⁻¹) • f) = t • R := by
      simp only [R, responseProbe, smul_smul]
      funext k j
      simp only [dilate, Pi.smul_apply, Complex.real_smul]
      ring
    have hOrd := sharpReturn_firstKick_eq_ordinary A S B hx w h hc hL
      ((t * L⁻¹) * L⁻¹) (S.scaling L (D v))
    change w.W ((L * ((t * L⁻¹) * L⁻¹)) • dilate L f) (T (D v)) =
      x.J (S.displacement ((L * ((t * L⁻¹) * L⁻¹)) • dilate L f) (S.scaling L (D v))) at hOrd
    rw [hLabel, ← hDil, ← S.scaling_displacement hL (line_valid hf (t * L⁻¹))] at hOrd
    simpa only [hDil, T, LinearIsometryEquiv.trans_apply] using hOrd
  have hDeriv : HasDerivAt (fun t : ℝ => S.displacement (t • f) (D v)) (Complex.I • a') (0 * L⁻¹) := by
    rw [zero_mul]
    exact (hX.2 _ _).mpr hDisplaced
  have hRescale : HasDerivAt (fun t : ℝ => S.displacement ((t * L⁻¹) • f) (D v))
      (Complex.I • (L⁻¹ • a')) 0 := by
    simpa only [id_eq, Function.comp_def, one_mul, smul_comm L⁻¹ Complex.I] using
      hDeriv.scomp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const L⁻¹)
  have hTransport : HasDerivAt
      (fun t : ℝ => T (S.displacement ((t * L⁻¹) • f) (D v)))
      (Complex.I • T (L⁻¹ • a')) 0 := by
    have h' := Cutoffs.fixedDerivative (unitaryOp T) hRescale
    change HasDerivAt _ (T (Complex.I • (L⁻¹ • a'))) 0 at h'
    rwa [map_smul] at h'
  have hGraph : Graph (w.Φ R).operator (T (D v)) (T (L⁻¹ • a')) :=
    ((w.physical R hR).2 _ _).mp (hTransport.congr_of_eventuallyEq (Eventually.of_forall hLine))
  let y := q • T (L⁻¹ • a')
  have hResult : Graph (w.Φ R).operator u y :=
    graphMem.mpr ((w.Φ R).operator.graph.smul_mem q (graphMem.mp hGraph))
  have hCenter : L⁻¹ • a' = L⁻¹ • D a + b • D v := by
    rw [show a' = D (a + (L * b) • v) from rfl, map_add, map_real_smul D D.continuous,
      smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hErr : y - b • u = q • T (L⁻¹ • D a) := by
    change q • T (L⁻¹ • a') - b • (q • T (D v)) = _
    simp only [hCenter, map_add, map_real_smul T T.continuous, smul_add, smul_comm q b,
      add_sub_cancel_right]
  refine ⟨y, hResult, ?_⟩
  rw [hErr, norm_smul, hq, one_mul, T.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    D.norm_map]
  exact (mul_le_mul_of_nonneg_left haN (inv_nonneg.mpr hL.le)).trans_eq (by
    dsimp only [C]
    rw [div_eq_mul_inv]
    ring)

end QG.Scalar.Fields
