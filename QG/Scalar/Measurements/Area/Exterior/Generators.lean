import QG.Scalar.Measurements.Area.Exterior.Readout
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Physical generators and tests for the infrared moment projection. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open QG.Scalar.Records QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

set_option maxHeartbeats 1000000

open private axisWrite from QG.Scalar.Measurements.Area.Exterior.Coordinates
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum

local instance : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

/-- Insert the normalized radial moment in one angular row. -/
def whiteMomentGenerator (β : ℝ) (j : ModeIndex) (k : ℕ) : realFrameSpace :=
  whiteRadialEquiv.symm (lp.single 2 j (radialMoment β k))

theorem whiteMomentGenerator_rows (β : ℝ) (j : ModeIndex) (k : ℕ) :
    whiteRadialEquiv (whiteMomentGenerator β j k) = lp.single 2 j (radialMoment β k) :=
  whiteRadialEquiv.apply_symm_apply _

/-- The generator in physical Cartesian momentum, with the phase determined by
the date-zero tip chart and the real slot axis. -/
theorem whiteMomentGenerator_frameRep (β : ℝ) (j : ModeIndex) (k : ℕ) :
    frameRep (whiteMomentGenerator β j k) =ᵐ[volume] fun p i =>
      if ‖p‖ ≤ β then
        ((‖p‖ ^ k / Real.sqrt ‖p‖ : ℝ) : ℂ) * (Complex.I * whiteSlotAxis j) *
          (angularFiber modes j (‖p‖⁻¹ • p) i : ℂ)
      else 0 := by
  let g := whiteMomentGenerator β j k
  let v := whiteScreenInclusion g
  let f := (axisWrite j).compLp (radialMoment β k)
  have hRows : areaEnclosureScreenCoordinates 0 v = lp.single 2 j f := by
    refine lp.ext (funext fun l => Lp.ext ?_)
    have hRead := whiteRadial_screen g l
    rw [← whiteRadialEquiv_apply, whiteMomentGenerator_rows] at hRead
    by_cases hl : l = j
    · subst l
      simp only [lp.single_apply_self] at hRead ⊢
      exact hRead.trans ((axisWrite j).coeFn_compLp' (radialMoment β k)).symm
    · rw [lp.single_apply_ne _ _ _ hl] at hRead ⊢
      filter_upwards [hRead, Lp.coeFn_zero ℝ 2 areaRadialMeasure,
        Lp.coeFn_zero ℂ 2 areaRadialMeasure] with p hp hr hc
      change areaEnclosureScreenCoordinates 0 (whiteScreenInclusion g) l p = _
      simp only [hp, hr, hc, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
  have hTip : areaEnclosureScreenPolar 0 v = areaTipCoordinates.symm (lp.single 2 j f) := by
    apply areaTipCoordinates.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hRows
  have hF : (f : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      whiteSlotAxis j * (if p.val ≤ β then (p.val ^ k * Real.sqrt p.val : ℝ) else 0 : ℝ) := by
    filter_upwards [(axisWrite j).coeFn_compLp' (radialMoment β k), radialMoment_ae β k] with p hp hr
    rw [show f p = whiteSlotAxis j * (radialMoment β k p : ℂ) from hp, hr]
  apply ae_cart_of_ae_polar
  have hLift := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae hF
  filter_upwards [areaEnclosureScreenPolar_ae 0 v, areaTipCoordinates_symm_single_ae j f, hLift]
    with q hChart hSingle hRad
  have hq : (areaEnclosureScreenPolar 0 v : AreaTipLp) q =
      (areaTipCoordinates.symm (lp.single 2 j f) : AreaTipLp) q :=
    congrArg (fun u : areaTipScreen => (u : AreaTipLp) q) hTip
  have hp := hChart.symm.trans (hq.trans hSingle)
  have hn : q.2.val⁻¹ • polarPoint q = q.1.val := by
    rw [show polarPoint q = q.2.val • q.1.val from rfl, smul_smul,
      inv_mul_cancel₀ (ne_of_gt q.2.property), one_smul]
  funext i
  have he := congrArg (fun w : RealFrameFibre => w i) hp
  rw [areaEnclosureTipChart_apply] at he
  simp only [freeFlight, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    PiLp.smul_apply] at he
  change (-Complex.I * (q.2.val : ℂ)) * frameRep g (polarPoint q) i =
    f q.2 * (angularFiber modes j q.1.val i : ℂ) at he
  have hP : (q.2.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt q.2.property)
  have hS : (Real.sqrt q.2.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 q.2.property))
  have hSquare : (Real.sqrt q.2.val : ℂ)^2 = (q.2.val : ℂ) := by
    exact_mod_cast Real.sq_sqrt q.2.property.le
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hP)
  rw [he, tip_polar_radius, hn]
  change f q.2 = _ at hRad
  rw [hRad]
  by_cases hb : q.2.val ≤ β
  · simp only [ite_eq_left hb, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [hS]
    rw [← hSquare]
    ring_nf
    simp [Complex.I_sq]
  · simp [hb]

set_option backward.isDefEq.respectTransparency false in
theorem whiteMomentGenerator_inner (β : ℝ) (j : ModeIndex) (k : ℕ) (u : realFrameSpace) :
    ⟪whiteMomentGenerator β j k, u⟫_ℝ = ⟪radialMoment β k, whiteRadialEquiv u j⟫_ℝ := by
  rw [← whiteRadialEquiv.inner_map_map, whiteMomentGenerator_rows, lp.inner_eq_tsum, tsum_eq_single j]
  · simp only [lp.single_apply_self]
  · intro l hl
    rw [lp.single_apply_ne _ _ _ hl, inner_zero_left]

theorem whiteMomentProjection_generator {β : ℝ} {M k : ℕ} {j : ModeIndex}
    (hj : momentRow M j) (hk : k ≤ M) :
    whiteMomentProjection β M (whiteMomentGenerator β j k) = whiteMomentGenerator β j k := by
  apply whiteRadialEquiv.injective
  refine lp.ext (funext fun l => ?_)
  rw [whiteMomentProjection_coordinate, whiteMomentGenerator_rows]
  by_cases hl : l = j
  · subst l
    simp only [hj, ite_true, lp.single_apply_self, radialMomentProjection]
    exact Submodule.starProjection_eq_self_iff.mpr (radialMoment_mem hk)
  · rw [lp.single_apply_ne _ _ _ hl, map_zero, ite_self]

theorem whiteMomentProjection_eq_zero_iff (β : ℝ) (M : ℕ) (u : realFrameSpace) :
    whiteMomentProjection β M u = 0 ↔
      ∀ j, momentRow M j → ∀ k ≤ M, ⟪whiteMomentGenerator β j k, u⟫_ℝ = 0 := by
  constructor
  · intro h j hj k hk
    rw [← whiteMomentProjection_generator (β := β) hj hk, whiteMomentProjection_inner, h,
      inner_zero_right]
  · intro h
    apply whiteRadialEquiv.injective
    rw [map_zero]
    refine lp.ext (funext fun j => ?_)
    rw [whiteMomentProjection_coordinate]
    change (if momentRow M j then radialMomentProjection β M (whiteRadialEquiv u j) else 0) = 0
    split_ifs with hj
    · refine (Submodule.starProjection_apply_eq_zero_iff (K := radialMomentSpace β M)).mpr ?_
      apply (Submodule.mem_orthogonal _ _).mpr
      intro v hv
      apply Submodule.span_induction (p := fun w _ => ⟪w, whiteRadialEquiv u j⟫_ℝ = 0)
        _ _ _ _ hv
      · rintro _ ⟨k, rfl⟩
        exact (whiteMomentGenerator_inner β j k u).symm.trans (h j hj k (Nat.le_of_lt_succ k.isLt))
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro a b _ hb
        rw [real_inner_smul_left b (whiteRadialEquiv u j) a, hb, mul_zero]
    · rfl

private theorem exists_inner_of_functional {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] ℝ) :
    ∃ a : E, ∀ v, ⟪a, v⟫_ℝ = L v :=
  ⟨(InnerProductSpace.toDual ℝ E).symm L, fun _ => InnerProductSpace.toDual_symm_apply⟩

private theorem apply_momentProjection_eq_zero_of_generator
    (β : ℝ) (M : ℕ) (L : realFrameSpace →L[ℝ] ℝ)
    (hL : ∀ j, momentRow M j → ∀ k ≤ M, L (whiteMomentGenerator β j k) = 0)
    (u : realFrameSpace) : L (whiteMomentProjection β M u) = 0 := by
  obtain ⟨a, hDual⟩ := exists_inner_of_functional L
  have ha : whiteMomentProjection β M a = 0 := by
    apply (whiteMomentProjection_eq_zero_iff β M a).mpr
    intro j hj k hk
    rw [real_inner_comm, hDual]
    exact hL j hj k hk
  calc
    _ = ⟪a, whiteMomentProjection β M u⟫_ℝ := (hDual _).symm
    _ = ⟪whiteMomentProjection β M a, u⟫_ℝ := (whiteMomentProjection_inner β M a u).symm
    _ = 0 := by rw [ha, inner_zero_left]

/-- Testing the retained moment generators determines the restriction
of a continuous bilinear form to the range of the full moment projector. -/
theorem whiteMomentProjection_bilinear_eq_zero_iff (β : ℝ) (M : ℕ)
    (B : realFrameSpace →L[ℝ] realFrameSpace →L[ℝ] ℝ) :
    (∀ u v, B (whiteMomentProjection β M u) (whiteMomentProjection β M v) = 0) ↔
      (∀ i, momentRow M i → ∀ k ≤ M, ∀ j, momentRow M j → ∀ l ≤ M,
        B (whiteMomentGenerator β i k) (whiteMomentGenerator β j l) = 0) := by
  constructor
  · intro h i hi k hk j hj l hl
    simpa only [whiteMomentProjection_generator hi hk, whiteMomentProjection_generator hj hl] using
      h (whiteMomentGenerator β i k) (whiteMomentGenerator β j l)
  · intro h u v
    apply apply_momentProjection_eq_zero_of_generator β M (B (whiteMomentProjection β M u)) _ v
    intro j hj l hl
    let A := (ContinuousLinearMap.apply ℝ ℝ (whiteMomentGenerator β j l)).comp B
    exact apply_momentProjection_eq_zero_of_generator β M A
      (fun i hi k hk => h i hi k hk j hj l hl) u

end QG.Scalar.Measurements.Area.Exterior
