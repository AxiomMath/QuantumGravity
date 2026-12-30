import QG.Scalar.Integration.SlowRows.RegisteredSlowShape

/-! Compact parameters and joint smoothness for the normalized creation coefficient. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson
open private shapeSymbol shapeSymbol_contDiffAt weightedRadius
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private radialProfile radialProfile_smooth apertureProfile apertureProfile_smooth
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

set_option autoImplicit false

theorem slow_shape_compact : IsCompact slowShapeRange := by
  let box (b : ℝ) : Set (Fin 3 → ℝ) := univ.pi fun _ => Icc 0 b
  let sumOne : Set SlowShapeParameters := {w | (∑ j, w.1 j) = 1}
  have hBox (b : ℝ) : IsCompact (box b) := isCompact_univ_pi fun _ => isCompact_Icc
  have hSum : IsClosed sumOne :=
    isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst)
      continuous_const
  have hRange : slowShapeRange = (box 1 ×ˢ (box 4 ×ˢ box 2)) ∩ sumOne := by
    ext w
    simp only [slowShapeRange, box, sumOne, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ_pi]
    tauto
  rw [hRange]
  exact ((hBox 1).prod ((hBox 4).prod (hBox 2))).inter_right hSum

/-- The normalized coefficient is smooth in the ambient parameters and momenta
at every allowed parameter, including at a vanishing leg. -/
theorem slow_shape_smooth (c : Constants) (cut : ShearCut) (a : Spins 3)
    (w : SlowShapeParameters) (hw : w ∈ slowShapeRange) (p : Shell 3) :
    ContDiffAt ℝ ∞ (fun x : SlowShapeParameters × Shell 3 => slowShape c cut a x.1 x.2) (w, p) := by
  let apertureArg (j : Fin 3) (x : SlowShapeParameters × Shell 3) : Space3 :=
    x.1.2.2 j • x.2 j
  have hApertureArg (j : Fin 3) : ContDiffAt ℝ ∞ (apertureArg j) (w, p) := by
    unfold apertureArg
    fun_prop
  by_cases hp : ∃ j, p j = 0
  · obtain ⟨j, hj⟩ := hp
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hSmall : ‖apertureArg j (w, p)‖ < 1 := by simp [apertureArg, hj]
    filter_upwards [(hApertureArg j).continuousAt.norm.eventually_lt continuousAt_const hSmall]
      with x hx
    have hZero : apertureProfile cut (apertureArg j x) = 0 := by
      simp only [apertureProfile, cut.step.2.1 _ hx.le, Complex.ofReal_zero]
    have hProd : (∏ i, apertureProfile cut (apertureArg i x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hZero
    unfold slowShape
    change _ * (∏ i, apertureProfile cut (apertureArg i x)) * _ * _ = _
    rw [hProd, mul_zero, zero_mul, zero_mul]
  · have hz (j : Fin 3) : p j ≠ 0 := fun hj => hp ⟨j, hj⟩
    have hNonneg (j : Fin 3) : 0 ≤ w.1 j := (hw.1 j).1
    have hSum : 0 < ∑ j, w.1 j := by simpa only [hw.2.1] using (zero_lt_one : (0 : ℝ) < 1)
    obtain ⟨j, hj, hWeight⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => hNonneg j).mp hSum
    have hRadius : 0 < weightedRadius (w.1, -p) := by
      unfold weightedRadius
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hNonneg i) (norm_nonneg _))
        ⟨j, hj, mul_pos hWeight (norm_pos_iff.mpr (neg_ne_zero.mpr (hz j)))⟩
    have hShapeArg : ContDiffAt ℝ ∞
        (fun x : SlowShapeParameters × Shell 3 => (x.1.1, -x.2)) (w, p) := by
      fun_prop
    have hShape := (shapeSymbol_contDiffAt c a (fun j => neg_ne_zero.mpr (hz j))
      hRadius.ne').comp (w, p) hShapeArg
    have hRadialArg : ContDiffAt ℝ ∞
        (fun x : SlowShapeParameters × Shell 3 => fun j => x.1.2.1 j • x.2 j) (w, p) := by
      apply contDiffAt_pi.mpr
      intro j
      fun_prop
    have hRadial := (radialProfile_smooth cut).contDiffAt.comp (w, p) hRadialArg
    have hAperture : ContDiffAt ℝ ∞ (fun x => ∏ j, apertureProfile cut (apertureArg j x))
        (w, p) := contDiffAt_prod fun j _ =>
      (apertureProfile_smooth cut).contDiffAt.comp (w, p) (hApertureArg j)
    exact ((hRadial.mul hAperture).mul hShape).mul contDiffAt_const

end QG.Scalar.Integration.RegisteredSplitting
