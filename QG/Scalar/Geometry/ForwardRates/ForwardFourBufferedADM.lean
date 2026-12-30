import QG.Scalar.Geometry.ForwardRates.ForwardFourNativeADM
import QG.Scalar.Geometry.ForwardRates.ForwardFourTaylorRows
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerOverlap
import QG.Scalar.Geometry.MassVariation.MixedCompactGraph

/-! Exact native generator readout on a buffered launch in the small
order-six neighbourhood, through a single completed order-four graph. -/

noncomputable section
open Set Metric MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private aux_eq_of_slots from QG.Scalar.Geometry.MassVariation.MassRayScalarStrongBall
open private phaseFourAuxiliary_zero from QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem phaseFourAuxiliary_eq_of_slot_difference (a b : Aux)
    (p : Phase) (z : AuxiliarySlot → ScalarCompletion 4)
    (hz : ∀ q x, dirichletValue 2 (z q) x =
      auxiliarySlot b q x - auxiliarySlot a q x) :
    phaseFourAuxiliary a (p,z) = b := by
  apply aux_eq_of_slots
  intro q x
  rw [phaseFourAuxiliary_slot, fourAuxiliaryIncrement_slot, Pi.add_apply, hz]
  abel

private theorem phaseFour_smooth_of_slot_difference {y Y : Amp} {a b : Aux}
    (ha : Energy.Stationary units y 0 a) (hb : Energy.Stationary units Y 0 b)
    (p : Phase) (z : AuxiliarySlot → ScalarCompletion 4)
    (hz : ∀ q x, dirichletValue 2 (z q) x =
      auxiliarySlot b q x - auxiliarySlot a q x) :
    PhaseFourSmoothAuxiliary (p,z) := by
  intro q m
  rw [fourAuxiliaryIncrement_slot, funext (hz q)]
  exact ((hb.regular _ (auxiliarySlot_mem b q)).1 m).sub
    ((ha.regular _ (auxiliarySlot_mem a q)).1 m)

/-- At a compact family of dates the native tensor and scalar velocity
rows agree with the actual selected solver on a uniform order-six ball,
while the composed velocity is twice differentiable in the completed
order-four free input with uniform derivative bounds. -/
theorem continuation_phaseFour_graph_nativeADM_on_selected_ball
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ),
      ∃ Z : K → Phase → AuxiliarySlot → ScalarCompletion 4,
      ∃ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
      UniformFrechetBounds 2 (ball 0 r) Z ∧ (∀ t, Z t 0 = 0) ∧
      UniformFrechetBounds 2 (ball 0 r) F ∧
      ∀ (t : K) Y, SmoothEnergy Y → xNorm 6 (Y - A.y t) < ε →
        let p := coordinates 4 (Y - A.y t)
        p ∈ ball (0 : Phase) r ∧
        phaseFourAuxiliary (A.a t) (p, Z t p) = A.solve t Y ∧
        PhaseFourNativeADMRows (F t p) Y (A.solve t Y) := by
  classical
  obtain ⟨R,hR,r₀,hr₀,ρ,hρ,_,_,G,Z,_,hZ,hZero,_,_,hWeak⟩ :=
    radial_forward_orderFour_stationary_graph_uniform A hK
  obtain ⟨s,hs,V,_,_,hV,hRead⟩ := continuation_phaseFour_nativeADM_uniform A hK 2
  obtain ⟨S,hS,hBound⟩ := hZ.bounds
  have hLip (t : K) : LipschitzOnWith ⟨S,hS⟩ (Z t) (ball 0 r₀) := by
    apply (convex_ball (0 : Phase) r₀).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => ((hZ.smooth t).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    · intro x hx
      have h := hBound t x hx 1 (by decide)
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, norm_iteratedFDeriv_one] at h
      exact h
  let r := min r₀ (s / (S + 1))
  have hr : 0 < r := lt_min hr₀ (div_pos hs (by positivity))
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hMap (t : K) (x : Phase) (hx : x ∈ ball (0 : Phase) r) :
      (x, Z t x) ∈ ball (0 : StrongPhaseFourParameter) s := by
    have hb := hLip t |>.dist_le_mul x (ball_subset_ball hr₁ hx) 0 (mem_ball_self hr₀)
    rw [hZero, dist_zero_right, dist_zero_right] at hb
    have hx' := mem_ball_zero_iff.mp hx
    have hPrice : ‖x‖ * (S + 1) < s :=
      (lt_div_iff₀ (by positivity : 0 < S+1)).mp (hx'.trans_le (min_le_right _ _))
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by nlinarith [norm_nonneg x], by change ‖Z t x‖ ≤ S * ‖x‖ at hb; nlinarith [norm_nonneg x]⟩
  have hZr : UniformFrechetBounds 2 (ball 0 r) Z := by
    refine ⟨fun t => (hZ.smooth t).mono (ball_subset_ball hr₁), S,hS,?_⟩
    intro t x hx k hk
    have hx₀ := ball_subset_ball hr₁ hx
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
    have h := hBound t x hx₀ k hk
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx₀] at h
  let F (t : K) (x : Phase) := V t (x, Z t x)
  have hF : UniformFrechetBounds 2 (ball 0 r) F :=
    hZr.graph.comp_family hV isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
      (fun t _ hx => hMap t _ hx)
  obtain ⟨e,he,L,hSelected⟩ := continuation_selected_mixed_compact A hK 0
  let D := dirichletForget (show 4 ≤ 6 by decide)
  let C := ‖D‖ * (L : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε := min e (min r (ρ / (C + 1)))
  have hε : 0 < ε := lt_min he (lt_min hr (div_pos hρ (by positivity)))
  refine ⟨ε,hε,r,hr,Z,F,hZr,hZero,hF,fun t Y hY hNear => ?_⟩
  let y := A.y t
  let a := A.a t
  let b := A.solve t Y
  let p := coordinates 4 (Y-y)
  have hy : SmoothEnergy y := (A.lift t).2.1
  have ha : Energy.Stationary units y 0 a := (A.lift t).2.2.2.2.2.1
  have hΔ : X 6 (Y-y) := x_sub (hY 6) (hy 6)
  have hp : ‖p‖ ≤ xNorm 6 (Y-y) :=
    (coordinates_norm_le_xNorm (x_sub (hY 4) (hy 4))).trans
      (lower_X (by decide : 4 ≤ 6) hΔ).2
  have hpBall : p ∈ ball (0 : Phase) r := mem_ball_zero_iff.mpr
    (hp.trans_lt (hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hCoord : coordinates 4 y + p = coordinates 4 Y := by
    dsimp only [p]
    rw [coordinates_sub (hY 4) (hy 4)]
    abel
  obtain ⟨U,_,_,_,_,hU⟩ := hSelected t
  let q₆ := coordinates 6 Y - coordinates 6 y
  obtain ⟨hUeq,hb,hUBound⟩ := hU Y hY (hNear.trans_le (min_le_left _ _))
  let u (q : AuxiliarySlot) : ScalarCompletion 4 := D (U q₆ q)
  have huBound : ‖u‖ ≤ C * xNorm 6 (Y-y) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (xNorm_nonneg _ _))).mpr
    intro q
    change ‖D (U q₆ q)‖ ≤ _
    exact (D.le_opNorm _).trans <| by
      change _ ≤ (‖D‖ * (L : ℝ)) * xNorm 6 (Y-y)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (U q₆) q).trans hUBound) D.opNorm_nonneg
  have hu : u ∈ closedBall 0 ρ := by
    rw [mem_closedBall_zero_iff]
    apply huBound.trans
    have hh := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp
      (hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [xNorm_nonneg 6 (Y-y)]
  have hRep (q : AuxiliarySlot) (x : Space3) :
      dirichletValue 2 (u q) x = auxiliarySlot b q x - auxiliarySlot a q x := by
    change dirichletValue 2 (dirichletForget _ (U q₆ q)) x = _
    rw [lower_dirichletValue_forget (show 2 ≤ 4 by decide)]
    have hh := congrArg (fun c => auxiliarySlot c q x) hUeq
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot, Pi.add_apply] at hh
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hh)
  have hEq := phaseFourAuxiliary_eq_of_slot_difference a b p u hRep
  have hGraph : Z t p = u := by
    apply (hWeak t p (ball_subset_ball hr₁ hpBall) u hu Y hY hCoord).mpr
    rw [hEq]
    exact stationary_compact_weak_zero hb hY
  have hExact : phaseFourAuxiliary a (p,Z t p) = b := by rw [hGraph, hEq]
  have hSmooth : PhaseFourSmoothAuxiliary (p,Z t p) := by
    rw [hGraph]
    exact phaseFour_smooth_of_slot_difference ha hb p u hRep
  refine ⟨hpBall,hExact,?_⟩
  change PhaseFourNativeADMRows (V t (p,Z t p)) Y b
  rw [← hExact]
  exact (hRead t (p,Z t p) (hMap t p hpBall) hSmooth Y hY hCoord).1

/-- On the literal buffered flow the same datewise graph supplies the
native order-three ADM rows at every date in the order-six neighbourhood.
The entrance radius and the derivative bounds are uniform over the
compact date set. -/
theorem radial_forward_buffered_phaseFour_nativeADM
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ d > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ),
      ∃ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
      UniformFrechetBounds 2 (ball 0 r) F ∧
      ∀ t₀ ∈ K, ∀ Y₀, admissible (A.y t₀) d Y₀ →
        let Y (t : K) := A.flow t₀ t Y₀
        ∀ t : K, xNorm 6 (Y t - A.y t) < ε →
          let p := coordinates 4 (Y t - A.y t)
          p ∈ ball (0 : Phase) r ∧
          PhaseFourNativeADMRows (F t p) (Y t) (A.solve t (Y t)) := by
  obtain ⟨ε,hε,r,hr,Z,F,_,_,hF,hExact⟩ :=
    continuation_phaseFour_graph_nativeADM_on_selected_ball A hK
  obtain ⟨I,_,_,hKI,_,_,_,d₀,_,d,hd,_,_,_,_,hMove⟩ := A.moves K hK
  refine ⟨d,hd,ε,hε,r,hr,F,hF,fun t₀ ht₀ Y₀ hY₀ t hNear => ?_⟩
  have hSlab := ((hMove t₀ ht₀).2.2.2.1 Y₀ hY₀).2
  obtain ⟨hp,_,hRead⟩ := hExact t (A.flow t₀ t Y₀) (hSlab.2 t (hKI t.2)).1.1 hNear
  exact ⟨hp,hRead⟩

end QG.Scalar.Geometry.Dirichlet
