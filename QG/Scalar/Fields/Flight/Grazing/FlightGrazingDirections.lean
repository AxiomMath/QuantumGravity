import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

/-! Compact bounds for the first and second solved directions along each unit parameter line. -/

noncomputable section

namespace QG.Scalar.Fields

open Set Filter ScalarModel ScalarModel.Null Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingDatePairs
open scoped Topology ContDiff
open private candidateLine_hasDerivAt candidateLine_local from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_grazing_directions {c : Constants} (F : EinsteinFlow c)
    {z : Param → Amp} {O : Set Param} {D : ℝ} (hO : IsOpen O)
    (hY : ∀ p ∈ O ×ˢ Ioo (-D) D, SmoothEnergy (F.flow (z p.1) p.2))
    (cY : ∀ m, ContDiffOn ℝ 3 (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2))
      (O ×ˢ Ioo (-D) D))
    {K : Set (Param × ℝ)} (hK : IsCompact K) (hin : K ⊆ O ×ˢ Ioo (-D) D) :
    ∃ M ≥ (1:ℝ), ∀ a : Param, ‖a‖ = 1 →
    ∃ (Y : SolvedDirection F z O D a) (d : Param × ℝ → Amp),
      ∀ p ∈ K, xNorm 3 (Y.value p) ≤ M ∧ SmoothEnergy (d p) ∧ xNorm 3 (d p) ≤ M ∧
        HasDerivAt (fun h : ℝ => coordinates 2 (Y.value (p.1 + h • a,p.2)))
          (coordinates 2 (d p)) 0 := by
  let U := O ×ˢ Ioo (-D) D
  let g := fun p : Param × ℝ => coordinates 3 (F.flow (z p.1) p.2)
  have hU : IsOpen U := hO.prod isOpen_Ioo
  have cg : ContDiffOn ℝ 3 g U := cY 3
  have c₁ := cg.fderiv_of_isOpen (m := 2) hU (by decide)
  have c₂ := c₁.fderiv_of_isOpen (m := 1) hU (by decide)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (c₁.continuousOn.mono hin)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (c₂.continuousOn.mono hin)
  let C := Real.sqrt (Fintype.card Component)
  refine ⟨max 1 (C * max B₁ B₂), le_max_left _ _, ?_⟩
  intro a ha
  have ha' : ‖(a, (0 : ℝ))‖ = 1 := by simp [Prod.norm_def, ha]
  have eval_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Param × ℝ →L[ℝ] E) : ‖A (a,0)‖ ≤ ‖A‖ := by
    simpa only [ha', mul_one] using A.le_opNorm (a, (0 : ℝ))
  obtain ⟨Y, _, d, hd, hderiv⟩ := solved_directions_of_joint F hO hY cY a a
  have hline (β : Param) (q : ℝ) :
      HasDerivAt (fun h : ℝ => (β + h • a,q)) (a,0) 0 :=
    (candidateLine_hasDerivAt β a).prodMk (hasDerivAt_const 0 q)
  have hcoord (β : Param) (hβ : β ∈ O) (q : ℝ) (hq : q ∈ Ioo (-D) D) :
      coordinates 3 (Y.value (β,q)) = fderiv ℝ g (β,q) (a,0) := by
    have hp : (β,q) ∈ U := ⟨hβ,hq⟩
    have hdiff := (cg.differentiableOn (by decide) _ hp).differentiableAt (hU.mem_nhds hp)
    have hder : HasDerivAt (fun h : ℝ => coordinates 3 (F.flow (z (β + h • a)) q))
        (fderiv ℝ g (β,q) (a,0)) 0 := by
      have h := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline β q) (by simp)
      simpa only [Function.comp_def, g] using h
    exact (Y.derivative β hβ q hq 3).unique hder
  refine ⟨Y, d, ?_⟩
  rintro ⟨β,q⟩ hp
  have hpU : (β,q) ∈ U := hin hp
  have hβ : β ∈ O := hpU.1
  have hq : q ∈ Ioo (-D) D := hpU.2
  have hdiff := (c₁.differentiableOn (by decide) _ hpU).differentiableAt (hU.mem_nhds hpU)
  have hder := (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline β q) (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) (a,0))
  have hdcoord : coordinates 3 (d (β,q)) = fderiv ℝ (fderiv ℝ g) (β,q) (a,0) (a,0) := by
    apply (hderiv β hβ q hq 3).unique
    apply (hder.congr_deriv (by simp)).congr_of_eventuallyEq
    obtain ⟨ρ, hρ, hlocal⟩ := candidateLine_local hO hβ a
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with h hh
    exact hcoord _ (hlocal hh) q hq
  have price {w : Amp} (hw : SmoothEnergy w) (hcoordBound : ‖coordinates 3 w‖ ≤ max B₁ B₂) :
      xNorm 3 w ≤ max 1 (C * max B₁ B₂) :=
    (xNorm_le_coordinates (hw 3)).trans
      ((mul_le_mul_of_nonneg_left hcoordBound (Real.sqrt_nonneg _)).trans (le_max_right _ _))
  refine ⟨price (Y.smooth _ hpU) ?_, hd _ hpU, price (hd _ hpU) ?_, hderiv β hβ q hq 2⟩
  · rw [hcoord β hβ q hq]
    exact (eval_le _).trans ((hB₁ _ hp).trans (le_max_left _ _))
  · rw [hdcoord]
    exact (eval_le _).trans ((eval_le _).trans ((hB₂ _ hp).trans (le_max_right _ _)))

end QG.Scalar.Fields
