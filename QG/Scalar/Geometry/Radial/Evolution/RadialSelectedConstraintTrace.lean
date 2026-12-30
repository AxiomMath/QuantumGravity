import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintTraceFlow
import QG.Scalar.Geometry.Radial.Evolution.RadialFourierSmoothTrace
import QG.Scalar.Geometry.Radial.Evolution.RadialPlaneDirichletTrace

/-! Higher positive-radius traces of the fixed-scale selected scalar solve. -/

noncomputable section
open Filter Set
open scoped ContDiff BoundedContinuousFunction Topology

namespace QG.Scalar.Geometry.Dirichlet

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open private norm_radialPoint_of_pos partialD_axis_eq_deriv from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement
open private partialD_dilation dilatedEnergy_inv from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The Dirichlet representatives of the actual fixed-scale selected
branch determine the Cⁿ initial data at every positive radius. Smooth
physical scalar forcing and the constraint ODE give the same Cⁿ order
jointly with radius. One entrance width serves every finite plane and
positive scale at the fixed date and requested order. -/
theorem continuation_selected_native_trace_plane_order
    (A : Canonical.BH.Continuation g J) (t : ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) {C : ℕ → ℝ}
    (chart : Canonical.BH.onBranch (A.y t) (A.a t) 6 d C (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] {I : Set X}, IsOpen I →
      ∀ (q : X → Amp) (ψ : X → ℝ → ℝ) {L : ℝ}, 0 < L →
      let Y (x : X) := dilatedEnergy L⁻¹ (toEnergy units (q x))
      let a (x : X) := dilatedSolve L (A.solve t) (toEnergy units (q x))
      (∀ x ∈ I, radialScalar (q x) ∧ regularSolve (q x) (a x) (ψ x)) →
      (∀ x ∈ I, SmoothEnergy (Y x) ∧ ScalarOnly (Y x) ∧ xNorm 6 (Y x - A.y t) < ε) →
      ContDiffOn ℝ n (fun x => coordinates 6 (Y x)) I →
      (∀ m, ContDiffOn ℝ ∞ (fun x => coordinates m (toEnergy units (q x))) I) →
      ContDiffOn ℝ n (Function.uncurry ψ) (I ×ˢ Ioi 0) ∧
      ContDiffOn ℝ n (fun p : X × ℝ => angularCurvature (q p.1) (a p.1) p.2) (I ×ˢ Ioi 0) := by
  obtain ⟨ε, hε, _, hDir⟩ := continuation_selected_scalar_plane_dirichlet A t n hd chart
  refine ⟨ε, hε, ?_⟩
  intro X _ _ _ I hI q ψ L hL Y a hSolve hY hCoord hEnergy
  obtain ⟨W, hW, hRep⟩ := hDir Y hY hCoord
  let K : Set (X × ℝ) := I ×ˢ Ioi 0
  have hSol (x : X) (hx : x ∈ I) : regularSolve (q x) (a x) (ψ x) ∧
      ScalarOnly (toEnergy units (q x)) ∧ radialScalar (q x) := by
    obtain ⟨hRad, hs⟩ := hSolve x hx
    have hSc := dilatedEnergy_scalarOnly hL.ne' (hY x hx).2.1
    rw [show dilatedEnergy L (Y x) = toEnergy units (q x) from dilatedEnergy_inv hL _] at hSc
    exact ⟨hs, hSc, hRad⟩
  let point (r : ℝ) := L⁻¹ • radialPoint r
  have hPoint : Continuous point := continuous_id.smul continuous_const |>.const_smul L⁻¹
  have evaluate (B : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] BoundedField) :
      ContinuousOn (fun p : X × ℝ => B (W p.1) (point p.2)) K ∧
        ∀ r : ℝ, ContDiffOn ℝ n (fun x => B (W x) (point r)) I := by
    have hB := B.continuous.comp_continuousOn hW.continuousOn
    refine ⟨(hB.comp continuous_fst.continuousOn (fun _ hp => hp.1)).eval
      (hPoint.comp continuous_snd).continuousOn, fun r => ?_⟩
    exact ((BoundedContinuousFunction.evalCLM ℝ (point r)).comp B).contDiff.comp_contDiffOn hW
  let slot (j : AuxiliarySlot) : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] ScalarCompletion 6 :=
    ContinuousLinearMap.proj j
  let H (p : X × ℝ) := (1 : ℝ) + (a p.1).1.1 (radialPoint p.2)
  have hH (p : X × ℝ) (hp : p ∈ K) : H p = ψ p.1 p.2 ^ 4 := by
    have hv := ((hSol p.1 hp.1).1.2.2.1 (radialPoint p.2)).2.1
    dsimp only at hv
    rw [norm_radialPoint_of_pos hp.2] at hv
    dsimp only [H]
    rw [hv]
    ring
  have hPos (p : X × ℝ) (hp : p ∈ K) : 0 < ψ p.1 p.2 := by
    have hv := ((hSol p.1 hp.1).1.2.2.1 (radialPoint p.2)).1
    simpa only [norm_radialPoint_of_pos hp.2] using hv
  have hHpos (p : X × ℝ) (hp : p ∈ K) : 0 < H p := by
    rw [hH p hp]
    exact pow_pos (hPos p hp) _
  have hHreg : ContinuousOn H K ∧
      ∀ r > (0 : ℝ), ContDiffOn ℝ n (fun x => H (x,r)) I := by
    obtain ⟨hC, hR⟩ := evaluate (dirichletValue 4 ∘L slot (false,none))
    have hEq (p : X × ℝ) (hp : p.1 ∈ I) :
        1 + (dirichletValue 4 ∘L slot (false,none)) (W p.1) (point p.2) = H p := by
      change 1 + dirichletValue 4 (W p.1 (false,none)) (point p.2) = H p
      rw [← hRep p.1 hp (false,none)]
      rfl
    exact ⟨(continuousOn_const.add hC).congr (fun p hp => (hEq p hp.1).symm),
      fun r _ => (contDiffOn_const.add (hR r)).congr (fun x hx => (hEq (x,r) hx).symm)⟩
  have hRoot (p : X × ℝ) (hp : p ∈ K) :
      Real.sqrt (Real.sqrt (H p)) = ψ p.1 p.2 := by
    rw [hH p hp, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sqrt_sq (sq_nonneg (ψ p.1 p.2)), Real.sqrt_sq (hPos p hp).le]
  have hψc : ContinuousOn (Function.uncurry ψ) K :=
    hHreg.1.sqrt.sqrt.congr (fun p hp => (hRoot p hp).symm)
  have hψr (r : ℝ) (hr : 0 < r) : ContDiffOn ℝ n (fun x => ψ x r) I := by
    refine (((hHreg.2 r hr).sqrt (fun x hx => (hHpos (x,r) ⟨hx,hr⟩).ne')).sqrt
      (fun x hx => (Real.sqrt_pos.2 (hHpos (x,r) ⟨hx,hr⟩)).ne')).congr ?_
    exact fun x hx => (hRoot (x,r) ⟨hx,hr⟩).symm
  let D (s : AuxiliarySlot) (i : Axis) (p : X × ℝ) :=
    partialD (auxiliarySlot (a p.1) s) i (radialPoint p.2)
  have hD (s : AuxiliarySlot) (i : Axis) : ContinuousOn (D s i) K ∧
      ∀ r : ℝ, ContDiffOn ℝ n (fun x => D s i (x,r)) I := by
    obtain ⟨hC, hR⟩ := evaluate (dirichletValue 3 ∘L dirichletDeriv 5 i ∘L slot s)
    have hEq (p : X × ℝ) (hp : p.1 ∈ I) :
        D s i p = L⁻¹ * (dirichletValue 3 ∘L dirichletDeriv 5 i ∘L slot s)
          (W p.1) (point p.2) := by
      have hd : auxiliarySlot (a p.1) s = fun x =>
          auxiliarySlot (A.solve t (Y p.1)) s (L⁻¹ • x) := by
        rcases s with ⟨(_ | _), (_ | _)⟩ <;> rfl
      dsimp only [D]
      rw [hd, partialD_dilation]
      have hE := funext (hRep p.1 hp s)
      rw [hE, dirichletValue_partialD]
      rfl
    exact ⟨(hC.const_mul _).congr (fun p hp => hEq p hp.1),
      fun r => ((contDiffOn_const (c := L⁻¹)).mul (hR r)).congr (fun x hx => hEq (x,r) hx)⟩
  let Hrad (p : X × ℝ) := D (false,none) 0 p / (4 * ψ p.1 p.2 ^ 3)
  have hDen (p : X × ℝ) (hp : p ∈ K) : 4 * ψ p.1 p.2 ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (hPos p hp).ne')
  have hHrad (p : X × ℝ) (hp : p ∈ K) : Hrad p = deriv (ψ p.1) p.2 := by
    obtain ⟨hs, hS, hRad⟩ := hSol p.1 hp.1
    have hDeriv := (regularSolve_positive_radius_ode hs hS hRad hp.2).1
    have hAux : ∀ x, (a p.1).1.1 x = ψ p.1 ‖x‖ ^ 4 - 1 := fun x => (hs.2.2.1 x).2.1
    have hSmooth : ContDiff ℝ 1 (a p.1).1.1 := by
      rw [funext hAux]
      exact ((hs.2.2.2.1 1).pow 4).sub contDiff_const
    have hEq : (fun r => (a p.1).1.1 (radialPoint r)) =ᶠ[𝓝 p.2]
        fun r => ψ p.1 r ^ 4 - 1 := by
      filter_upwards [Ioi_mem_nhds (show 0 < p.2 from hp.2)] with r hr
      rw [hAux, norm_radialPoint_of_pos hr]
    change partialD (a p.1).1.1 0 (radialPoint p.2) / _ = _
    have hd : HasDerivAt (fun r => ψ p.1 r ^ 4 - 1)
        ((4 : ℝ) * ψ p.1 p.2 ^ 3 * deriv (ψ p.1) p.2) p.2 :=
      (hDeriv.pow 4).sub_const 1
    rw [partialD_axis_eq_deriv (hSmooth.differentiable one_ne_zero _), hEq.deriv_eq,
      hd.deriv, mul_div_cancel_left₀ _ (hDen p hp)]
  have hHradc : ContinuousOn Hrad K :=
    (hD (false,none) 0).1.div ((hψc.pow 3).const_mul 4) hDen
  have hHradr (r : ℝ) (hr : 0 < r) : ContDiffOn ℝ n (fun x => Hrad (x,r)) I :=
    ((hD (false,none) 0).2 r).div ((contDiffOn_const (c := 4)).mul ((hψr r hr).pow 3))
      (fun x hx => hDen (x,r) ⟨hx,hr⟩)
  let Q (p : X × ℝ) := ψ p.1 p.2 ^ 4 *
    (D (false,some 1) 1 p + D (false,some 1) 1 p -
      2 / 3 * kr 1 1 * ∑ i, D (false,some i) i p)
  have hQ (p : X × ℝ) (hp : p ∈ K) : Q p = radialAngularMomentum (q p.1) (a p.1) (ψ p.1) p.2 := by
    rw [radialAngularMomentum, scalar_momentum_longitudinal _ (hSol p.1 hp.1).2.1]
    rfl
  have hQc : ContinuousOn Q K :=
    (hψc.pow 4).mul (((hD (false,some 1) 1).1.add (hD (false,some 1) 1).1).sub
      ((continuousOn_finsetSum _ (fun i _ => (hD (false,some i) i).1)).const_mul (2 / 3 * kr 1 1)))
  have hQr (r : ℝ) (hr : 0 < r) : ContDiffOn ℝ n (fun x => Q (x,r)) I :=
    ((hψr r hr).pow 4).mul (((hD (false,some 1) 1).2 r |>.add ((hD (false,some 1) 1).2 r)).sub
      ((contDiffOn_const (c := 2 / 3 * kr 1 1)).mul
        (ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) => (hD (false,some i) i).2 r))))
  have hState (p : X × ℝ) (hp : p ∈ K) :
      (ψ p.1 p.2, Hrad p, Q p) = radialConstraintState q a ψ p := by
    rw [hHrad p hp, hQ p hp]
    rfl
  have hStatec : ContinuousOn (radialConstraintState q a ψ) K :=
    (hψc.prodMk (hHradc.prodMk hQc)).congr (fun p hp => (hState p hp).symm)
  have hStater (r : ℝ) (hr : 0 < r) :
      ContDiffOn ℝ n (fun x => radialConstraintState q a ψ (x,r)) I :=
    ((hψr r hr).prodMk ((hHradr r hr).prodMk (hQr r hr))).congr
      (fun x hx => (hState (x,r) ⟨hx,hr⟩).symm)
  obtain ⟨hφ,hπ⟩ := radial_forcing_contDiffOn_of_coordinates (fun x hx => (hSol x hx).1.1) hEnergy
  obtain ⟨hFlow,hCurv⟩ :=
    regularSolve_radialConstraintState_contDiffOn hI n hSol hφ hπ hStatec hStater
  exact ⟨hFlow.fst,hCurv⟩

end QG.Scalar.Geometry.Dirichlet
