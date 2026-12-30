import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledFourierForcingPrice
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeTraceOuterPolynomialEvolution
import QG.Scalar.Geometry.Radial.Evolution.RadialFourierSmoothTrace
import Mathlib.Analysis.Calculus.MeanValue

/-! Joint jets of the installed state from its fixed-radius and weighted Fourier profiles. -/

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow (coordinates)
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

open private constraintVelocity velocityDomain open_velocityDomain constraintVelocity_smooth
    from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeConstraintPrice

set_option maxHeartbeats 1400000

private theorem scheduledTube_continuousOn_of_slice_bound
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Set X} (hI : IsOpen I)
    {u : X × ℝ → Y} {C : ℝ} (hC : 0 ≤ C)
    (hVertical : ∀ x ∈ I, ContinuousOn (fun r => u (x, r)) (Ioi 0))
    (hSlice : ∀ r > 0, ∀ x ∈ I, DifferentiableAt ℝ (fun y => u (y, r)) x ∧
      ‖fderiv ℝ (fun y => u (y, r)) x‖ ≤ C) :
    ContinuousOn u (I ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI _ hp.1
  let U := ball p.1 ε
  let K : NNReal := ⟨C, hC⟩
  have hLocal : ContinuousOn u (U ×ˢ Ioi 0) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith u K (fun x hx => hVertical x (hball hx))
      (fun r hr => (convex_ball p.1 ε).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x hx => (hSlice r hr x (hball hx)).1) (fun x hx => (hSlice r hr x (hball hx)).2))
  exact ((hLocal p ⟨mem_ball_self hε, hp.2⟩).continuousAt
    ((isOpen_ball.prod isOpen_Ioi).mem_nhds ⟨mem_ball_self hε, hp.2⟩)).continuousWithinAt

/-- The constant Fourier multiplier price and the outer polynomial constant are
chosen before the chart. The common prefactor caps both the state and the forcing
at the evaluated point, including its radius. -/
theorem regularHeatScheduledTube_joint_state_of_paid_slices (n : ℕ) (hn : 1 ≤ n) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {I : Set X}, IsOpen I →
      ∀ {q : X → Amp} {a : X → Aux} {ψ : X → ℝ → ℝ},
      (∀ x ∈ I, regularSolve (q x) (a x) (ψ x) ∧
        ScalarOnly (toEnergy units (q x)) ∧ radialScalar (q x)) →
      (∀ k, ContDiffOn ℝ ∞ (fun x => coordinates k (toEnergy units (q x))) I) →
      ∀ {A F B M : ℝ}, 0 ≤ A → 0 ≤ F → 1 ≤ B →
      (∀ m ≤ n, ∀ x ∈ I, ‖iteratedFDeriv ℝ m
        (fun y => coordinates (n + 5) (toEnergy units (q y))) x‖ ≤ F * B ^ m) →
      let u := radialConstraintState q a ψ
      (∀ r > 0, ContDiffOn ℝ n (fun x => u (x, r)) I ∧
        ∀ m ≤ n, ∀ x ∈ I, ‖iteratedFDeriv ℝ m (fun y => u (y, r)) x‖ ≤ A * B ^ m) →
      let P := max A (max (max M 1) (D * F))
      ContDiffOn ℝ n u (I ×ˢ Ioi 0) ∧
      ∀ l > 0, ∀ z : X × ℝ, z.1 ∈ I → l ≤ z.2 → z.2 ≤ M →
        ∀ m ≤ n, ‖iteratedFDeriv ℝ m u z‖ ≤
          regularHeatScheduledTubeEvolutionPrice P
            (K * (1 + P) ^ 3 * (1 + l⁻¹ + (1 : ℝ)⁻¹) ^ (n + 7)) n * B ^ m := by
  obtain ⟨D, hD, hForcing⟩ := regularHeatScheduled_fourierForcing_jet_le n
  obtain ⟨K, hK, hOuter⟩ := regularHeatScheduledTube_constraint_outer_polynomial n
  refine ⟨D, K, hD, hK, ?_⟩
  intro X _ _ _ I hI q a ψ hSolve hEnergy A F B M hA hF hB hInput u hSlice P
  let O : Set (X × ℝ) := I ×ˢ Ioi 0
  let O' : Set (X × ℝ) := I ×ˢ univ
  let v (p : X × ℝ) := velocity (toEnergy units (q p.1)) sc (radialPoint p.2)
  let g (p : X × ℝ) (i : Axis) := partialD (position (toEnergy units (q p.1)) sc) i (radialPoint p.2)
  let R := ContinuousLinearMap.snd ℝ X ℝ
  let G (p : X × ℝ) := (R p, v p, g p)
  have hO : IsOpen O := hI.prod isOpen_Ioi
  have hO' : IsOpen O' := hI.prod isOpen_univ
  have hP : 1 ≤ P := (le_max_right M 1).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB₀ := zero_le_one.trans hB
  have hN : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hContinuous : ContinuousOn u O := by
    apply scheduledTube_continuousOn_of_slice_bound hI (mul_nonneg hA hB₀)
    · intro x hx r hr
      obtain ⟨hs, hSc, hRad⟩ := hSolve x hx
      obtain ⟨h₁, h₂, h₃, _⟩ := regularSolve_positive_radius_ode hs hSc hRad hr
      exact (h₁.prodMk (h₂.prodMk h₃)).continuousAt.continuousWithinAt
    · intro r hr x hx
      have hAt := ((hSlice r hr).1.contDiffAt (hI.mem_nhds hx)).of_le hN
      exact ⟨hAt.differentiableAt one_ne_zero, by
        simpa only [norm_iteratedFDeriv_one, pow_one] using (hSlice r hr).2 1 hn x hx⟩
  have hSmooth (x : X) (hx : x ∈ I) : SmoothEnergy (toEnergy units (q x)) :=
    (hSolve x hx).1.1
  obtain ⟨hGrad, hVel⟩ := radial_forcing_contDiffOn_of_coordinates hSmooth hEnergy
  have hu := (regularSolve_radialConstraintState_contDiffOn hI n hSolve hGrad hVel hContinuous
    (fun r hr => (hSlice r hr).1)).1
  refine ⟨hu, ?_⟩
  intro l hl z hz hLower hUpper m hm
  have hr : 0 < z.2 := hl.trans_le hLower
  have hzO : z ∈ O := ⟨hz, hr⟩
  have hzO' := hO'.mem_nhds (show z ∈ O' from ⟨hz, mem_univ _⟩)
  obtain ⟨⟨hv, hvJet⟩, hg⟩ :=
    hForcing hI hSmooth ((hEnergy (n + 5)).of_le (by simp)) hF hB hInput
  have hgReg : ContDiffOn ℝ n g O' := contDiffOn_pi.mpr fun i => (hg i).1
  have hG : ContDiffOn ℝ n G O' := contDiffOn_snd.prodMk (hv.prodMk hgReg)
  have hGJet (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k G z‖ ≤ P * B ^ k := by
    have hkN : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    have hScale : D * F * B ^ k ≤ P * B ^ k :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg hB₀ _)
    have hgJet : ‖iteratedFDeriv ℝ k g z‖ ≤ P * B ^ k := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun t => ?_
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      let T : (Axis → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      have hComponent := congrArg (fun L : (X × ℝ) [×k]→L[ℝ] ℝ => L t)
        (T.iteratedFDeriv_comp_left (hgReg.contDiffAt hzO') hkN)
      change iteratedFDeriv ℝ k (fun q => g q i) z t = iteratedFDeriv ℝ k g z t i at hComponent
      rw [← hComponent]
      exact ((iteratedFDeriv ℝ k (fun q => g q i) z).le_opNorm t).trans
        (mul_le_mul_of_nonneg_right (((hg i).2 k hk z hz).trans hScale) (by positivity))
    have hRJet : ‖iteratedFDeriv ℝ k R z‖ ≤ P * B ^ k := by
      obtain _ | _ | k := k
      · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        exact (Real.norm_of_nonneg hr.le).le.trans
          (hUpper.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      · rw [norm_iteratedFDeriv_one, R.fderiv, pow_one]
        exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (one_le_mul_of_one_le_of_one_le hP hB)
      · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ R = fun _ => R from funext fun _ => R.fderiv,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
        simpa only [Pi.zero_apply, norm_zero] using (mul_nonneg (zero_le_one.trans hP) (pow_nonneg hB₀ k.succ.succ))
    change ‖iteratedFDeriv ℝ k (fun q => (R q, v q, g q)) z‖ ≤ _
    rw [iteratedFDeriv_prodMk R.contDiff.contDiffAt ((hv.prodMk hgReg).contDiffAt hzO') hkN,
      ContinuousMultilinearMap.opNorm_prod,
      iteratedFDeriv_prodMk (hv.contDiffAt hzO') (hgReg.contDiffAt hzO') hkN,
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le hRJet (max_le ((hvJet k hk z hz).trans hScale) hgJet)
  have hSliceJet (k : ℕ) (hk : k ≤ n) := ((hSlice z.2 hr).2 k hk z.1 hz).trans
    (mul_le_mul_of_nonneg_right (show A ≤ P from le_max_left _ _) (pow_nonneg hB₀ k))
  have hValue : ‖(G z, u z)‖ ≤ P := by
    rw [Prod.norm_def]
    exact max_le (by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hGJet 0 (Nat.zero_le _))
      (by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hSliceJet 0 (Nat.zero_le _))
  have hFloor (p : X × ℝ) (hp : p ∈ O) : 1 ≤ (u p).1 := by
    have h := regularSolve_conformal_ge_one (hSolve p.1 hp.1).1 (radialPoint p.2)
    change 1 ≤ ψ p.1 ‖radialPoint p.2‖ at h
    change 1 ≤ ψ p.1 p.2
    simpa only [norm_radialPoint_of_pos hp.2] using h
  have hEq (p : X × ℝ) (hp : p ∈ O) : fderiv ℝ u p (0, 1) = constraintVelocity (G p, u p) := by
    obtain ⟨hs, hSc, hRad⟩ := hSolve p.1 hp.1
    obtain ⟨h₁, h₂, h₃, _⟩ := regularSolve_positive_radius_ode hs hSc hRad hp.2
    have hRadius : HasDerivAt (fun r => u (p.1, r)) (constraintVelocity (G p, u p)) p.2 :=
      h₁.prodMk (h₂.prodMk h₃)
    have hDiff := ((hu.contDiffAt (hO.mem_nhds hp)).of_le hN).differentiableAt one_ne_zero
    have hJoint : HasDerivAt (fun r => u (p.1, r)) (fderiv ℝ u p (0, 1)) p.2 := by
      have h := (hDiff.hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
      exact h
    exact hJoint.deriv.symm.trans hRadius.deriv
  exact regularHeatScheduledTube_evolution_price_le n hP (by positivity)
    hO open_velocityDomain hzO hu (hG.mono fun p hp => ⟨hp.1, mem_univ _⟩)
    (constraintVelocity_smooth n)
    (fun p hp => ⟨hp.2, zero_lt_one.trans_le (hFloor p hp)⟩) hEq
    (hOuter hl zero_lt_one (G z, u z) hValue hLower (hFloor z hzO))
    hB hSliceJet hGJet m hm

end QG.Scalar.Fields
