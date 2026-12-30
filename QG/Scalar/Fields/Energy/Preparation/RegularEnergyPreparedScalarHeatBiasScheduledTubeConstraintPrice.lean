import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeEvolutionPrice
import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintTraceFlow

/-! Uniform propagation through the exact positive-radius scalar constraint. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

private abbrev State := ℝ × ℝ × ℝ
private abbrev Forcing := ℝ × ℝ × (Axis → ℝ)

private def constraintVelocity (b : Forcing × State) : State :=
  let (r, v, g) := b.1
  let (u, d, j) := b.2
  (d, -2 * d / r - Real.pi * (∑ i, g i ^ 2) * u -
    (Real.pi * v ^ 2 + 192 * Real.pi ^ 2 * j ^ 2) / u ^ 7,
    -3 * j / r - v * g 0 / 4)

private def velocityDomain : Set (Forcing × State) := {b | 0 < b.1.1 ∧ 0 < b.2.1}

private theorem open_velocityDomain : IsOpen velocityDomain :=
  (isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd))

private theorem constraintVelocity_smooth (n : ℕ) : ContDiffOn ℝ n constraintVelocity velocityDomain := by
  have hr : ContDiffOn ℝ n (fun b : Forcing × State => b.1.1) velocityDomain := contDiffOn_fst.fst
  have hv : ContDiffOn ℝ n (fun b : Forcing × State => b.1.2.1) velocityDomain := contDiffOn_fst.snd.fst
  have hg (i : Axis) : ContDiffOn ℝ n (fun b : Forcing × State => b.1.2.2 i) velocityDomain :=
    contDiffOn_pi.mp contDiffOn_fst.snd.snd i
  have hu : ContDiffOn ℝ n (fun b : Forcing × State => b.2.1) velocityDomain := contDiffOn_snd.fst
  have hd : ContDiffOn ℝ n (fun b : Forcing × State => b.2.2.1) velocityDomain := contDiffOn_snd.snd.fst
  have hj : ContDiffOn ℝ n (fun b : Forcing × State => b.2.2.2) velocityDomain := contDiffOn_snd.snd.snd
  have hr₀ (b : Forcing × State) (hb : b ∈ velocityDomain) : b.1.1 ≠ 0 := hb.1.ne'
  have hu₀ (b : Forcing × State) (hb : b ∈ velocityDomain) : b.2.1 ^ 7 ≠ 0 :=
    pow_ne_zero _ hb.2.ne'
  have hSquare : ContDiffOn ℝ n (fun b : Forcing × State => ∑ i, b.1.2.2 i ^ 2) velocityDomain :=
    ContDiffOn.sum (s := Finset.univ) fun i _ => (hg i).pow 2
  have hAcceleration :=
    ((((contDiffOn_const (c := -2)).mul hd).div hr hr₀).sub
      (((contDiffOn_const (c := Real.pi)).mul hSquare).mul hu)).sub
      ((((contDiffOn_const (c := Real.pi)).mul (hv.pow 2)).add
        ((contDiffOn_const (c := 192 * Real.pi ^ 2)).mul (hj.pow 2))).div (hu.pow 7) hu₀)
  have hMomentum :=
    ((((contDiffOn_const (c := -3)).mul hj).div hr hr₀).sub ((hv.mul (hg 0)).div_const 4))
  exact hd.prodMk (hAcceleration.prodMk hMomentum)

/-- On a radius chart the exact regular scalar constraint propagates the
fixed-radius state and joint forcing bounds `A * B^m` into a joint state
bound `D * B^m`. The evaluation needs a common positive radius and
conformal floor, and a cap on state and forcing values. The constant
does not depend on the mesh or on the derivative scale `B`. -/
theorem regularHeatScheduledTube_constraint_price (n : ℕ) (hn : 1 ≤ n) {A l M : ℝ}
    (hA : 1 ≤ A) (hl : 0 < l) :
    ∃ D ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {O : Set (X × ℝ)}, IsOpen O →
      ∀ {q : X → Amp} {a : X → Aux} {ψ : X → ℝ → ℝ},
      (∀ p ∈ O, 0 < p.2 ∧ regularSolve (q p.1) (a p.1) (ψ p.1) ∧
        ScalarOnly (toEnergy units (q p.1)) ∧ radialScalar (q p.1)) →
      let u := radialConstraintState q a ψ
      let G := fun p : X × ℝ => (p.2, velocity (toEnergy units (q p.1)) sc (radialPoint p.2),
        fun i => partialD (position (toEnergy units (q p.1)) sc) i (radialPoint p.2))
      ContDiffOn ℝ n u O → ContDiffOn ℝ n G O →
      ∀ {z : X × ℝ}, z ∈ O → l ≤ z.2 → l ≤ (u z).1 → ‖(G z, u z)‖ ≤ M →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun x => u (x, z.2)) z.1‖ ≤ A * B ^ m) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m G z‖ ≤ A * B ^ m) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m u z‖ ≤ D * B ^ m := by
  classical
  let K : Set (Forcing × State) := closedBall 0 M ∩ {b | l ≤ b.1.1} ∩ {b | l ≤ b.2.1}
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_Ici.preimage (continuous_fst.comp continuous_fst))).inter_right
    (isClosed_Ici.preimage (continuous_fst.comp continuous_snd))
  have hKU : K ⊆ velocityDomain := fun b hb =>
    ⟨hl.trans_le (show l ≤ b.1.1 from hb.1.2), hl.trans_le (show l ≤ b.2.1 from hb.2)⟩
  have hf := constraintVelocity_smooth n
  have hC (m : Fin (n + 1)) :
      ContinuousOn (fun b => ‖iteratedFDeriv ℝ m.val constraintVelocity b‖) K := by
    have h := (hf.continuousOn_iteratedFDerivWithin (m := m.val)
      (by exact_mod_cast Nat.le_of_lt_succ m.isLt) open_velocityDomain.uniqueDiffOn).norm
    exact (h.mono hKU).congr fun b hb =>
      congrArg norm (iteratedFDerivWithin_of_isOpen m.val open_velocityDomain (hKU hb)).symm
  choose C hC using fun m => hK.exists_bound_of_continuousOn (hC m)
  let C₀ := ∑ m, max 0 (C m)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  obtain ⟨D, hD, hPropagate⟩ := regularHeatScheduledTube_evolution_price n hA hC₀
  refine ⟨D, hD, ?_⟩
  intro X _ _ O hO q a ψ hSolve u G hu hG z hz hr hFloor hVal B hB hSlice hForcing
  have hMap : MapsTo (fun p => (G p, u p)) O velocityDomain := by
    intro p hp
    obtain ⟨hr, hs, _, _⟩ := hSolve p hp
    have hPos := (hs.2.2.1 (radialPoint p.2)).1
    change 0 < ψ p.1 ‖radialPoint p.2‖ at hPos
    rw [norm_radialPoint_of_pos hr] at hPos
    exact ⟨hr, hPos⟩
  have hEq (p : X × ℝ) (hp : p ∈ O) : fderiv ℝ u p (0, 1) = constraintVelocity (G p, u p) := by
    obtain ⟨hr, hs, hSc, hRad⟩ := hSolve p hp
    obtain ⟨h₁, h₂, h₃, _⟩ := regularSolve_positive_radius_ode hs hSc hRad hr
    have hRadius : HasDerivAt (fun r => u (p.1, r)) (constraintVelocity (G p, u p)) p.2 :=
      h₁.prodMk (h₂.prodMk h₃)
    have hN : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
    have hDiff := ((hu.contDiffAt (hO.mem_nhds hp)).of_le hN).differentiableAt one_ne_zero
    have hJoint : HasDerivAt (fun r => u (p.1, r)) (fderiv ℝ u p (0, 1)) p.2 := by
      have h := (hDiff.hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
      unfold Function.comp at h
      exact h
    exact hJoint.deriv.symm.trans hRadius.deriv
  have hMem : (G z, u z) ∈ K := ⟨⟨mem_closedBall_zero_iff.mpr hVal, hr⟩, hFloor⟩
  have hOuter (m : ℕ) (hm : m ≤ n) :
      ‖iteratedFDeriv ℝ m constraintVelocity (G z, u z)‖ ≤ C₀ := by
    let j : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    exact ((le_abs_self _).trans (hC j _ hMem)).trans
      ((le_max_right _ _).trans (Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ j)))
  exact hPropagate hO open_velocityDomain hz hu hG hf hMap hEq hOuter hB hSlice hForcing

end QG.Scalar.Fields
