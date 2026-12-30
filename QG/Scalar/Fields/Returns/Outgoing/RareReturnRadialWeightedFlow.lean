import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.Analysis.ODE.Gronwall

/-! Homogeneous propagation from a relative commutator on the collision core. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Canonical.RadialGroup Scattering

variable {c : Constants} {x : Realized c}

open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-- A relative commutator identity on the collision core extends to the
full generator domain of the same signed unitary group. -/
theorem rareReturn_flow_closed_weight (F : Flow x) (W D : Op x.H)
    (hcore : ∀ u ∈ collisionCore x, ∀ y, HasDerivAt (fun t => F.run t u) y 0 →
      W u ∈ collisionCore x ∧
        HasDerivAt (fun t => F.run t (W u)) (W y - D (W u)) 0)
    {u y : x.H.E} (hy : HasDerivAt (fun t => F.run t u) y 0) :
    HasDerivAt (fun t => F.run t (W u)) (W y - D (W u)) 0 := by
  let S := {p : x.H.E × x.H.E | p.1 ∈ collisionCore x ∧
    HasDerivAt (fun t => F.run t p.1) p.2 0}
  let T (p : x.H.E × x.H.E) := (W p.1, W p.2 - D (W p.1))
  have hT : Continuous T :=
    (W.continuous.comp continuous_fst).prodMk
      ((W.continuous.comp continuous_snd).sub (D.continuous.comp (W.continuous.comp continuous_fst)))
  have hmap : MapsTo T S S := fun _ hp => hcore _ hp.1 _ hp.2
  exact (F.closed _ _).mpr (hmap.closure hT ((F.closed _ _).mp hy))

private theorem rareReturn_group_symm (F : Flow x) (s : ℝ) (v : x.H.E) :
    (F.run s).symm v = F.run (-s) v := by
  apply (F.run s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← F.group, add_neg_cancel, F.zero]

/-- A bounded relative commutator gives a weighted estimate at every signed
time, with a constant independent of the size of the closed generator. -/
theorem rareReturn_flow_propagate_weight (F : Flow x) (W D : Op x.H)
    (hcore : ∀ u ∈ collisionCore x, ∀ y, HasDerivAt (fun t => F.run t u) y 0 →
      W u ∈ collisionCore x ∧
        HasDerivAt (fun t => F.run t (W u)) (W y - D (W u)) 0)
    (t : ℝ) (u : x.H.E) :
    ‖W (F.run t u)‖ ≤ Real.exp (‖D‖ * |t|) * ‖W u‖ := by
  have hc : IsClosed {v : x.H.E | ‖W (F.run t v)‖ ≤ Real.exp (‖D‖ * |t|) * ‖W v‖} :=
    isClosed_le (W.continuous.comp (F.run t).continuous).norm
      (continuous_const.mul W.continuous.norm)
  have hdense := dense_collisionCore x
  apply closure_minimal _ hc (hdense u)
  intro v hv
  obtain ⟨y, hy⟩ := F.core v hv
  let p (s : ℝ) := (F.run s).symm (W (F.run s v))
  let z (s : ℝ) := (F.run s).symm (D (W (F.run s v)))
  have hp (s : ℝ) : HasDerivAt p (z s) s := by
    have hyₛ : HasDerivAt (fun r => F.run r (F.run s v)) (F.run s y) 0 := by
      have h := ((unitaryOp (F.run s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
      change HasDerivAt (fun r => F.run s (F.run r v)) (F.run s y) 0 at h
      simpa only [← F.group, add_comm s] using h
    have hW := rareReturn_flow_closed_weight F W D hcore hyₛ
    have he : F.run (-s) (W (F.run s v)) = p s := (rareReturn_group_symm F s _).symm
    have hpull : HasDerivAt (fun r => F.run r (p s))
        (W (F.run s y) - D (W (F.run s v))) s := by
      -- Translate the orbit by its value at time zero.
      have h₀ := ((unitaryOp (F.run (-s))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hW
      change HasDerivAt (fun r => F.run (-s) (F.run r (W (F.run s v))))
        (F.run (-s) (W (F.run s y) - D (W (F.run s v)))) 0 at h₀
      have h₁ : HasDerivAt (fun r => F.run r (p s))
          (F.run (-s) (W (F.run s y) - D (W (F.run s v)))) 0 := by
        simpa only [← he, ← F.group, add_comm (-s)] using h₀
      have h₂ := rareReturn_flow_derivative_at F h₁ s
      rwa [← F.group, add_neg_cancel, F.zero] at h₂
    have horbit := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (rareReturn_flow_derivative_at F hy s)
    have h := inverse_unitary_column_deriv (fun a => (F.continuous a).continuousAt) hpull horbit
    change HasDerivAt p ((F.run s).symm
      (W (F.run s y) - (W (F.run s y) - D (W (F.run s v))))) s at h
    simpa only [z, sub_sub_cancel] using h
  let P (s : ℝ) := p (t*s)
  let Z (s : ℝ) := t • z (t*s)
  have hP (s : ℝ) : HasDerivAt P (Z s) s := by
    have htime : HasDerivAt (fun r => t*r) t s := by simpa using (hasDerivAt_id s).const_mul t
    exact (hp (t*s)).scomp s htime
  have hZ (s : ℝ) : ‖Z s‖ ≤ (‖D‖ * |t|) * ‖P s‖ := by
    dsimp only [Z, P, z, p]
    rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      mul_comm ‖D‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm _) (abs_nonneg _)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := (0 : ℝ)) (b := 1)
    (K := ‖D‖ * |t|) (δ := ‖P 0‖) (ε := 0) (f := P) (f' := Z)
    (fun s _ => (hP s).continuousAt.continuousWithinAt)
    (fun s _ => (hP s).hasDerivWithinAt) le_rfl
    (fun s _ => by simpa only [add_zero] using hZ s) 1 (by norm_num)
  change ‖W (F.run t v)‖ ≤ _
  simpa only [P, p, mul_zero, mul_one, F.zero, LinearIsometryEquiv.norm_map,
    gronwallBound_ε0, sub_zero, mul_comm ‖W v‖] using h

/-- The homogeneous first-column estimate integrates at both signs of
time once the weighted signed orbit is controlled on arbitrary vectors. -/
theorem rareReturn_flow_weighted_displacement (F : Flow x) (W : Op x.H)
    {M : ℝ} (hW : ∀ s, |s| ≤ 1 → ∀ v, ‖W (F.run s v)‖ ≤ M * ‖W v‖)
    {u y : x.H.E} (hy : HasDerivAt (fun t => F.run t u) y 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖W (F.run t u - u)‖ ≤ |t| * (M * ‖W y‖) := by
  have hd (s : ℝ) := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (rareReturn_flow_derivative_at F hy s)
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (C := M * ‖W y‖)
    (fun s hs => by
      rw [(hd s).deriv]
      exact hW s (abs_le.mpr hs) y)
    (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.mp ht)
  change ‖W (F.run t u) - W (F.run 0 u)‖ ≤ _ at h
  simpa only [F.zero, ← map_sub, sub_zero, Real.norm_eq_abs, mul_comm |t|] using h

end QG.Scalar.Fields
