import QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The smooth strength and shape germ of the Newton conformal equation.
The expansion follows from two exact factorizations in the radial sup
norm, including the mixed shape dependence of the remainder. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

private def inverseSeventhTail {X : Type*} [TopologicalSpace X] (u : C(X, ℝ)) : C(X, ℝ) :=
  ContinuousMap.const X 6 + (5 : ℝ) • u + (4 : ℝ) • u^2 + (3 : ℝ) • u^3 +
    (2 : ℝ) • u^4 + u^5

/-- The inverse conformal factor solves an implicit polynomial equation
whose factor derivative at zero strength is the identity. The conformal
expansion has an exact smooth cubic remainder in the radial sup norm.
The local uniqueness statement uses the same polynomial equation. -/
theorem rimConformalExpansion {R c : ℝ}
    (N : C(Icc (0 : ℝ) R, ℝ) →L[ℝ] C(Icc (0 : ℝ) R, ℝ))
    (F : ℝ → C(Icc (0 : ℝ) R, ℝ)) (hF : ContDiffAt ℝ ∞ F c) :
    let A := N ∘ F
    let B := fun z => N (F z * A z)
    ∃ (u ψ E : (ℝ × ℝ) → C(Icc (0 : ℝ) R, ℝ)),
      u (0,c) = 1 ∧ ContDiffAt ℝ ∞ u (0,c) ∧ ContDiffAt ℝ ∞ ψ (0,c) ∧
      ContDiffAt ℝ ∞ E (0,c) ∧
      (∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ),
        ψ p = 1 + p.1 • N (F p.2 * u p ^ 7) ∧ u p * ψ p = 1 ∧
        ψ p = 1 + p.1 • A p.2 - (7 * p.1^2) • B p.2 + p.1^3 • E p) ∧
      (∀ᶠ z : (ℝ × ℝ) × C(Icc (0 : ℝ) R, ℝ) in 𝓝 ((0,c),1),
        z.2 * (1 + z.1.1 • N (F z.1.2 * z.2 ^ 7)) = 1 ↔ u z.1 = z.2) := by
  intro A B
  let G (z : (ℝ × ℝ) × (Profile R)) := z.2 * (1 + z.1.1 • N (F z.1.2 * z.2 ^ 7))
  have hShape : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (Profile R) => F z.1.2) ((0,c),1) :=
    hF.comp _ ((contDiff_snd.comp contDiff_fst).contDiffAt)
  have hG : ContDiffAt ℝ ∞ G ((0,c),1) := by unfold G; fun_prop
  let j : (Profile R) →L[ℝ] (ℝ × ℝ) × (Profile R) := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Profile R)
  let inc (v : (Profile R)) : (ℝ × ℝ) × (Profile R) := ((0,c),v)
  have hInc : HasFDerivAt inc j 1 :=
    (hasFDerivAt_const (x := (1 : (Profile R))) (c := ((0,c) : ℝ × ℝ))).prodMk
      (hasFDerivAt_id (1 : (Profile R)))
  have hDeriv : (fderiv ℝ G ((0,c),1)).comp j = ContinuousLinearMap.id ℝ (Profile R) := by
    have hv : G ∘ inc = id := by ext v; simp [G,inc]
    have hg := (hG.differentiableAt (by simp)).hasFDerivAt.comp (1 : (Profile R)) hInc
    change HasFDerivAt (G ∘ inc) ((fderiv ℝ G ((0,c),1)).comp j) 1 at hg
    rw [hv] at hg
    exact hg.unique (hasFDerivAt_id (1 : (Profile R)))
  have hInv : (fderiv ℝ G ((0,c),1) ∘L .inr ℝ (ℝ × ℝ) (Profile R)).IsInvertible := by
    change ((fderiv ℝ G ((0,c),1)).comp j).IsInvertible
    rw [hDeriv]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Profile R),rfl⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let u := hG.implicitFunction hn hInv
  have huOne : u (0,c) = 1 := hG.implicitFunction_apply_self hn hInv
  have hu : ContDiffAt ℝ ∞ u (0,c) := hG.contDiffAt_implicitFunction hn hInv
  have hGOne : G ((0,c),1) = 1 := by simp [G]
  let D (p : ℝ × ℝ) : (Profile R) := N (F p.2 * u p ^ 7)
  let ψ (p : ℝ × ℝ) : (Profile R) := 1 + p.1 • D p
  have hOne : ∀ᶠ p in 𝓝 ((0,c) : ℝ × ℝ), u p * ψ p = 1 := by
    simpa only [hGOne] using hG.eventually_apply_implicitFunction hn hInv
  let v (p : ℝ × ℝ) : (Profile R) := -(u p * D p)
  let T (p : ℝ × ℝ) : (Profile R) :=
    N (F p.2 * ((7 : ℝ) • v p + p.1 • (v p ^ 2 * inverseSeventhTail (u p))))
  let W (p : ℝ × ℝ) : (Profile R) := -(T p + v p * D p)
  let E (p : ℝ × ℝ) : (Profile R) :=
    N (F p.2 * ((7 : ℝ) • W p + v p ^ 2 * inverseSeventhTail (u p)))
  have hF' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => F p.2) (0,c) :=
    hF.comp _ contDiff_snd.contDiffAt
  have hD : ContDiffAt ℝ ∞ D (0,c) := by unfold D; fun_prop
  have hψ : ContDiffAt ℝ ∞ ψ (0,c) := by unfold ψ; fun_prop
  have hv : ContDiffAt ℝ ∞ v (0,c) := by unfold v; fun_prop
  have hT : ContDiffAt ℝ ∞ T (0,c) := by unfold T inverseSeventhTail; fun_prop
  have hW : ContDiffAt ℝ ∞ W (0,c) := by unfold W; fun_prop
  have hE : ContDiffAt ℝ ∞ E (0,c) := by unfold E inverseSeventhTail; fun_prop
  refine ⟨u,ψ,E,huOne,hu,hψ,hE,?_,?_⟩
  · filter_upwards [hOne] with p hp
    refine ⟨rfl,hp,?_⟩
    have hU : u p = 1 + p.1 • v p := by
      apply ContinuousMap.ext
      intro r
      have h := congrArg (fun f : (Profile R) => f r) hp
      change u p r * (1 + p.1 * D p r) = 1 at h
      change u p r = 1 + p.1 * (-(u p r * D p r))
      linear_combination h
    have hY : u p ^ 7 = 1 + p.1 • ((7 : ℝ) • v p +
        p.1 • (v p ^ 2 * inverseSeventhTail (u p))) := by
      have h₀ : u p ^ 7 =
          1 + (7 : ℝ) • (u p-1) + (u p-1)^2 * inverseSeventhTail (u p) := by
        apply ContinuousMap.ext
        intro r
        simp [inverseSeventhTail, smul_eq_mul]
        ring
      rw [h₀]
      have hDiff : u p - 1 = p.1 • v p := by
        rw [hU, add_sub_cancel_left]
      rw [hDiff]
      apply ContinuousMap.ext
      intro r
      change 1 + 7 * (p.1 * v p r) + (p.1 * v p r)^2 * inverseSeventhTail (u p) r =
        1 + p.1 * (7 * v p r + p.1 * (v p r^2 * inverseSeventhTail (u p) r))
      ring
    have hDA : D p = A p.2 + p.1 • T p := by
      change N (F p.2 * u p^7) = N (F p.2) + p.1 • T p
      rw [hY, mul_add, mul_one, mul_smul_comm, map_add, map_smul]
    have hV : v p = -(A p.2) + p.1 • W p := by
      have hEq : v p = -(D p) - p.1 • (v p * D p) := by
        conv_lhs => unfold v
        rw [hU, add_mul, one_mul, smul_mul_assoc, neg_add, sub_eq_add_neg]
      calc
        v p = -(A p.2 + p.1 • T p) - p.1 • (v p * D p) := by
          rw [← hDA, ← hEq]
        _ = -(A p.2) + p.1 • W p := by
          unfold W
          rw [smul_neg, smul_add, neg_add_rev, neg_add_rev]
          abel
    have hDT : T p = (-7 : ℝ) • B p.2 + p.1 • E p := by
      have hTerms : (7 : ℝ) • v p + p.1 • (v p ^ 2 * inverseSeventhTail (u p)) =
          -((7 : ℝ) • A p.2) + p.1 • ((7 : ℝ) • W p + v p ^ 2 * inverseSeventhTail (u p)) := by
        apply ContinuousMap.ext
        intro r
        have hr := congrArg (fun f : (Profile R) => f r) hV
        change v p r = -(A p.2 r) + p.1 * W p r at hr
        change 7 * v p r + p.1 * (v p r^2 * inverseSeventhTail (u p) r) =
          -(7 * A p.2 r) + p.1 * (7 * W p r + v p r^2 * inverseSeventhTail (u p) r)
        linear_combination 7 * hr
      change N (F p.2 * _) = _
      rw [hTerms, mul_add, mul_neg, mul_smul_comm, mul_smul_comm, map_add, map_neg,
        map_smul, map_smul, neg_smul]
    change 1 + p.1 • D p = _
    rw [hDA, hDT]
    apply ContinuousMap.ext
    intro r
    change 1 + p.1 * (A p.2 r + p.1 * (-7 * B p.2 r + p.1 * E p r)) =
      1 + p.1 * A p.2 r - (7 * p.1^2) * B p.2 r + p.1^3 * E p r
    ring
  · simpa only [hGOne] using hG.eventually_apply_eq_iff_implicitFunction hn hInv

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
