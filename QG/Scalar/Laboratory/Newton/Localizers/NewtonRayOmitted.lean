import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup

/-! A projected shell before the retained square block acts as zero
on the vacuum of its colour's radial gap. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- A literal shell at any energy clip acts as zero below the cutoff on
a column fixed by the high-frequency vacuum at the chosen square gap. -/
theorem newton_ray_omitted {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    (i : Fin 2) (K n : ℕ) (hK : K % 2 = i.val) (hn : Nat.sqrt (Z.window.d+n) % 2 = i.val) :
    let w := Z.window
    let r := (2 : ℝ)^(w.d+n)
    let ℓ := wickVertexDyadicStageLength (w.J n)
    ∀ {b : ℝ}, r < b → b ≤ (2 : ℝ)^(K*K) → ∀ (E : ℝ) (U : Op completedHilbert),
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm cube c (ramp c) (profile c)
        r ℓ (w.I n) completedSectors (w.cap n) (w.F n) E u v) →
      ∀ {v : completedHilbert.E}, newtonLocalVacuum K v = v →
        wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r) (w.C₂/r^2)
          (U+U.adjoint) v = 0 := by
  intro w r ℓ b hb hCut E U hU v hv
  have hEarlier : Nat.sqrt (w.d+n) < K := by
    by_contra! h
    have hSq : K*K ≤ w.d+n := by simpa only [pow_two] using Nat.le_sqrt'.mp h
    have hPrice : (2:ℝ)^(K*K) ≤ r := pow_le_pow_right₀ (by norm_num) hSq
    exact hb.not_ge (hCut.trans hPrice)
  let band : Set Space3 := {k | ‖k‖ ∈ Ioi (6/(2:ℝ)^(K*K))}
  have hBand : MeasurableSet band := measurableSet_Ioi.preimage continuous_norm.measurable
  have hAnn : {k : Space3 | ‖k‖ ∈ Icc (1/(24*r*ℓ)) (6/r)} ⊆ band :=
    (rareReturn_closing_colour_radial_gap w Z.start i K hK).1 n hn hEarlier
  have hr : 0 < r := pow_pos (by norm_num) _
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage n).1 (w.stage n).2).1
  let M : Op completedHilbert :=
    wickVertexDyadic_projectedShell completedSectors c.hbar (w.C₁/r) (w.C₂/r^2) (U+U.adjoint)
  have hZero : M.comp (newtonLocalVacuum K) = 0 :=
    (wickVertexDyadic_projectedShell_largerVacuum cube c (ramp c) (profile c)
      hr hℓ (w.I n) (w.meets n) completedSectors (w.cap n) (w.F n) (w.bounded n) (w.cutoff n)
      E (w.C₁/r) (w.C₂/r^2) U hU hBand hAnn).1
  have h := congrArg (fun F : Op completedHilbert => F v) hZero
  change M (newtonLocalVacuum K v) = 0 at h
  change M v = 0
  exact hv ▸ h

end QG.Scalar.Laboratory
