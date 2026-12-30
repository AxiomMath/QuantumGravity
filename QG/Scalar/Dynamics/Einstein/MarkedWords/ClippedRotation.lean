import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedLimit
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedPrice
import QG.Scalar.Dynamics.Einstein.Opening.SquareShell
import QG.Scalar.Dynamics.Einstein.MarkedWords.SquareCounts
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection

/-! `sp:II:letters`. The same two-colour rotation as in the registered fit. Its clipped
square travels only a constant multiple of the entering threshold up to a rapid Hilbert
error, in either sign. -/

noncomputable section
open Filter Set NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open private splitting_timeOne_inverse from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants} {N : ℕ}

local instance squareRotationRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

theorem clipped_rotation (C : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) {Z : Unitary H H} (hZ : w.Rotation C R ρ S Z) :
    let E := clippedSquareSpectrum S c.hbar
    SquareMotion E Z ∧ SquareMotion E Z.symm := by
  intro E
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  obtain ⟨K,hK,hBound⟩ := wickVertexDyadic_projectedWindow_annularBound C c R hρ hρ₀ hρ₁
  obtain ⟨Q,hQ,θ₀,hθ₀,price⟩ := clipped_colour_price w hd hcap hK
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  let r (n : ℕ) := (2 : ℝ)^(w.d+n)
  let ℓ (n : ℕ) := wickVertexDyadicStageLength (w.J n)
  let e (n : ℕ) := c.hbar/(24*r n*ℓ n)
  let D (j : ℕ) := (2*w.C₁+1)*((j : ℝ)+1)
  let D' (j : ℕ) := 2*c.hbar*D j
  have hħ := c.quantum
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hℓ (n : ℕ) : 1 ≤ ℓ n := (price n).1
  have hl (n : ℕ) : 0 < ℓ n := zero_lt_one.trans_le (hℓ n)
  have hD (j : ℕ) : 0 ≤ D j := by dsimp only [D]; positivity
  have hCast : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hD' : Tendsto D' atTop atTop :=
    (hCast.const_mul_atTop (show 0 < 2*w.C₁+1 by positivity)).const_mul_atTop
      (show 0 < 2*c.hbar by positivity)
  let T (i : Fin 2) (j n : ℕ) := wickVertexDyadic_projectedShell S c.hbar
    (w.C₁/r n) (w.C₂/(r n)^2) (U i j n + (U i j n).adjoint)
  let s (i : Fin 2) (M : ℕ) := wickVertexDyadic_colourBlockPrefix w.d i M
  let A (i : Fin 2) (M j : ℕ) := ∑ n ∈ s i M, T i j n
  have hSelf (i : Fin 2) (M j : ℕ) : IsSelfAdjoint (A i M j) := by
    change star (∑ n ∈ s i M, T i j n) = ∑ n ∈ s i M, T i j n
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (w.C₁/r n) (w.C₂/(r n)^2) _ ?_
    change star (U i j n + star (U i j n)) = U i j n + star (U i j n)
    rw [star_add,star_star,add_comm]
  have hPrefix (i : Fin 2) (M j : ℕ) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) θ₀) (x y : H.E) :
      let G := E.bounded (closingColourExpSymbol (D' j) θ)
      let J := E.bounded (closingColourHalfEnergySymbol (D' j))
      ‖⟪x, G (A i M j y) - A i M j (G y)⟫_ℂ‖ ≤
        288*Q*θ * (‖J x‖ * ‖J (G y)‖) := by
    intro G J
    let X (n : ℕ) := wickVertexDyadic_clippedCountWeight S c.hbar (r n) (ℓ n) (D j)
    have hp (n : ℕ) := div_nonneg (sq_nonneg (e n)) (hl n).le
    rw [mul_assoc (288 : ℝ)]
    refine clipped_square_sum (s i M) G J (T i j) X (fun n => (e n)^2/ℓ n) hp x y
      (mul_nonneg hQ hθ.1) ?_ (clipped_count_bessel S w.d ℓ hℓ hħ (hD j)
        (s i M) (fun n _ => (price n).2.1))
    intro n _
    let δ := K*(ℓ n)^120*(r n)⁻¹*Real.sqrt ((w.cap n : ℝ)+1)
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have hForm (u v : H.E) :
        ‖⟪u, T i j n v⟫_ℂ‖ ≤ δ * (‖X n u‖ * ‖X n v‖) := by
      dsimp only [X]
      rw [wickVertexDyadic_clippedCountWeight_norm S hħ (hr n) (hl n),
        wickVertexDyadic_clippedCountWeight_norm S hħ (hr n) (hl n)]
      exact hBound (hr n) (hℓ n) (w.I n) (w.meets n) S (hD j) (w.cap n)
        (w.F n) (w.bounded n) (U i j n) (hU i j n) _ _ u v
    exact (clipped_square_exp_shell C R ρ S (hr n) (hℓ n) (hD j)
      (div_pos hC₁ (hr n)) (div_pos hC₂ (sq_pos_of_pos (hr n))) hδ hθ.1
      (w.I n) (w.meets n) (w.cap n) (w.F n) (U i j n) (hU i j n) (price n).2.1
      hForm x y).trans (mul_le_mul_of_nonneg_right ((price n).2.2 θ hθ) (by positivity))
  have hMove (i : Fin 2) (t : ℝ) : SquareMotion E (V i t) :=
    square_motion_limit E (clippedSquare_positive S c.hbar) (hSelf i) hD'
      (mul_nonneg (by norm_num) hQ) hθ₀ (hPrefix i) (-t/c.hbar)
      (fun M => W i M (-t/c.hbar)) (fun M => hW i M _) (fun v => (hV i v).tendsto_at t)
  have hInv (i : Fin 2) := splitting_timeOne_inverse C R hρ hρ₀ hρ₁ w hd S i
    (U i) (W i) (V i) (hU i) (hW i) (hV i)
  rw [LinearIsometryEquiv.symm_trans,hInv,hInv]
  exact ⟨(hMove 0 1).trans (hMove 1 1),(hMove 1 (-1)).trans (hMove 0 (-1))⟩

open QG.Scalar.Integration.RegisteredSplitting

theorem clipped_inner {j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube 25 ε j₀ W) :
    let E := clippedSquareSpectrum completedSectors c.hbar
    SquareMotion E Z.inner.map ∧ SquareMotion E Z.inner.map.symm :=
  clipped_rotation cube (ramp c) (profile_spec c).1 (profile_edges c).1
    (profile_edges c).2 Z.window Z.start (fun n => (Z.scheduled.cap n).le)
    completedSectors Z.rotation

end QG.Scalar.Fields
