import QG.Scalar.Scattering.Collision.Angular.SubleadingExitBounds
import QG.Scalar.Scattering.Collision.Angular.SubleadingMiddle
import QG.Scalar.Scattering.Collision.Angular.SubleadingExitTail

/-! The full exit estimates from the two-particle column and the higher occupations. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem subleadingDisplacement_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    ‖U (x + y) - (x + y)‖ ≤ ‖U x - x‖ + 2 * ‖y‖ := by
  rw [map_add, show U x + U y - (x + y) = (U x - x) + (U y - y) by abel]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [U.norm_map, two_mul] using norm_sub_le (U y) y

private theorem subleadingSplit_inner {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℂ (E n)] (u v : lp E 2) :
    ⟪v,u⟫_ℂ = ⟪v 0,u 0⟫_ℂ +
      ⟪v - lp.single 2 0 (v 0), u - lp.single 2 0 (u 0)⟫_ℂ := by
  have hleft := lp.inner_single_left (𝕜 := ℂ) 0 (v 0) u
  have hright := lp.inner_single_right (𝕜 := ℂ) 0 (u 0) v
  have hboth : ⟪lp.single 2 0 (v 0), lp.single 2 0 (u 0)⟫_ℂ = ⟪v 0,u 0⟫_ℂ := by
    rw [lp.inner_single_left, lp.single_apply_self]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hleft, hright, hboth]
  abel

private abbrev RestExitSlot (n : ℕ) := (fixedTotalOccupationHilbert n (1,0) unitOccupationTotal_future).E

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The higher-occupation tail preserves the two-column limit and vanishes
uniformly in the middle displacement estimate. -/
theorem subleadingExitBounds (h0 : D.SubleadingSlotBounds) : D.SubleadingExitBounds := by
  obtain ⟨C, hC, R, hRlim, hslot⟩ := h0
  obtain ⟨K, hK, hKlim, hmiddle⟩ := D.middle
  obtain ⟨L, hL, hLlim, htail⟩ := D.subleadingExit_tail D.higher
  refine ⟨C, fun ξ => C + L ξ, fun ξ => C * K ξ + 2 * L ξ, fun ξ => R ξ + (L ξ)^2,
    ?_, ?_, ?_, ?_⟩
  · simpa only [add_zero] using hLlim.const_add C
  · simpa only [mul_zero, add_zero] using (hKlim.const_mul C).add (hLlim.const_mul 2)
  · simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using hRlim.add (hLlim.pow 2)
  intro ξ hξ P G V
  obtain ⟨hR, hzero, hpair⟩ := hslot ξ hξ
  let x (u : Lp ℂ 2 phaseTwo) := subleadingSlotZero (V u)
  let y (u : Lp ℂ 2 phaseTwo) := V u - x u
  have hs (u : Lp ℂ 2 phaseTwo) : V u = x u + y u := by
    dsimp only [y]
    abel
  have hI (u : Lp ℂ 2 phaseTwo) : 0 ≤ subleadingL1 u :=
    integral_nonneg fun a => norm_nonneg (u a)
  have hx (u : Lp ℂ 2 phaseTwo) : ‖x u‖ ≤ ξ * C * subleadingL1 u :=
    (lp.norm_single (E := RestExitSlot) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (V u 0)).trans_le (hzero u)
  have hy (u : Lp ℂ 2 phaseTwo) : ‖y u‖ ≤ ξ * L ξ * subleadingL1 u := htail ξ hξ u
  have hL₀ := hL ξ hξ
  have hK₀ := hK ξ hξ
  refine ⟨add_nonneg hC hL₀,
    add_nonneg (mul_nonneg hC hK₀) (mul_nonneg (by norm_num) hL₀),
    add_nonneg hR (sq_nonneg _), ?_, ?_, ?_⟩
  · intro u
    calc
      _ = ‖x u + y u‖ := congrArg norm (hs u)
      _ ≤ ‖x u‖ + ‖y u‖ := norm_add_le _ _
      _ ≤ ξ * C * subleadingL1 u + ξ * L ξ * subleadingL1 u := add_le_add (hx u) (hy u)
      _ = _ := by ring
  · intro s hs' u
    have hxSupport (n : ℕ) (hn : 0 < n) : x u n = 0 :=
      lp.single_apply_ne (E := RestExitSlot) 2 0 (V u 0) (Nat.ne_of_gt hn)
    have hMx : ‖G.U s (x u) - x u‖ ≤ K ξ * ‖x u‖ := hmiddle ξ hξ s hs' (x u) hxSupport
    calc
      _ = ‖G.U s (x u + y u) - (x u + y u)‖ := congrArg (fun z => ‖G.U s z - z‖) (hs u)
      _ ≤ ‖G.U s (x u) - x u‖ + 2 * ‖y u‖ := subleadingDisplacement_add_le (G.U s) _ _
      _ ≤ K ξ * (ξ * C * subleadingL1 u) + 2 * (ξ * L ξ * subleadingL1 u) :=
        add_le_add (hMx.trans (mul_le_mul_of_nonneg_left (hx u) hK₀))
          (mul_le_mul_of_nonneg_left (hy u) (by norm_num))
      _ = _ := by ring
  · intro u v f g hf hg huf hvg
    have hsplit : ⟪V v,V u⟫_ℂ = ⟪V v 0,V u 0⟫_ℂ + ⟪y v,y u⟫_ℂ :=
      subleadingSplit_inner (E := RestExitSlot) (V u) (V v)
    let a := ⟪V v 0,V u 0⟫_ℂ - (ξ : ℂ)^2 * subleadingPairing subleadingTensorTarget f g
    have ha : ‖a‖ ≤ ξ^2 * R ξ * subleadingL1 v * subleadingL1 u := hpair u v f g hf hg huf hvg
    calc
      _ = ‖a + ⟪y v,y u⟫_ℂ‖ := by
        rw [hsplit]
        dsimp only [a]
        congr 1
        abel
      _ ≤ ‖a‖ + ‖⟪y v,y u⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ξ^2 * R ξ * subleadingL1 v * subleadingL1 u +
          (ξ * L ξ * subleadingL1 v) * (ξ * L ξ * subleadingL1 u) :=
        add_le_add ha ((norm_inner_le_norm (𝕜 := ℂ) (y v) (y u)).trans
          (mul_le_mul (hy v) (hy u) (norm_nonneg _) (mul_nonneg (mul_nonneg hξ.le hL₀) (hI v))))
      _ = _ := by ring

end SmoothMixedCollision
end QG.Scalar.Scattering
