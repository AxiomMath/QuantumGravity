import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthPropagation
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthIntegral
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthOpening

/-! Rapid hard collision bound relative to the signed kick strength. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering Canonical.CellRegion Canonical.RadialDelay
open private normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c} {M₀ : UpperMesh}

/-- The checked hard collision sum on the literal compensated first-kick
orbit is bounded by the absolute strength times any prescribed inverse
power in the joint graph.
The price is uniform over the unit count window, the two signed free
dates, and all middle rows obeying the stated common shell budget.
The dilation is the original physical inverse dilation after the remaining
free flight. -/
theorem rareReturn_closing_incident_collision_strength_rapid
    {factors : Factors x} (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (m q : ℕ)
    {δ M N a K : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis) (_hx : x.θ.boundary = A.boundary S B)
        (d : Design c M₀) (F : Profiles) (start : ℝ)
        (χ : ℕ → ℝ → ℝ) (V : ℕ → Op x.H)
        {f : Amp}, Amplitude f →
        (∀ k, ¬(δ ≤ ‖k‖ ∧ ‖k‖ ≤ M) → f k = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ (b t σ : ℝ), L*b^2 ≤ 1 →
          let C i := movingOrderedWait_collisionSandwich x d F a start i (χ i) (V i)
          (∀ i, ‖C i‖ ≤ K*scale i) →
          let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
          let v := x.F.free (t*σ) u
          Summable (fun i => C i v) ∧
          (S.jointEnergy c.hbar 1).graphBound m
            ((x.F.scaling L).symm (x.F.free (t-t*σ) (∑' i, C i v))) (G L/L^q * |b|) := by
  let j := 4*m+4+q
  let k := 3*m+j+2
  let a₀ := c.mass*a
  let P := 4*((2+2*a₀)^m * K * (a₀/4)⁻¹^k)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hP : 0 ≤ P := by dsimp [P, a₀]; positivity
  have hF (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  by_cases hxExists : ∃ B : WhiteBasis, x.θ.boundary = A.boundary S B
  · obtain ⟨B₀, hB₀⟩ := hxExists
    obtain ⟨G₁, hG₁, hKick⟩ := rareReturn_closing_incident_kick_propagate A S (hF B₀ hB₀) k hδ hM hN
    obtain ⟨G₂, hG₂, hG₂₀, hOpen⟩ := rareReturn_closing_incident_opening_joint A S hAssigned w k hδ hM hN
    let G (L : ℝ) := |G₁ L| * G₂ L
    have hG : subpower atTop id G 0 := by
      apply radialSubpower_mul _ hG₂
      intro ε hε
      simpa only [abs_abs] using hG₁ ε hε
    refine ⟨fun L => P*G L, radialSubpower_mul (radialSubpower_const _) hG, ?_⟩
    filter_upwards [hKick, hOpen, rareReturn_closing_incident_hard_edge_eventually (c := c) hδ hM,
      eventually_ge_atTop (1 : ℝ)] with L hKickL hOpenL hEdge hL
    intro B hx d F start χ V f hf hfBand hfN g opening hOpening b t σ hb C hC u v
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hg : Amplitude g := line_valid (dilate_valid hL₀ hf) L
    have hgBand (q : Space3) (hq : ¬(δ/L ≤ ‖q‖ ∧ ‖q‖ ≤ M/L)) : g q = 0 := by
      have hz : f (L • q) = 0 := by
        apply hfBand
        rw [norm_smul, Real.norm_of_nonneg hL₀.le]
        intro hp
        exact hq ⟨(div_le_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.1),
          (le_div_iff₀ hL₀).mpr (by simpa only [mul_comm] using hp.2)⟩
      funext i
      simp [g, dilate, hz]
    have hgN : normAmp g ≤ L*N := by
      have h := normAmp_strength hL₀ hf 1
      rw [mul_one, abs_of_pos hL₀] at h
      exact h.le.trans (mul_le_mul_of_nonneg_left hfN hL₀.le)
    obtain ⟨y, hy, hyN⟩ := hOpenL B hx hg hgBand hgN hOpening
    have hGL : 0 ≤ G L := mul_nonneg (abs_nonneg _) (hG₂₀ L)
    have hMom (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        x.F.energy.graphBound k (A.W S B (((b*s : ℝ) : ℂ) • g) opening)
          (G L * L^(k+2)) := by
      have hb' : L*(b*s)^2 ≤ 1 := by
        rw [mul_pow, ← mul_assoc]
        have hs₂ : s^2 ≤ 1 := (pow_le_pow_left₀ hs.1 hs.2 2).trans_eq (one_pow 2)
        exact (mul_le_of_le_one_right (mul_nonneg hL₀.le (sq_nonneg _)) hs₂).trans hb
      obtain ⟨z, hz, hzN⟩ := hKickL B hf hfBand hfN (b*s) hb' hy
      refine ⟨z, hz, hzN.trans ?_⟩
      calc
        _ ≤ (|G₁ L| * L^k)*‖y‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _)
        _ ≤ (|G₁ L| * L^k)*(G₂ L*L^2) := mul_le_mul_of_nonneg_left hyN (by positivity)
        _ = _ := by rw [pow_add]; dsimp only [G]; ring
    obtain ⟨z, hz, hzN⟩ := rareReturn_closing_incident_strength_integral A S B x.F.energy k b
      hg hOpening (show 0 ≤ G L * L^(k+2) by positivity) hMom
    obtain ⟨hs, y, hy, hyN⟩ := rareReturn_closing_incident_collision_sum A S (hF B hx) B hδ hM hL
      hg hgBand hOpening d F ha start hEdge χ V hK b t σ m j hC hz (fun _ _ => rfl)
    refine ⟨hs, y, hy, hyN.trans ?_⟩
    change 2*((2+2*a₀)^m * K * (a₀/4)⁻¹^k * (L^m/(L^2)^j) * ‖z‖) ≤ _
    have hEq : L^m * L^(k+2) * L^q = (L^2)^j := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      congr 1
      dsimp only [k, j]
      omega
    calc
      _ ≤ P * (L^m/(L^2)^j) * (G L*L^(k+2)) * |b| := by
        have hPrice : 0 ≤ (P/2)*(L^m/(L^2)^j) := by positivity
        convert mul_le_mul_of_nonneg_left hzN hPrice using 1 <;> dsimp only [P] <;> ring
      _ = P*G L/L^q * |b| := by
        field_simp [hL₀.ne']
        linear_combination (P * G L * |b|) * hEq
  · refine ⟨fun _ => 0, radialSubpower_const _, Eventually.of_forall fun _ B hx => ?_⟩
    exact False.elim (hxExists ⟨B, hx⟩)

end QG.Scalar.Fields
