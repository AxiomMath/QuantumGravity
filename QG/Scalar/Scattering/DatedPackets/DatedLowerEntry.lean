import QG.Scalar.Scattering.DatedPackets.DatedLowerLinear

/-! Two-date pairings of the lower flow on finite occupations. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- The dated lower flow changes the pairing by order `b^4` at energy cap
`b^5`. If both columns miss the raising adjoint at every date, the change
is of order `b^8`. -/
theorem datedLower_entry (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      finiteCount x N u → finiteCount x N v → ∀ t s : ℝ,
      let A := hardShiftGatedRaising (x := x) L.shifts.small.1 hp.half
      let e := ⟪datedLower L s v, datedLower L t u⟫_ℂ - ⟪v,u⟫_ℂ
      ‖e‖ ≤ C*b^4*‖u‖*‖v‖ ∧
      ((∀ r : ℝ, A.adjoint (x.F.free r u) = 0) →
        (∀ r : ℝ, A.adjoint (x.F.free r v) = 0) → ‖e‖ ≤ C*b^8*‖u‖*‖v‖) := by
  obtain ⟨η,hη,K,hK,hcol⟩ := datedLower_linear L hp h g gain N
  refine ⟨η,hη,2*K+K^2,by positivity,?_⟩
  intro b hb hb₁ hsmall u v heu hev hnu hnv t s R e
  let U := datedLower L t u - u
  let V := datedLower L s v - v
  let J := delayFreeConjugate x (hardShiftGatedSkew L.shifts.small.1 hp.half)
  obtain ⟨hu,hu'⟩ := hcol hb hb₁ hsmall heu hnu t
  obtain ⟨hv,hv'⟩ := hcol hb hb₁ hsmall hev hnv s
  have hExpand : e = ⟪v,U⟫_ℂ + ⟪V,u⟫_ℂ + ⟪V,U⟫_ℂ := by
    simp only [e, U, V, inner_sub_left, inner_sub_right]
    abel
  have hCross : ‖⟪V,U⟫_ℂ‖ ≤ K^2*b^8*‖u‖*‖v‖ := by
    calc
      _ ≤ ‖V‖*‖U‖ := norm_inner_le_norm _ _
      _ ≤ (K*b^4*‖v‖) * (K*b^4*‖u‖) :=
        mul_le_mul hv hu (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hEstimate (i : ℕ) (hi : i ≤ 8)
      (hU : ‖⟪v,U⟫_ℂ‖ ≤ K*b^i*‖u‖*‖v‖) (hV : ‖⟪V,u⟫_ℂ‖ ≤ K*b^i*‖u‖*‖v‖) :
      ‖e‖ ≤ (2*K+K^2)*b^i*‖u‖*‖v‖ := by
    have hCross' := hCross.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ hi) (sq_nonneg K))
      (norm_nonneg u)) (norm_nonneg v))
    rw [hExpand]
    calc
      _ ≤ (‖⟪v,U⟫_ℂ‖ + ‖⟪V,u⟫_ℂ‖) + ‖⟪V,U⟫_ℂ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (K*b^i*‖u‖*‖v‖ + K*b^i*‖u‖*‖v‖) + K^2*b^i*‖u‖*‖v‖ :=
        add_le_add (add_le_add hU hV) hCross'
      _ = _ := by ring
  constructor
  · apply hEstimate 4 (by decide)
    · calc
        _ ≤ ‖v‖*‖U‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖*(K*b^4*‖u‖) := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ = _ := by ring
    · calc
        _ ≤ ‖V‖*‖u‖ := norm_inner_le_norm _ _
        _ ≤ (K*b^4*‖v‖)*‖u‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
        _ = _ := by ring
  · intro hMissU hMissV
    have hMiss (r : ℝ) (a w : x.H.E) (ha : R.adjoint (x.F.free r a) = 0)
        (hw : R.adjoint (x.F.free r w) = 0) : ⟪w,J r a⟫_ℂ = 0 := by
      simp only [J, delayFreeConjugate_apply, ← delay_free_adjoint r,
        ContinuousLinearMap.adjoint_inner_right, hardShiftGatedSkew, sub_apply, inner_sub_right]
      change ⟪x.F.free r w, R (x.F.free r a)⟫_ℂ -
        ⟪R (x.F.free r w), x.F.free r a⟫_ℂ = 0
      rw [← R.adjoint_inner_left, ← R.adjoint_inner_right, hw, ha,
        inner_zero_left, inner_zero_right, sub_zero]
    have hU : ⟪v,U - J t u⟫_ℂ = ⟪v,U⟫_ℂ := by
      rw [inner_sub_right, hMiss t u v (hMissU t) (hMissV t), sub_zero]
    have hV : ⟪V - J s v,u⟫_ℂ = ⟪V,u⟫_ℂ := by
      have hZero : ⟪J s v,u⟫_ℂ = 0 := by
        rw [← inner_conj_symm (J s v) u, hMiss s v u (hMissV s) (hMissU s), map_zero]
      rw [inner_sub_left, hZero, sub_zero]
    apply hEstimate 8 le_rfl
    · rw [← hU]
      calc
        _ ≤ ‖v‖*‖U - J t u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖*(K*b^8*‖u‖) := mul_le_mul_of_nonneg_left hu' (norm_nonneg _)
        _ = _ := by ring
    · rw [← hV]
      calc
        _ ≤ ‖V - J s v‖*‖u‖ := norm_inner_le_norm _ _
        _ ≤ (K*b^8*‖v‖)*‖u‖ := mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
        _ = _ := by ring

end QG.Scalar.Scattering
