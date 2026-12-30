import QG.Scalar.Scattering.DatedPackets.DatedLowerEntry

/-! The two signed gated shifts in the mixed lower-flow pairing. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical

open private conversion_adjoint_free from QG.Scalar.Scattering.Clustering.FastConversionDifference

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- When the incoming column misses the lowering, the two-date pairing has
the signed raising as its linear term, with a uniform order-`b^8` error. -/
theorem softMark_linear (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      finiteCount x N u → finiteCount x N v → ∀ t s : ℝ,
      let A := hardShiftGatedRaising (x := x) L.shifts.small.1 hp.half
      let J := delayFreeConjugate x A
      (∀ r : ℝ, A.adjoint (x.F.free r u) = 0) →
      ‖⟪datedLower L s v,datedLower L t u⟫_ℂ - ⟪v,u⟫_ℂ -
        (⟪v,J t u⟫_ℂ - ⟪v,J s u⟫_ℂ)‖ ≤ C*b^8*‖u‖*‖v‖ := by
  obtain ⟨η, hη, K, hK, hcol⟩ := datedLower_linear L hp h g gain N
  refine ⟨η, hη, 2*K+K^2, by positivity, ?_⟩
  intro b hb hb₁ hsmall u v heu hev hnu hnv t s R J hMiss
  let S := delayFreeConjugate x (hardShiftGatedSkew L.shifts.small.1 hp.half)
  let U := datedLower L t u - u
  let V := datedLower L s v - v
  obtain ⟨hu, hu'⟩ := hcol hb hb₁ hsmall heu hnu t
  obtain ⟨hv, hv'⟩ := hcol hb hb₁ hsmall hev hnv s
  have hIncoming (r : ℝ) : S r u = J r u := by
    simp only [S, J, delayFreeConjugate_apply, hardShiftGatedSkew, sub_apply]
    change x.F.free (-r) (R (x.F.free r u) - R.adjoint (x.F.free r u)) =
      x.F.free (-r) (R (x.F.free r u))
    rw [hMiss r, sub_zero]
  have hAdj (r : ℝ) : (S r).adjoint = -S r := by
    dsimp only [S]
    rw [conversion_adjoint_free, hardShiftGatedSkew_adjoint]
    simp only [delayFreeConjugate, mul_neg, neg_mul]
  have hOutgoing : ⟪S s v,u⟫_ℂ = -⟪v,J s u⟫_ℂ := by
    rw [← (S s).adjoint_inner_right, hAdj, neg_apply, inner_neg_right, hIncoming s]
  have hExpand :
      ⟪datedLower L s v,datedLower L t u⟫_ℂ - ⟪v,u⟫_ℂ -
        (⟪v,J t u⟫_ℂ - ⟪v,J s u⟫_ℂ) =
      ⟪v,U - S t u⟫_ℂ + ⟪V - S s v,u⟫_ℂ + ⟪V,U⟫_ℂ := by
    simp only [U, V, inner_sub_left, inner_sub_right, hIncoming t, hOutgoing]
    abel
  have hRight : ‖⟪v,U - S t u⟫_ℂ‖ ≤ K*b^8*‖u‖*‖v‖ := calc
    _ ≤ ‖v‖ * ‖U - S t u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (K*b^8*‖u‖) := mul_le_mul_of_nonneg_left hu' (norm_nonneg _)
    _ = _ := by ring
  have hLeft : ‖⟪V - S s v,u⟫_ℂ‖ ≤ K*b^8*‖u‖*‖v‖ := calc
    _ ≤ ‖V - S s v‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ (K*b^8*‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
    _ = _ := by ring
  have hCross : ‖⟪V,U⟫_ℂ‖ ≤ K^2*b^8*‖u‖*‖v‖ := calc
    _ ≤ ‖V‖ * ‖U‖ := norm_inner_le_norm _ _
    _ ≤ (K*b^4*‖v‖) * (K*b^4*‖u‖) := mul_le_mul hv hu (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rw [hExpand]
  calc
    _ ≤ (‖⟪v,U - S t u⟫_ℂ‖ + ‖⟪V - S s v,u⟫_ℂ‖) + ‖⟪V,U⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (K*b^8*‖u‖*‖v‖ + K*b^8*‖u‖*‖v‖) + K^2*b^8*‖u‖*‖v‖ :=
      add_le_add (add_le_add hRight hLeft) hCross
    _ = _ := by ring

end QG.Scalar.Scattering
