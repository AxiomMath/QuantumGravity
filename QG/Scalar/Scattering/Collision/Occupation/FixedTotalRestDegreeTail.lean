import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCommon
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
import QG.Scalar.Scattering.Collision.Generators.OrdinaryPairTail
import QG.Recognition.Transport

/-! Exact ordinary degree truncation and a uniform common-fibre tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition

local notation "UnitRest" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem higherOrdinaryBlock_degree_split (A : CollisionData) (c : Constants) (N : ℕ) :
    higherOrdinaryBlock A c univ = higherOrdinaryBlock A c (Iic N) + higherOrdinaryBlock A c (Ioi N) := by
  ext r s
  by_cases h : 5 ≤ r+s
  · by_cases hn : r+s ≤ N
    · simp [higherOrdinaryBlock, h, hn, not_lt.mpr hn]
    · simp [higherOrdinaryBlock, h, hn, Nat.lt_of_not_ge hn]
  · simp [higherOrdinaryBlock, h]

/-- The high-degree part of the transported ordinary operator tends to zero
in operator norm, uniformly over every fixed lab-energy ceiling. -/
theorem exists_fixedTotalRestOrdinary_degreeTail (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) {D : ℝ}, 0 ≤ D →
        ∃ K : ∀ {P : Four} (hP : P ∈ futureCone), P.1 ≤ D → Set ℕ →
            Op (fixedTotalOccupationSumHilbert P hP),
          (∀ {P} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) S,
            IsSelfAdjoint (K hP hPD S) ∧
            ∀ u v : fixedTotalFiniteOccupations P hP,
              ⟪(v : FixedTotalOccupationSum P hP), K hP hPD S u⟫_ℂ =
                fixedTotalOccupationCoreElement (higherOrdinaryBlock A c S) u v) ∧
          (∀ {P} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) N,
            let e : Unitary UnitRest (fixedTotalOccupationSumHilbert P hP) :=
              fixedTotalOccupationSumUnitary P hP
            ‖carry e.symm (K hP hPD univ) - carry e.symm (K hP hPD (Iic N))‖ ≤
              ∑' d, ordinaryDegreeBudget (c.vertex*D) 0 (Ioi N) d) ∧
          Tendsto (fun N => ∑' d, ordinaryDegreeBudget (c.vertex*D) 0 (Ioi N) d) atTop (𝓝 0) := by
  obtain ⟨R,hR,hpos,hcapR,ho⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  refine ⟨R,hR,hpos,hcapR,?_⟩
  intro A hA c D hD
  have hr {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (S : Set ℕ) := ho A hA c hD hP hPD S
  let K {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (S : Set ℕ) := (hr hP hPD S).2.2.choose
  have hK {P : Four} (hP : P ∈ futureCone) (hPD : P.1 ≤ D) (S : Set ℕ) :=
    (hr hP hPD S).2.2.choose_spec
  refine ⟨@K, ?_, ?_,
    ordinaryDegreeBudget_tail_tendsto (mul_nonneg (vertex_pos c).le hD)⟩
  · intro P hP hPD S
    exact ⟨(hK hP hPD S).1, (hK hP hPD S).2.2⟩
  intro P hP hPD N e
  let Hₚ := fixedTotalOccupationSumHilbert P hP
  let T := fixedTotalFiniteOccupations P hP
  have hd := dense_fixedTotalFiniteOccupations P hP
  have hsplit : K hP hPD univ = K hP hPD (Iic N) + K hP hPD (Ioi N) := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on hd (K hP hPD univ).continuous
      ((K hP hPD (Iic N)).continuous.add (K hP hPD (Ioi N)).continuous)
    intro u hu
    let u' : T := ⟨u,hu⟩
    apply (hd.denseRange_val : DenseRange ((fixedTotalFiniteOccupations P hP).subtype : T → Hₚ.E)).eq_of_inner_right ℂ
    intro v
    change ⟪(v : Hₚ.E), K hP hPD univ u'⟫_ℂ =
      ⟪(v : Hₚ.E), K hP hPD (Iic N) u' + K hP hPD (Ioi N) u'⟫_ℂ
    rw [inner_add_right, (hK hP hPD univ).2.2, (hK hP hPD (Iic N)).2.2,
      (hK hP hPD (Ioi N)).2.2, higherOrdinaryBlock_degree_split A c N]
    exact fixedTotalOccupationCoreElement_add_blocks _ _ (hr hP hPD (Iic N)).1
      (hr hP hPD (Ioi N)).1 u' v
  have he : carry e.symm (K hP hPD univ) - carry e.symm (K hP hPD (Iic N)) =
      carry e.symm (K hP hPD (Ioi N)) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [sub_apply, hsplit, @carryApply UnitRest Hₚ e.symm _ u,
      @carryApply UnitRest Hₚ e.symm _ u, @carryApply UnitRest Hₚ e.symm _ u]
    rw [add_apply, map_add, add_sub_cancel_left]
  rw [he]
  exact (carryBound _ _).trans (hK hP hPD (Ioi N)).2.1

end QG.Scalar.Scattering
