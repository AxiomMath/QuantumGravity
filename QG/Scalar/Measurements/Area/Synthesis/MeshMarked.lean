import QG.Scalar.Measurements.Area.Synthesis.MeshJets

/-! An own-pair approximation only uses the small errors on supports
that touch a marked first leg. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Type} [DecidableEq α]

theorem AffineQuadratic.marked_mixed_cell_error (F : AffineQuadratic V) (z : V)
    (d : α → V) (P : Finset (Finset α)) (legs first : Finset α)
    (hP : P ⊆ singletonPairSupports legs)
    (hCover : P.biUnion id = legs) (hDegree : coverDegree id P = legs.card)
    (principal : Finset α → ℂ)
    (hFirst : ∀ s ∈ P, ∃ a ∈ s ∩ first, ∀ s' ∈ P, s' ≠ s → a ∉ s')
    {δ B ε : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hStep : δ * B ≤ 1) (hε : 0 ≤ ε)
    (hCoeff : ∀ s ∈ singletonPairSupports legs, ‖F.vertexCoeff z d δ s‖ ≤ B / 2)
    (hPrincipal : ∀ s ∈ P, ‖principal s‖ ≤ B)
    (hOwn : ∀ s ∈ P, ‖F.vertexCoeff z d δ s - principal s‖ ≤ ε)
    (hVanishing : ∀ s ∈ singletonPairSupports legs, s ∉ P →
      (s ∩ first).Nonempty → ‖F.vertexCoeff z d δ s‖ ≤ ε) :
    ‖normalizedDifference δ legs (fun D => Complex.exp (F.value (z + ∑ i ∈ D, δ • d i))) -
      Complex.exp (F.value z) * ∏ s ∈ P, principal s‖ ≤
      ‖Complex.exp (F.value z)‖ * (2 : ℝ)^(singletonPairSupports legs).card *
        ((legs.card : ℝ) * (ε + δ * B^2) * B^legs.card + δ * B^(legs.card+1)) := by
  let ideal (s : Finset α) :=
    if s ∈ P then principal s else if (s ∩ first).Nonempty then 0 else F.vertexCoeff z d δ s
  have hOwnIdeal : (∏ s ∈ P, ideal s) = ∏ s ∈ P, principal s :=
    prod_congr rfl fun s hs => by simp only [ideal, hs, ite_true]
  rw [← hOwnIdeal]
  refine F.mixed_vertex_error z d _ P legs rfl hP hCover hDegree ideal ?_ hδ hB hStep hε
    hCoeff ?_ ?_
  · intro s hs
    obtain ⟨a, ha, hSep⟩ := hFirst s hs
    obtain ⟨has, haf⟩ := mem_inter.mp ha
    refine ⟨a, has, fun s' _ hne has' => ?_⟩
    have hs' : s' ∉ P := fun hm => hSep s' hm hne has'
    simp only [ideal, hs', ite_false, show (s' ∩ first).Nonempty from ⟨a, mem_inter.mpr ⟨has', haf⟩⟩, ite_true]
  · intro s hs
    by_cases hp : s ∈ P
    · simpa only [ideal, hp, ite_true] using hPrincipal s hp
    · by_cases hm : (s ∩ first).Nonempty
      · simpa only [ideal, hp, hm, ite_false, ite_true, norm_zero] using
          (zero_le_one.trans hB)
      · simp only [ideal, hp, hm, ite_false]
        exact (hCoeff s hs).trans (by linarith only [hB])
  · intro s hs
    by_cases hp : s ∈ P
    · simpa only [ideal, hp, ite_true] using hOwn s hp
    · by_cases hm : (s ∩ first).Nonempty
      · simpa only [ideal, hp, hm, ite_false, ite_true, sub_zero] using hVanishing s hs hp hm
      · simpa only [ideal, hp, hm, ite_false, sub_self, norm_zero] using hε

end QG.Scalar.Measurements.Area.Synthesis
