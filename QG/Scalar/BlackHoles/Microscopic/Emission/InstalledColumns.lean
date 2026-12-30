import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Canonical.BlackHoles.ClockChart

/-! Relate the constructed defect operator and full output reserve to the
canonical placement and the occupied clock coordinate. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace Classical

namespace QG.Scalar.Microscopic

open QG.Scalar.Binding.BindingCompletion

variable {H : Hilbert}

/-- The installed rotating column uses occupied after emission, in physical
operator order. -/
def installedImage (X Y : Unitary H H) (second : Op H) : Op H :=
  unitaryOp X * unitaryOp Y * second

@[simp] theorem installedImage_apply (X Y : Unitary H H) (second : Op H) (v : H.E) :
    installedImage X Y second v = X (Y (second v)) := rfl

theorem installedImage_initial (X Y : Unitary H H) (D : DefectData H) :
    (installedImage X Y D.second).adjoint * installedImage X Y D.second = D.source := by
  apply (head_laws D.source _ D.sourceProjection _).2
  intro v
  rw [installedImage_apply, X.norm_map, Y.norm_map]
  exact D.second_norm v

/-- Orthogonality of the full completed columns passes through the two
common unitaries, including both defect reserves. -/
theorem installedImage_orthogonal (X Y : Unitary H H) (D D' : DefectData H)
    (h : D.second.adjoint * D'.second = 0) :
    (installedImage X Y D.second).adjoint * installedImage X Y D'.second = 0 := by
  ext w
  apply ext_inner_left ℂ
  intro v
  change ⟪v, (installedImage X Y D.second).adjoint (installedImage X Y D'.second w)⟫_ℂ =
    ⟪v, (0 : H.E)⟫_ℂ
  rw [(installedImage X Y D.second).adjoint_inner_right, installedImage_apply, installedImage_apply,
    X.inner_map_map, Y.inner_map_map, ← D.second.adjoint_inner_right]
  change ⟪v, (D.second.adjoint * D'.second) w⟫_ℂ = _
  rw [h, zero_apply]

/-- The occupied inverse of the original late block is orthogonal to the
entire 16r head. This is sufficient for separation of the original and
installed clock columns after the same occupied map. -/
theorem installedImage_apart (X : Unitary H H) (E : Data H) (D : DefectData H)
    (hZ : E.fixed * D.second = D.second) {Q : Op H} (hQ : IsSelfAdjoint Q)
    (h : ∀ v, E.head.adjoint (X.symm (Q v)) = 0) :
    Q * installedImage X (unitary E) D.second = 0 := by
  ext w
  apply ext_inner_left ℂ
  intro v
  change ⟪v, Q (installedImage X (unitary E) D.second w)⟫_ℂ = ⟪v, (0 : H.E)⟫_ℂ
  rw [← Q.adjoint_inner_left, hQ.adjoint_eq, installedImage_apply,
    (EmissionCompletion.transported_second E D hZ w).1,
    ← X.apply_symm_apply (Q v), X.inner_map_map, ← E.head.adjoint_inner_left, h,
    inner_zero_left, inner_zero_right]

/-- Pairwise orthogonality of the full two-column projections follows from
the three cross terms, without requiring that the admitted contraction
have a closed successful subspace. -/
def ClockBlocks.ofColumns {ι : Type} (D : ι → ClockRotationData H)
    (hs : Pairwise (fun i j => (D i).source * (D j).source = 0))
    (hcross : ∀ i j, (D i).source * (D j).image = 0)
    (ht : Pairwise (fun i j => (D i).image.adjoint * (D j).image = 0)) :
    ClockBlocks H ι where
  block := D
  apart i j hij := by
    have hz : (D i).image.adjoint * (D j).source = 0 := by
      change star (D i).image * (D j).source = 0
      simpa only [star_mul, (D j).sourceProjection.isSelfAdjoint.star_eq, star_zero] using
        congrArg star (hcross j i)
    have hz₁ : (D i).source * ((D j).image * (D j).image.adjoint) = 0 := by
      rw [← mul_assoc, hcross, zero_mul]
    have hz₂ : (D i).image * (D i).image.adjoint * (D j).source = 0 := by
      rw [mul_assoc, hz, mul_zero]
    have hz₃ : (D i).image * (D i).image.adjoint * ((D j).image * (D j).image.adjoint) = 0 := by
      rw [mul_assoc (D i).image, ← mul_assoc (D i).image.adjoint, ht hij, zero_mul, mul_zero]
    change ((D i).source + (D i).image * (D i).image.adjoint) *
      ((D j).source + (D j).image * (D j).image.adjoint) = 0
    rw [add_mul, mul_add, mul_add, hs hij, hz₁, hz₂, hz₃, add_zero, add_zero]

open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BindingRanges

/-- The half-open patch strip satisfies the canonical closed enclosure in
`copyRange`, with the exact particle counts and scalar legs. -/
theorem vacancy_copyRange {c : Constants} {x : Realized c} {a : ℝ}
    (V : Vacancy x (Set.Ico a (a+1))) {v : x.H.E} (hv : V.reads v) :
    copyRange x a v := by
  intro n
  by_cases h₅ : n = 5
  · subst n
    filter_upwards [hv.2.1] with k hk
    intro σ hσ
    obtain ⟨hE, _, _, hleg⟩ := hk σ hσ
    exact ⟨Or.inl rfl, ⟨hE.1, hE.2.le⟩, fun i => (hleg i).1⟩
  by_cases h₆ : n = 6
  · subst n
    filter_upwards [hv.2.2] with k hk
    intro σ hσ
    obtain ⟨hE, _, _, hleg⟩ := hk σ hσ
    exact ⟨Or.inr rfl, ⟨hE.1, hE.2.le⟩, fun i => (hleg i).1⟩
  · filter_upwards [hv.1 n h₅ h₆] with k hk
    intro σ hσ
    exact (hσ (congrFun hk σ)).elim

/-- Consume the 8r and 16r physical vacancies with the exact canonical
placement laws for the local column. The 16r patch applies to the
entire transported enclosure. -/
theorem placement_column {c : Constants} {x : Realized c} (j : ℕ)
    (D : DefectData x.H) (E : Data x.H)
    (V₀ : Vacancy x (Set.Ico (8*r j) (8*r j+1)))
    (V₁ : Vacancy x (Set.Ico (16*r j) (16*r j+1)))
    (hZ : E.fixed * D.second = D.second)
    (hA : ∀ v, allowed x (r j) (D.admitted v))
    (hD : ∀ v, V₀.reads (D.reserve v))
    (hV : ∀ v, V₁.reads (E.head v)) :
    (D.admitted * D.source = D.admitted ∧ ‖D.admitted‖ ≤ 1 ∧ 0 ≤ D.root ∧
      D.root * D.root = D.source - D.admitted.adjoint * D.admitted ∧
      D.reserve.adjoint * D.reserve = D.source ∧ D.admitted.adjoint * D.reserve = 0 ∧
      ∀ v, allowed x (r j) (D.admitted v) ∧ copyRange x (8*r j) (D.reserve v)) ∧
    ∀ v, D.second v = D.admitted v + D.reserve (D.root v) ∧
      copyRange x (16*r j) (unitary E (D.second v)) := by
  refine ⟨⟨D.supported, D.contraction, D.root_nonnegative, D.root_sq, D.reserveSource, D.apart,
    fun v => ⟨hA v, vacancy_copyRange V₀ (hD v)⟩⟩, fun v => ⟨rfl, ?_⟩⟩
  rw [(EmissionCompletion.transported_second E D hZ v).1]
  exact vacancy_copyRange V₁ (hV (D.second v))

end QG.Scalar.Microscopic
