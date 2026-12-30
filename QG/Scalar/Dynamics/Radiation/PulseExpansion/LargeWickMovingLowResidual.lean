import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLow

/-! The symmetric residual of a displaced bounded generator and a Stone column. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral QG.Scalar.Fields

set_option autoImplicit false

variable {H : Hilbert} {V : Submodule ℂ H.E} {Y : Spectrum H}

/-- Restrict the displaced generator, the undisplaced generator, the real
scalar and the ordinary Stone column to the same input domain. -/
def idealColourFinite_movingResidual (D : Unitary H H) (A₀ : Op H) (r κ : ℝ)
    (hY : V ≤ Y.operator.domain) (Q : V →ₗ[ℂ] H.E) : V →ₗ[ℂ] H.E :=
  D.symm.toLinearMap.comp (A₀.toLinearMap.comp (D.toLinearMap.comp V.subtype)) -
    A₀.toLinearMap.comp V.subtype - (r : ℂ) • V.subtype -
    ((κ⁻¹ : ℝ) : ℂ) • Y.operator.toFun.comp (Submodule.inclusion hY) - Q

theorem idealColourFinite_movingResidual_apply (D : Unitary H H) (A₀ : Op H) (r κ : ℝ)
    (hY : V ≤ Y.operator.domain) (Q : V →ₗ[ℂ] H.E) (v : V) {y : H.E} (hy : Graph Y.operator v y) :
    idealColourFinite_movingResidual D A₀ r κ hY Q v =
      D.symm (A₀ (D (v : H.E))) - A₀ v - r • (v : H.E) - κ⁻¹ • y - Q v := by
  have hy' := graphUnique (show Graph Y.operator (v : H.E) (Y.operator ⟨v, hY v.property⟩)
    from ⟨hY v.property, rfl⟩) hy
  simp only [idealColourFinite_movingResidual, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, Submodule.coe_subtype, Complex.coe_smul]
  change D.symm (A₀ (D (v : H.E))) - A₀ v - r • (v : H.E) -
    κ⁻¹ • Y.operator ⟨v, hY v.property⟩ - Q v = _
  rw [hy']

theorem idealColourFinite_movingResidual_symmetric (D : Unitary H H)
    {A₀ : Op H} (hA₀ : IsSelfAdjoint A₀) (r κ : ℝ)
    (hY : V ≤ Y.operator.domain) {Q : V →ₗ[ℂ] H.E}
    (hQ : ∀ u v : V, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ)
    (u v : V) :
    ⟪idealColourFinite_movingResidual D A₀ r κ hY Q u, (v : H.E)⟫_ℂ =
      ⟪(u : H.E), idealColourFinite_movingResidual D A₀ r κ hY Q v⟫_ℂ := by
  let uY := Y.operator ⟨u, hY u.property⟩
  let vY := Y.operator ⟨v, hY v.property⟩
  have huY : Graph Y.operator (u : H.E) uY := ⟨hY u.property, rfl⟩
  have hvY : Graph Y.operator (v : H.E) vY := ⟨hY v.property, rfl⟩
  have hS : ⟪uY, (v : H.E)⟫_ℂ = ⟪(u : H.E), vY⟫_ℂ :=
    symmetricPair (realSymmetric Y (f := id) measurable_id) huY hvY
  have hD : ⟪D.symm (A₀ (D (u : H.E))), (v : H.E)⟫_ℂ =
      ⟪(u : H.E), D.symm (A₀ (D (v : H.E)))⟫_ℂ := by
    calc
      _ = ⟪A₀ (D (u : H.E)), D (v : H.E)⟫_ℂ := by
        rw [← D.inner_map_map (D.symm (A₀ (D (u : H.E)))) (v : H.E), D.apply_symm_apply]
      _ = ⟪D (u : H.E), A₀ (D (v : H.E))⟫_ℂ := hA₀.isSymmetric _ _
      _ = _ := by rw [← D.inner_map_map (u : H.E) (D.symm (A₀ (D (v : H.E)))), D.apply_symm_apply]
  have hA : ⟪A₀ (u : H.E), (v : H.E)⟫_ℂ = ⟪(u : H.E), A₀ (v : H.E)⟫_ℂ := hA₀.isSymmetric _ _
  rw [idealColourFinite_movingResidual_apply D A₀ r κ hY Q u huY,
    idealColourFinite_movingResidual_apply D A₀ r κ hY Q v hvY]
  simp only [inner_sub_left, inner_sub_right, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hD, hA, hS, hQ u v]

/-- The low-side estimate uses the actual Stone outputs on the incoming and
weighted columns. The same Stone realization appears in both graph tests. -/
theorem idealColourFinite_moving_residual_low_commutator
    (E : Spectrum H) (hE : E.nonnegative) (D : Unitary H H) {A₀ : Op H}
    (hA₀ : IsSelfAdjoint A₀) (r κ : ℝ) (hY : (E.power 253).domain ≤ Y.operator.domain)
    (Q : (E.power 253).domain →ₗ[ℂ] H.E)
    (hQ : ∀ u v : (E.power 253).domain, ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ)
    (m : ℕ) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hLow : ∀ u : (E.power 253).domain, E.P (Iic d) u = (u : H.E) →
      ∀ {y : H.E}, Graph Y.operator u y →
        ‖D.symm (A₀ (D (u : H.E))) - A₀ u - r • (u : H.E) - κ⁻¹ • y - Q u‖ ≤ ε * ‖(u : H.E)‖)
    (v : (E.power 253).domain) :
    let W := E.bounded (wickVertexDyadic_homogeneousCut (m : ℝ) (d^m))
    ∃ h : W (v : H.E) ∈ (E.power 253).domain,
      ∀ {y yw : H.E}, Graph Y.operator v y → Graph Y.operator (W (v : H.E)) yw →
        ‖W (D.symm (A₀ (D (v : H.E))) - A₀ v - r • (v : H.E) - κ⁻¹ • y - Q v) -
          (D.symm (A₀ (D (W (v : H.E)))) - A₀ (W (v : H.E)) - r • W (v : H.E) -
            κ⁻¹ • yw - Q ⟨W (v : H.E), h⟩)‖ ≤ 4 * d^m * ε * ‖(v : H.E)‖ := by
  intro W
  let R := idealColourFinite_movingResidual D A₀ r κ hY Q
  have hLowR (u : (E.power 253).domain) (hu : E.P (Iic d) u = (u : H.E)) :
      ‖R u‖ ≤ ε * ‖(u : H.E)‖ := by
    obtain ⟨y, hy⟩ := graphExists.mp (hY u.property)
    rw [show R u = _ from idealColourFinite_movingResidual_apply D A₀ r κ hY Q u hy]
    exact hLow u hu hy
  obtain ⟨hw, hcomm⟩ := idealColourFinite_moving_low_commutator E hE R
    (idealColourFinite_movingResidual_symmetric D hA₀ r κ hY hQ) m hd hε hLowR v
  refine ⟨hw, ?_⟩
  intro y yw hy hyw
  rw [show R v = _ from idealColourFinite_movingResidual_apply D A₀ r κ hY Q v hy,
    show R ⟨W (v : H.E), hw⟩ = _ from
      idealColourFinite_movingResidual_apply D A₀ r κ hY Q ⟨W (v : H.E), hw⟩ hyw] at hcomm
  exact hcomm

end QG.Scalar.Dynamics.Radiation
