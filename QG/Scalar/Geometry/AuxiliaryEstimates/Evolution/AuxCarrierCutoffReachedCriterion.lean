import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEndpointRestart
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierCutoffFieldBound

/-! Signed continuation for the actual compressed carrier field. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def cylinderStateCut (n : ℕ) : CylinderReducedState →L[ℝ] CylinderReducedState :=
  ContinuousLinearMap.pi fun k => ((cylinderCut n).restrictScalars ℝ).comp (ContinuousLinearMap.proj k)

private theorem cylinderStateCut_apply (n : ℕ) (u : CylinderReducedState) (k : ReducedState) :
    cylinderStateCut n u k = cylinderCut n (u k) := rfl

private theorem eqOn_cylinderStateCut_of_hasDerivAt {F : CylinderReducedState → CylinderReducedState}
    (n : ℕ) {T : ℝ} (hT : 0 < T) (u : ℝ → CylinderReducedState)
    (h₀ : cylinderStateCut n (u 0) = u 0)
    (hu : ∀ t ∈ Ioo (-T) T, HasDerivAt u (cylinderStateCut n (F (u t))) t) :
    ∀ t ∈ Ioo (-T) T, cylinderStateCut n (u t) = u t := by
  let P := cylinderStateCut n
  have hid (w : CylinderReducedState) : P (P w) = P w := by
    funext k
    exact cylinderCut_idem n (w k)
  let w (t : ℝ) := P (u t) - u t
  have hd (t : ℝ) (ht : t ∈ Ioo (-T) T) : HasDerivAt w 0 t :=
    ((P.hasFDerivAt.comp_hasDerivAt t (hu t ht)).sub (hu t ht)).congr_deriv (by rw [hid, sub_self])
  have he : EqOn w (fun _ => (0 : CylinderReducedState)) (Ioo (-T) T) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · exact (differentiable_const _).differentiableOn
    · intro t ht
      rw [(hd t ht).deriv, deriv_const]
    · exact ⟨neg_lt_zero.mpr hT, hT⟩
    · simp [w, P, h₀]
  exact fun t ht => sub_eq_zero.mp (he ht)

private theorem cylinderCompressedField_cut_eq {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (hCut : cylinderStateCut n u = u)
    (hMass : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1) :
    cylinderStateCut n (cylinderCompressedField P M s n Q a u) = cylinderCompressedField P M s n Q a u := by
  funext k
  rw [cylinderStateCut_apply]
  rcases k with j | ⟨b,j⟩
  · exact congrFun hCut (.inr (0,j))
  · induction b using Fin.cases with
    | succ i => exact cylinderCut_cutDerivative Q n i (u (.inr (0,j)))
    | zero =>
      change cylinderCut n (Ring.inverse (cylinderTimeBlock n
        (cylinderMassSource M s (configurationSources s n a u)))
        (cylinderCut n (cylinderBeforeDivision P M s n Q a u j))) = _
      exact (cylinderTimeBlock_inverse_projected n _ hMass _).1

private theorem cylinderFlow_spatial_compatibility {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    {T : ℝ} (hT : 0 < T) (u : ℝ → CylinderReducedState)
    (h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)))
    (hu : ∀ t ∈ Ioo (-T) T, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t) :
    ∀ t ∈ Ioo (-T) T, ∀ j (i : Axis), u t (.inr (i.succ,j)) =
      cylinderCut n (v₀ (i.succ,j)) + cylinderCutDerivative Q n i (u t (.inl j)) := by
  intro t ht j i
  let D := (cylinderCutDerivative Q n i).restrictScalars ℝ
  let w (y : ℝ) := u y (.inr (i.succ,j)) - D (u y (.inl j))
  have hd (y : ℝ) (hy : y ∈ Ioo (-T) T) : HasDerivAt w 0 y := by
    have hg := (ContinuousLinearMap.proj (.inr (i.succ,j)) : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt
      y (hu y hy)
    have hz := (ContinuousLinearMap.proj (.inl j) : CylinderReducedState →L[ℝ] CylinderL2).hasFDerivAt.comp_hasDerivAt
      y (hu y hy)
    exact (hg.sub (D.hasFDerivAt.comp_hasDerivAt y hz)).congr_deriv (sub_self _)
  have he : EqOn w (fun _ => cylinderCut n (v₀ (i.succ,j))) (Ioo (-T) T) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
    · exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
    · exact (differentiable_const _).differentiableOn
    · intro y hy
      rw [(hd y hy).deriv, deriv_const]
    · exact ⟨neg_lt_zero.mpr hT, hT⟩
    · simp [w, h₀]
  exact eq_add_of_sub_eq (he ht)

/-- At any fixed cutoff, continuation of the actual projected initial profile
through the full signed interval follows from strict improvement of its
bootstrap chart. The cutoff support and spatial compatibility follow from the
projected equation itself. -/
theorem exists_carrierCutoff_reached_of_strict_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      {T R : ℝ}, 0 < T → 0 ≤ R → ∀ {U K : Set CylinderReducedState},
      IsOpen U → IsClosed K → K ⊆ U →
      (∀ u ∈ U, let A := configurationSources s n a u; P.Fits s A ∧ M.Fits s A ∧
        ‖cylinderMassSource M s A‖ < 1) →
      (∀ u ∈ K, let A := configurationSources s n a u; ‖u‖ ≤ R ∧ ‖A‖ < δ ∧
        ‖cylinderMassSource M s A‖ ≤ 1/2) →
      let x₀ : CylinderReducedState := Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))
      x₀ ∈ U →
      (∀ r ∈ Ioc 0 T, ∀ u : ℝ → CylinderReducedState, u 0 = x₀ →
        (∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
          u t ∈ U ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j)))) → ∀ t ∈ Ioo (-r) r, u t ∈ K) →
      ∃ u : ℝ → CylinderReducedState, u 0 = x₀ ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
          u t ∈ K ∧ (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j))) := by
  obtain ⟨δ,hδ,hBound⟩ := exists_norm_cylinderCompressedField_le_near_flat P M s
  refine ⟨δ,hδ,?_⟩
  intro n Q a v₀ T R hT hR U K hU hK hKU hChart hClosed x₀ hx₀ hImprove
  let F := cylinderCompressedField P M s n Q a
  let G := cylinderStateCut n ∘ F
  have hx₀Cut : cylinderStateCut n x₀ = x₀ := by
    funext k
    rw [cylinderStateCut_apply]
    cases k <;> simp [x₀, cylinderCut_idem]
  have hG (u : CylinderReducedState) (hu : u ∈ U) : ContDiffAt ℝ 1 G u := by
    obtain ⟨hp,hm,hM⟩ := hChart u hu
    exact (cylinderStateCut n).contDiff.contDiffAt.comp u (contDiffAt_cylinderCompressedField P M s n Q a hp hm hM)
  obtain ⟨C,hC,hCbound⟩ := hBound n Q R hR
  have hGbound (u : CylinderReducedState) (hu : u ∈ K) : ‖G u‖ ≤ C := by
    obtain ⟨hR',hδ',hM'⟩ := hClosed u hu
    have hFbound := hCbound a u hR' hδ' hM'
    refine (pi_norm_le_iff_of_nonneg hC).mpr fun k => ?_
    change ‖cylinderCut n (F u k)‖ ≤ C
    calc
      _ ≤ ‖cylinderCut n‖ * ‖F u k‖ := (cylinderCut n).le_opNorm _
      _ ≤ ‖F u k‖ := mul_le_of_le_one_left (norm_nonneg _) (cylinderCut_norm n)
      _ ≤ C := (norm_le_pi_norm (F u) k).trans hFbound
  have hActual {r : ℝ} (hr : 0 < r) (u : ℝ → CylinderReducedState) (hu₀ : u 0 = x₀)
      (hu : ∀ t ∈ Ioo (-r) r, HasDerivAt u (G (u t)) t ∧ u t ∈ U) :
      ∀ t ∈ Ioo (-r) r, HasDerivAt u (F (u t)) t ∧ u t ∈ U ∧
        (∀ k, cylinderCut n (u t k) = u t k) ∧
        (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u t (.inl j))) := by
    have hCut := eqOn_cylinderStateCut_of_hasDerivAt n hr u (hu₀.symm ▸ hx₀Cut) (fun t ht => (hu t ht).1)
    have hd (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt u (F (u t)) t := by
      have hm := (hChart (u t) (hu t ht).2).2.2
      exact (hu t ht).1.congr_deriv (cylinderCompressedField_cut_eq P M s n Q a (u t) (hCut t ht) hm)
    intro t ht
    exact ⟨hd t ht, (hu t ht).2, fun k => congrFun (hCut t ht) k,
      cylinderFlow_spatial_compatibility P M s n Q a v₀ hr u hu₀ hd t ht⟩
  obtain ⟨u,hu₀,hu⟩ := exists_cylinderFlow_signed_of_bootstrap hU hK hKU hG hT hC hx₀
    (fun r hr v hv₀ hv t ht => by
      have hk := hImprove r hr v hv₀ (hActual hr.1 v hv₀ hv) t ht
      exact ⟨hk,hGbound (v t) hk⟩)
  refine ⟨u,hu₀,fun t ht => ?_⟩
  obtain ⟨hd,_,hCut,hComp⟩ := hActual hT u hu₀ (fun y hy => ⟨(hu y hy).1,hKU (hu y hy).2⟩) t ht
  exact ⟨hd,(hu t ht).2,hCut,hComp⟩

end QG.Scalar.Geometry.AuxiliaryPrice
