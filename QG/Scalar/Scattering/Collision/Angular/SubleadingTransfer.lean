import QG.Scalar.Scattering.Collision.Angular.SubleadingResidual

/-! Narrowing and the measured phase. The only remaining estimate is
the uniform product of L¹ bounds on the unphased rest-frame residual. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

private theorem commonPhase_adjusted (c : Constants) (A : CollisionData) (δ : Adjustment)
    (ξ : ℝ) : commonPhase c (adjusted A δ) ξ = commonPhase c A ξ := by
  have he (r : ℝ) : angularSS c (adjusted A δ) ξ r = angularSS c A ξ r := by
    have hs : allScalar (fun _ : Fin 2 => sc) := fun _ => rfl
    simp only [angularSS, pairKernel, hs, and_self, ite_true]
    rfl
  simp only [commonPhase, he]

private theorem subleading_disjoint {u v : Angle → ℂ} (hu : symmetricAngle u)
    (hv : symmetricAngle v) (hd : Disjoint (tsupport u) (tsupport v)) :
    ⟪subleadingRest v,subleadingRest u⟫_ℂ = 0 := by
  rw [inner_subleadingRest hu hv]
  apply integral_eq_zero_of_ae
  filter_upwards with a
  change conj (v a) * u a = 0
  by_cases ha : u a = 0
  · rw [ha, mul_zero]
  have hb : v a = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hd (subset_tsupport u ha) (subset_tsupport v hn)
  rw [hb, map_zero, zero_mul]

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
  {x : Realized c} {p : Packets x}

/-- At fixed mass use one transfer function for all tests, before
subtracting the common phase. The bound holds at every interior r. -/
private theorem transfer_fixed
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true) {ξ C : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C)
    (hbound : ∀ u v : Angle → ℂ, symmetricAngle u → symmetricAngle v →
      ‖D.subleadingResidual hξ u v‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo)) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let G := fixedTotalRestGroup P P.property (D.groups P)
    ∃ F : ℝ → ℂ, (∀ r ∈ Ioo (0 : ℝ) 1, F r = F (1-r)) ∧
      (∀ b a, ‖F (subleadingAngle b a) - subleadingApproximation c A ξ b a‖ ≤ C) ∧
      ∀ u v : Angle → ℂ, symmetricAngle u → symmetricAngle v →
        subleadingPairing (fun b a => F (subleadingAngle b a)) u v =
          (⟪subleadingRest v, G.U 1 (subleadingRest u)⟫_ℂ -
            ⟪subleadingRest v, subleadingRest u⟫_ℂ)/Complex.I := by
  intro P G
  obtain ⟨S,hS,hSe⟩ := subleadingApproximation_transfer c A hξ
  obtain ⟨R,hR,hRb,hRe,hp⟩ := D.subleadingResidual_kernel h g hξ hC hbound
  let K : BoundedFibreKernel Angle :=
    ⟨fun b a => R (subleadingAngle b a), hR.comp (by unfold subleadingAngle; fun_prop),
      C, hC, fun _ _ => hRb _⟩
  refine ⟨fun r => S r + R r, fun r hr => congrArg₂ (· + ·) (hSe r hr) (hRe r), ?_, ?_⟩
  · intro b a
    simp only [hS, add_sub_cancel_left]
    exact hRb _
  intro u v hu hv
  simp only [hS]
  refine (subleadingPairing_add (subleadingApproximationFibre c A hξ) K hu.1 hv.1).trans ?_
  change subleadingPairing (subleadingApproximation c A ξ) u v +
    subleadingPairing (fun b a => R (subleadingAngle b a)) u v = _
  rw [hp u v hu hv]
  dsimp only [subleadingResidual, P, G]
  abel

private theorem transfer_narrow
    (g : GeneratorLaw p (adjusted A D.adjustment) true) {ξ : ℝ} (hξ : 0 < ξ)
    {u v : Angle → ℂ} (hu : symmetricAngle u) (hv : symmetricAngle v)
    (hd : Disjoint (tsupport u) (tsupport v)) (F : ℝ → ℂ)
    (he : let P := physicalRestCentre c ⟨ξ,hξ⟩
          let G := fixedTotalRestGroup P P.property (D.groups P)
          subleadingPairing (fun b a => F (subleadingAngle b a)) u v =
            (⟪subleadingRest v, G.U 1 (subleadingRest u)⟫_ℂ -
              ⟪subleadingRest v, subleadingRest u⟫_ℂ)/Complex.I) :
    let ψ := fun z δ => p.inject 2 (scalarTest (c.mass * Real.sqrt ξ) δ z)
    let phase := cis (-ξ * commonPhase c A ξ)
    Tendsto (fun δ => ⟪ψ v δ,(phase • collision x 1 - 1) (ψ u δ)⟫_ℂ / Complex.I)
      (𝓝[>] 0) (𝓝 (subleadingPairing (fun b a => phase * F (subleadingAngle b a)) u v)) := by
  intro ψ phase
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let G := fixedTotalRestGroup P P.property (D.groups P)
  have h0 := D.tendsto_scalarTest_collision g hξ 0 hu hv
  have h1 := D.tendsto_scalarTest_collision g hξ 1 hu hv
  have h := ((h1.const_mul phase).sub h0).div_const Complex.I
  have hzero (a : x.H.E) : collision x 0 a = a := by
    change x.K.bounded (wave 0) a = a
    rw [waveZero, boundedOne]
  have hz := subleading_disjoint hu hv hd
  dsimp only at he h
  rw [subleadingPairing_smul phase (fun b a => F (subleadingAngle b a)),he,hz,sub_zero,
    ← mul_div_assoc]
  rw [BoundedInteraction.Group.zero, hz, sub_zero] at h
  refine h.congr' (.of_forall fun δ => ?_)
  simp only [ψ, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, hzero]

/-- The physical scalar subleading law follows from the two-crossing
price on angular packets, with the full compact-uniform loop error. -/
theorem subleading_of_residual
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true)
    (L : ℝ → ℝ) (hL : ∀ ξ > 0, 0 ≤ L ξ) (hlim : Tendsto L (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ (ξ : ℝ) (hξ : 0 < ξ) (u v : Angle → ℂ), symmetricAngle u → symmetricAngle v →
      ‖D.subleadingResidual hξ u v‖ ≤ ξ^2*L ξ * (∫ b, ‖v b‖ ∂phaseTwo) *
        (∫ a, ‖u a‖ ∂phaseTwo)) : Subleading p (adjusted A D.adjustment) := by
  classical
  choose F he hb hp using fun (ξ : ℝ) (hξ : 0 < ξ) =>
    D.transfer_fixed h g hξ (mul_nonneg (sq_nonneg ξ) (hL _ hξ)) (hbound _ hξ)
  let phase (ξ : ℝ) := cis (-ξ * commonPhase c A ξ)
  refine ⟨fun ξ r => if hξ : 0 < ξ then phase ξ * F ξ hξ r else 0, ?_, ?_, ?_⟩
  · intro ξ hξ u v hu hv hd
    dsimp only
    have ht (b a : Angle) : (1-⟪a.val,b.val⟫_ℝ)/2 = subleadingAngle b a := by
      rw [subleadingAngle, real_inner_comm]
    simp only [commonPhase_adjusted, dite_eq_left hξ, ht]
    exact D.transfer_narrow g hξ hu hv hd _ (hp _ hξ u v hu hv)
  · intro ξ hξ r hr
    simp only [dite_eq_left hξ, he _ hξ r hr]
  intro K hK hk ε hε
  filter_upwards [eventually_mem_nhdsWithin,
    hlim.eventually (Iio_mem_nhds (half_pos hε)),
    subleadingApproximation_uniform c A K hK hk _ (half_pos hε)] with ξ hξ hcost hA
  have hpos : 0 < ξ := hξ
  intro r hr d
  obtain ⟨b,a,ha⟩ := subleadingAngle_realize (Ioo_subset_Icc_self (hk hr))
  have hB := hb ξ hpos b a
  have hsmall := hA b a (ha.symm ▸ hr)
  dsimp only at hsmall
  rw [ha] at hB hsmall
  let X := subleadingApproximation c A ξ b a
  let Y := Complex.ofReal (4*Real.pi*ξ*subleadingBorn r)
  let Z := loopInput ξ r A.μ A.contact
  have h₁ : ‖phase ξ * (F ξ hpos r - X)‖ < ε/2 * ξ^2 := by
    rw [norm_mul, show ‖phase ξ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul,
      mul_comm (ε/2)]
    exact hB.trans_lt (mul_lt_mul_of_pos_left hcost (sq_pos_of_pos hpos))
  rw [dite_eq_left hpos]
  change ‖phase ξ * F ξ hpos r - Y - Z‖ < _
  rw [show phase ξ * F ξ hpos r - Y - Z =
    phase ξ * (F ξ hpos r - X) + (phase ξ * X - Y - Z) by ring]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h₁ hsmall).trans_eq (by ring))

end SmoothMixedCollision
end QG.Scalar.Scattering
