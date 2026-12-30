import QG.Scalar.Scattering.LowerClock.LowerGainFlowCore
import QG.Scalar.Scattering.Radial.RadialCorePower

/-! Transfer rapid decay of a core commutator to the unitary flow. Only
the positive clipped powers need to propagate, by taking adjoints. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.RadialGroup Spectral Recognition
open private lowerGain_core_extension from QG.Scalar.Scattering.LowerClock.LowerGainFlowCore
open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow
open private rareReturn_group_symm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWeightedFlow
open private rareReturn_countSlice_core from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private propSlice propSlice_idem from QG.Scalar.Scattering.Clustering.ClusterPropagation

variable {c : Constants} {x : Realized c}

private theorem lowerGain_stone_core (F : Flow x) {S : Spectrum x.H} (hS : Stone S F.run) :
    IsGraphCore S.operator (collisionCore x) := by
  let f (z : x.H.E × x.H.E) := (z.1, -Complex.I • z.2)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  intro v y
  constructor
  · intro hy
    let A := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
      HasDerivAt (fun t => F.run t z.1) z.2 0}
    let B := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph S.operator z.1 z.2}
    have hm : MapsTo f A B := by
      rintro ⟨u,w⟩ ⟨hu, hw⟩
      refine ⟨hu, (hS.2 _ _).mp ?_⟩
      change HasDerivAt (fun t => F.run t u) (Complex.I • (-Complex.I • w)) 0
      simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hw
    have he : f (v, Complex.I • y) = (v,y) := by
      simp [f, smul_smul, Complex.I_mul_I]
    rw [← he]
    exact hm.closure hf ((F.closed _ _).mp ((hS.2 _ _).mpr hy))
  · intro hy
    have hclosed : IsClosed (S.operator.graph : Set (x.H.E × x.H.E)) :=
      (S.real id measurable_id).isClosed
    exact graphMem.mpr (closure_minimal (fun z hz => graphMem.mp hz.2) hclosed hy)

private theorem lowerGain_orbit_weight (F : Flow x)
    (X : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (hX : ∀ u : collisionCoreSubmodule x, HasDerivAt (fun t => F.run t (u : x.H.E)) (X u) 0)
    {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hclip : ∀ L : ℕ, ∀ u : collisionCoreSubmodule x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W u, W (X u)⟫_ℂ).re| ≤ C * ‖W u‖^2)
    (D : Op x.H) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ L, ‖D.comp (radialClip (radialNumber x) 0 L r)‖ ≤ K)
    (n : ℕ) {u : x.H.E} (hu : x.F.number.P {(n : ℝ)} u = u)
    (s : ℝ) (hs : |s| ≤ 1) :
    ‖D (F.run s u)‖ ≤ Real.exp C * K / ((n : ℝ)+1)^r * ‖u‖ := by
  let G : BoundedInteraction.Group x.H := ⟨F.run, fun a b v => (F.group a b v).symm, F.continuous⟩
  obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
  let W := radialClip (radialNumber x) 0 n r
  have hW : W.adjoint = W := (radialClip_selfAdjoint _ _ _ _).adjoint_eq
  have hWD : ‖W.comp D.adjoint‖ ≤ K := by
    simpa only [ContinuousLinearMap.adjoint_comp, hW] using
      ((ContinuousLinearMap.adjoint.norm_map (D.comp W)).trans_le (hD n))
  have hprop (v : x.H.E) : ‖W ((F.run s).symm v)‖ ≤ Real.exp C * ‖W v‖ := by
    rw [rareReturn_group_symm]
    refine (radialCore_norm_le G hS (lowerGain_stone_core F hS) W hC ?_ (-s) v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    · intro w hw y hy
      let a : collisionCoreSubmodule x := ⟨w, hw⟩
      rw [hy.unique (hX a)]
      exact hclip n a
    · rw [abs_neg]
      exact mul_le_of_le_one_right hC hs
  let U := unitaryOp (F.run s)
  have hOp : ‖D.comp (U.comp W)‖ ≤ Real.exp C * K := by
    rw [← ContinuousLinearMap.adjoint.norm_map (D.comp (U.comp W)),
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hW,
      show U.adjoint = unitaryOp (F.run s).symm from (F.run s).adjoint_eq_symm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    exact ((hprop (D.adjoint v)).trans (mul_le_mul_of_nonneg_left
      ((W.comp D.adjoint).le_of_opNorm_le hWD v) (Real.exp_nonneg _))).trans_eq (mul_assoc _ _ _).symm
  have hsharp := radialClip_singleton (radialNumber x) 0 n r n u
  rw [radialNumber_singleton, hu] at hsharp
  have he := (D.comp (U.comp W)).le_of_opNorm_le hOp u
  change ‖D (F.run s (W u))‖ ≤ _ at he
  rw [hsharp, map_smul, map_smul, norm_smul, radialClipSymbol_norm, min_self, zero_max,
    Nat.cast_add, Nat.cast_one, add_comm] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact he

private theorem lowerGain_comm_deriv (F : Flow x) (E D : Op x.H)
    (hcore : ∀ v ∈ collisionCore x, ∀ y, HasDerivAt (fun t => F.run t v) y 0 →
      E v ∈ collisionCore x ∧ HasDerivAt (fun t => F.run t (E v)) (E y - D v) 0)
    {v y : x.H.E} (hy : HasDerivAt (fun t => F.run t v) y 0) (s : ℝ) :
    HasDerivAt (fun t => (F.run t).symm (E (F.run t v)))
      ((F.run s).symm (D (F.run s v))) s := by
  let A := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
    HasDerivAt (fun t => F.run t z.1) z.2 0}
  let f (z : x.H.E × x.H.E) := (E z.1, E z.2 - D z.1)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hm : MapsTo f A A := fun _ hz => hcore _ hz.1 _ hz.2
  have hs : HasDerivAt (fun r => F.run r (F.run s v)) (F.run s y) 0 := by
    have h := ((unitaryOp (F.run s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
    change HasDerivAt (fun r => F.run s (F.run r v)) (F.run s y) 0 at h
    simpa only [← F.group, add_comm s] using h
  have hE : HasDerivAt (fun t => F.run t (E (F.run s v)))
      (E (F.run s y) - D (F.run s v)) 0 :=
    (F.closed _ _).mpr (hm.closure hf ((F.closed _ _).mp hs))
  have hpull : HasDerivAt (fun t => F.run t ((F.run s).symm (E (F.run s v))))
      (E (F.run s y) - D (F.run s v)) s := by
    have h := hE.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    simpa only [Function.comp_def, id_eq, one_smul, rareReturn_group_symm, ← F.group,
      sub_eq_add_neg] using h
  have horbit := (E.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (rareReturn_flow_derivative_at F hy s)
  have h := inverse_unitary_column_deriv (fun a => (F.continuous a).continuousAt) hpull horbit
  change HasDerivAt (fun t => (F.run t).symm (E (F.run t v)))
    ((F.run s).symm (E (F.run s y) - (E (F.run s y) - D (F.run s v)))) s at h
  simpa only [sub_sub_cancel] using h

/-- The same input number savings hold for the flow commutator if its
generator has the clipped quadratic estimates on the collision core. -/
theorem lowerGain_flow_decay (F : Flow x) (E : Op x.H)
    (Ec : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x)
    (X : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (hEc : ∀ u, (Ec u : x.H.E) = E u)
    (hX : ∀ u : collisionCoreSubmodule x, HasDerivAt (fun t => F.run t (u : x.H.E)) (X u) 0)
    (hclip : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ u : collisionCoreSubmodule x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W u, W (X u)⟫_ℂ).re| ≤ C * ‖W u‖^2)
    (hdec : ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (u : collisionCoreSubmodule x),
      x.F.number.P {(n : ℝ)} u = u → ‖E (X u) - X (Ec u)‖ ≤ C / ((n : ℝ)+1)^r * ‖(u : x.H.E)‖)
    {t : ℝ} (ht : |t| ≤ 1) :
    LowerCountDecay x (E * unitaryOp (F.run t) - unitaryOp (F.run t) * E) := by
  let Z := E.toLinearMap.comp X - X.comp Ec
  obtain ⟨D, hD, hK⟩ := lowerGain_core_extension Z hdec
  have hcore : ∀ v ∈ collisionCore x, ∀ y, HasDerivAt (fun s => F.run s v) y 0 →
      E v ∈ collisionCore x ∧ HasDerivAt (fun s => F.run s (E v)) (E y - D v) 0 := by
    intro v hv y hy
    let a : collisionCoreSubmodule x := ⟨v, hv⟩
    have hd : D v = E (X a) - X (Ec a) := hD a
    have ha : E v = (Ec a : x.H.E) := (hEc a).symm
    rw [hy.unique (hX a), hd, sub_sub_cancel, ha]
    exact ⟨(Ec a).property, hX (Ec a)⟩
  intro r
  obtain ⟨K, hK₀, hK'⟩ := hK r
  obtain ⟨C, hC, hclip'⟩ := hclip r
  refine ⟨Real.exp C * K, by positivity, ?_⟩
  intro n u hu
  let P := propSlice x n
  let M := Real.exp C * K / ((n : ℝ)+1)^r
  let A := E * unitaryOp (F.run t) - unitaryOp (F.run t) * E
  have hc : IsClosed {v : x.H.E | ‖A (P v)‖ ≤ M * ‖P v‖} :=
    isClosed_le (A.continuous.comp P.continuous).norm (continuous_const.mul P.continuous.norm)
  have hsub : collisionCore x ⊆ {v : x.H.E | ‖A (P v)‖ ≤ M * ‖P v‖} := by
    intro v hv
    have hv' : P v ∈ collisionCore x := (rareReturn_countSlice_core n ⟨v,hv⟩).1
    obtain ⟨y, hy⟩ := F.core _ hv'
    have hd := lowerGain_comm_deriv F E D hcore hy
    have hb := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hd s).differentiableAt) (C := M * ‖P v‖)
      (fun s hs => by
        rw [(hd s).deriv, LinearIsometryEquiv.norm_map]
        exact lowerGain_orbit_weight F X hX hC hclip' D hK₀ hK' n
          (propSlice_idem n v) s (abs_le.mpr hs))
      (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (abs_le.mp ht)
    rw [← (F.run t).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
      F.zero, rareReturn_group_symm F 0, neg_zero, F.zero, sub_zero, Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_of_le_one_right (by dsimp [M]; positivity) ht)
  have h := closure_minimal hsub hc (dense_collisionCore x u)
  change ‖A (x.F.number.P {(n : ℝ)} u)‖ ≤ M * ‖x.F.number.P {(n : ℝ)} u‖ at h
  rwa [hu] at h

end QG.Scalar.Scattering
