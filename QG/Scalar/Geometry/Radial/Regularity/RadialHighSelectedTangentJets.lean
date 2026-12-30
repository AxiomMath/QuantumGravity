import QG.Scalar.Geometry.Radial.Regularity.RadialHighStationaryOverlap
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedTangentJets

/-! The selected auxiliary tangent controls every positive ordered spatial
jet through one more than the fixed free energy order. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- At each fixed order at least six, the pointwise tangent of the
original selected auxiliary solve has the higher-order Lebesgue L²
price. The constant is uniform on the fixed compact set of dates. -/
theorem continuation_selected_tangent_high_gradient_jets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ V : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement V) q x) 0) →
      ∀ q : AuxiliarySlot, ∀ l : List Axis, 0 < l.length → l.length ≤ m + 1 →
        let f := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement V) q) l
        MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C * xNorm m w := by
  obtain ⟨d, hd, B, hChart⟩ := A.stationary K hK m
  let C := max (B 1) 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun t ht w hw V hV q l hl hlen => ?_⟩
  obtain ⟨solve, chart⟩ := (hChart t ht).2.2.2 (by omega : 4 ≤ m)
  let N := xNorm m w
  let f := auxiliarySlot (nativeAuxiliaryIncrement V) q
  have hN : 0 ≤ N := xNorm_nonneg m w
  have hScale (X : ℝ) (hX : 0 < X) (hNX : N ≤ X) :
      MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ C * X := by
    let b := X⁻¹ • w
    have hb (j : ℕ) := x_smul X⁻¹ (hw j)
    have hnb : xNorm m b ≤ 1 := by
      change xNorm m (X⁻¹ • w) ≤ 1
      rw [xNorm_smul X⁻¹ (hw m), abs_of_pos (inv_pos.mpr hX)]
      exact (mul_le_mul_of_nonneg_left hNX (inv_nonneg.mpr hX.le)).trans_eq
        (inv_mul_cancel₀ hX.ne')
    have hEq := continuation_high_chart_ray_eq A t hm hd chart b hb hnb
    have hNear : xNorm m (A.y t + (0 : ℝ) • b - A.y t) < d := by
      simpa only [zero_smul, add_zero, sub_self, xNorm_zero] using hd
    obtain ⟨hMem,hPrice⟩ :=
      onBranch_high_spatial_jet_bound chart (A.lift t).2.1 hb hnb hNear 1 q hl hlen
    have hJet : auxiliarySlot (parameterJetAux (fun s => solve (A.y t+s • b)) 1 0) q =
        X⁻¹ • f := by
      funext x
      have hLine : HasDerivAt (fun s : ℝ => s * X⁻¹) X⁻¹ 0 := by
        simpa only [one_mul] using (hasDerivAt_id' 0).mul_const X⁻¹
      have h := (hV q x).comp_of_eq 0 hLine (zero_mul X⁻¹).symm
      have hS := h.congr_of_eventuallyEq (.of_forall fun s => by
        change auxiliarySlot (A.solve t (A.y t+s • b)) q x =
          auxiliarySlot (A.solve t (A.y t+(s*X⁻¹) • w)) q x
        rw [show s • b = (s*X⁻¹) • w from smul_smul _ _ _])
      have hT := hS.congr_of_eventuallyEq
        (hEq.symm.mono fun s hs => congrArg (fun v => auxiliarySlot v q x) hs)
      rw [parameterJetAux_apply, iteratedDeriv_one, Pi.smul_apply, smul_eq_mul]
      exact hT.deriv.trans (mul_comm _ _)
    have hWord : spatialDerivative (auxiliarySlot
        (parameterJetAux (fun s => solve (A.y t+s • b)) 1 0) q) l =
        X⁻¹ • spatialDerivative f l := by
      rw [hJet, ← spatialDifferentialWord_real, spatialDifferentialWord_const_smul,
        spatialDifferentialWord_real]
    change MemLp _ 2 volume at hMem
    change lpNorm _ 2 volume ≤ C at hPrice
    rw [hWord] at hMem hPrice
    have hUnscale : X • (X⁻¹ • spatialDerivative f l) = spatialDerivative f l := by
      rw [smul_smul, mul_inv_cancel₀ hX.ne', one_smul]
    refine ⟨hUnscale ▸ hMem.const_smul X, ?_⟩
    conv_lhs => rw [← hUnscale, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hX]
    rw [mul_comm C X]
    exact mul_le_mul_of_nonneg_left hPrice hX.le
  change MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ C * N
  refine ⟨(hScale (N+1) (by positivity) (by linarith)).1, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let e := ε/(C+1)
  have he : 0 < e := by dsimp only [e]; positivity
  have hb := (hScale (N+e) (by positivity) (le_add_of_nonneg_right he.le)).2
  have hce : C * e ≤ ε := by
    dsimp only [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  rw [mul_add] at hb
  exact hb.trans (add_le_add_right hce _)

/-- The completed order-six tangent used by the selected ADM equations
has the higher spatial price while retaining its order-six norm bound
and the original pointwise spatial readouts. -/
theorem continuation_selected_high_constraint_tangent
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (m : ℕ) (hm : 6 ≤ m) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ V : AuxiliarySlot → ScalarCompletion 6, ‖V‖ ≤ C₀ * xNorm 6 w ∧
        (∀ q : AuxiliarySlot, ∀ l : List Axis, l.length ≤ 4 → ∀ x : Space3,
          HasDerivAt (fun s : ℝ =>
            spatialDerivative (auxiliarySlot (A.solve t (A.y t+s • w)) q) l x)
            (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement V) q) l x) 0) ∧
        ∀ q : AuxiliarySlot, ∀ l : List Axis, 0 < l.length → l.length ≤ m + 1 →
          let f := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement V) q) l
          MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C₁ * xNorm m w := by
  obtain ⟨C₀, hC₀, hLow⟩ := continuation_selected_constraint_ray A hK
  obtain ⟨C₁, hC₁, hHigh⟩ := continuation_selected_tangent_high_gradient_jets A hK m hm
  refine ⟨C₀, hC₀, C₁, hC₁, fun t ht w hw => ?_⟩
  obtain ⟨V, hV, hDer, _⟩ := hLow t ht w hw
  exact ⟨V, hV, hDer, hHigh t ht w hw V (fun q x => hDer q [] (by simp) x)⟩

end QG.Scalar.Geometry.Dirichlet
