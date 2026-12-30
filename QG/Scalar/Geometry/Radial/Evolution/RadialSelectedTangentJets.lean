import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintRay
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery

/-! Classical spatial smoothness and quantitative gradient jets of the
same selected auxiliary tangent used in the pointwise ADM equations. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private nativeAuxiliaryIncrement_zero_phaseSix from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

/-- The physical auxiliary derivative of the actual selected ray is
spatially smooth. Its identification uses only the pointwise ray derivative
in each of the eight slots. -/
theorem continuation_selected_tangent_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (V : StrongAux)
    (hV : ∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
      (auxiliarySlot (nativeAuxiliaryIncrement V) q x) 0) :
    ∀ q : AuxiliarySlot, ∀ n : ℕ, ContDiff ℝ n (auxiliarySlot (nativeAuxiliaryIncrement V) q) := by
  let K : Set ℝ := {t}
  have ht : t ∈ K := by simp [K]
  have hK : IsCompact K := isCompact_singleton
  obtain ⟨_, _, _, _, _, _, hgraph⟩ := continuation_selected_stationary_first_variation A hK
  obtain ⟨_, Z, _, _, _, hZ₀, _, _, _, _, hgraph'⟩ := hgraph ⟨t,ht⟩
  obtain ⟨he, hZ, _, _⟩ := hgraph' w hw
  obtain ⟨_, _, B, hB⟩ := A.stationary K hK 6
  obtain ⟨I, _, _, hKI, _, _, _, r, hr, _, _, _, ⟨S, hS⟩, _⟩ := A.moves K hK
  let y (s : ℝ) := A.y t+s • w
  let G (s : ℝ) := Z (s • Canonical.BH.RegularFlow.coordinates 6 w)
  let a (s : ℝ) := strongRayAuxiliary (A.a t) (s,G s)
  have hG₀ : G 0 = 0 := by simp [G, hZ₀]
  have hY (s : ℝ) : SmoothEnergy (y s) :=
    fun j => x_add ((A.lift t).2.1 j) (x_smul s (hw j))
  have ha : ∀ᶠ s : ℝ in 𝓝 0, a s = A.solve t (y s) := he
  have hstat : ∀ᶠ s : ℝ in 𝓝 0, Energy.Stationary units (y s) 0 (a s) := by
    have hc : Continuous (fun s : ℝ => |s| * xNorm 6 w) :=
      continuous_abs.mul continuous_const
    filter_upwards [ha, hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)]
      with s hs hb
    rw [hs]
    apply ((hS t (hKI ht)).2 _ (hY s) ?_).1
    dsimp only [y]
    rwa [add_comm (A.y t), add_sub_cancel_right, xNorm_smul s (hw 6)]
  have hweak : ∀ᶠ s : ℝ in 𝓝 0, ∀ d, ScalarModel.variation d →
      weakVariation units (y s) (a s) d = 0 := by
    filter_upwards [hstat] with s hs d hd
    obtain ⟨p,rfl⟩ := exists_testAux hd
    exact stationary_compact_weak_zero hs (hY s) p hd
  obtain ⟨ρ, hρ, hJoint⟩ := continuation_stationary_germ_smooth_auxiliary A t
    (hB t ht).2.2.1 w hw G hG₀ hZ.continuousAt hweak
  intro q n
  let F (p : ℝ × Space3) := auxiliarySlot (a p.1) q p.2
  have hF (x : Space3) : ContDiffAt ℝ ∞ F (0,x) :=
    (hJoint q).contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hρ, mem_univ x⟩)
  have hEq (x : Space3) :
      fderiv ℝ F (0,x) (1,0) = auxiliarySlot (nativeAuxiliaryIncrement V) q x := by
    have hl : HasDerivAt (fun s : ℝ => (s,x)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    have hf := (hF x).differentiableAt (by simp)
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl).unique
      ((hV q x).congr_of_eventuallyEq (ha.mono fun s hs => by
        change auxiliarySlot (a s) q x = auxiliarySlot (A.solve t (y s)) q x
        rw [hs]))
  rw [← funext hEq]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hd := ((contDiffAt_infty.mp (hF x)) (n+1)).fderiv_right (m := n) (by simp)
  have hLine : ContDiffAt ℝ n (fun y : Space3 => ((0 : ℝ),y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hd.clm_apply contDiffAt_const).comp x hLine

/-- The original selected order-six chart bounds every positive auxiliary
derivative through order seven in Lebesgue L², linearly in the direction's
order-six free norm. The same physical tangent may be supplied by any
pointwise identification with a completed representative. -/
theorem continuation_selected_tangent_gradient_jets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ V : StrongAux, (xNorm 6 w = 0 → V = 0) →
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement V) q x) 0) →
      ∀ q : AuxiliarySlot, ∀ l : List Axis, 0 < l.length → l.length ≤ 7 →
        let f := spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement V) q) l
        MemLp f 2 volume ∧ lpNorm f 2 volume ≤ B * xNorm 6 w := by
  obtain ⟨I, _, _, hKI, _, _, _, r, hr, _, _, _, ⟨S, hS⟩, _⟩ := A.moves K hK
  refine ⟨max (S 1) 0, le_max_right _ _, fun t ht w hw V hV₀ hV q l hl hl' => ?_⟩
  let N := xNorm 6 w
  let f := auxiliarySlot (nativeAuxiliaryIncrement V) q
  by_cases hN₀ : N = 0
  · have he : V = 0 := hV₀ hN₀
    have hq : auxiliarySlot (0 : Aux) q = 0 := by
      rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
    simp only [he, nativeAuxiliaryIncrement_zero_phaseSix, hq, spatialDerivative_zero,
      MemLp.zero, lpNorm_zero, true_and]
    change 0 ≤ max (S 1) 0 * N
    rw [hN₀, mul_zero]
  have hN : 0 < N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN₀)
  let b := N⁻¹ • w
  have hb (j : ℕ) := x_smul N⁻¹ (hw j)
  have hnb : xNorm 6 b ≤ 1 := by
    change xNorm 6 (N⁻¹ • w) ≤ 1
    rw [xNorm_smul N⁻¹ (hw 6), abs_of_pos (inv_pos.mpr hN)]
    exact (inv_mul_cancel₀ hN.ne').le
  have hNear : xNorm 6 (A.y t+(0 : ℝ) • b-A.y t) < r := by simpa only [zero_smul, add_zero, sub_self, xNorm_zero] using hr
  have hjet := onBranch_full_spatial_jet_bound (v := b) (t := 0) (l := l)
    (hS t (hKI ht)) (A.lift t).2.1 hb hnb hNear 1 q hl hl'
  dsimp only at hjet
  obtain ⟨hm,hbound⟩ := hjet
  have hJ : auxiliarySlot (parameterJetAux (fun s => A.solve t (A.y t+s • b)) 1 0) q =
      N⁻¹ • f := by
    funext x
    have hu : HasDerivAt (fun s : ℝ => s * N⁻¹) N⁻¹ 0 := by
      simpa only [one_mul] using (hasDerivAt_id' 0).mul_const N⁻¹
    have hd := (hV q x).comp_of_eq 0 hu (zero_mul N⁻¹).symm
    rw [parameterJetAux_apply, iteratedDeriv_one, Pi.smul_apply, smul_eq_mul]
    refine (hd.congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv.trans (mul_comm _ _)
    change auxiliarySlot (A.solve t (A.y t+s • b)) q x =
      auxiliarySlot (A.solve t (A.y t+(s*N⁻¹) • w)) q x
    rw [show s • b = (s*N⁻¹) • w from smul_smul _ _ _]
  have he : spatialDerivative (auxiliarySlot
      (parameterJetAux (fun s => A.solve t (A.y t+s • b)) 1 0) q) l =
      N⁻¹ • spatialDerivative f l := by
    rw [hJ, ← spatialDifferentialWord_real, spatialDifferentialWord_const_smul,
      spatialDifferentialWord_real]
  rw [he] at hm hbound
  have hscale : N • (N⁻¹ • spatialDerivative f l) = spatialDerivative f l := by
    rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  change MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ max (S 1) 0 * N
  refine ⟨hscale ▸ hm.const_smul N, ?_⟩
  calc
    lpNorm (spatialDerivative f l) 2 volume =
        N * lpNorm (N⁻¹ • spatialDerivative f l) 2 volume := by
      conv_lhs => rw [← hscale, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hN.le]
    _ ≤ max (S 1) 0 * N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbound hN.le

end QG.Scalar.Geometry.Dirichlet
