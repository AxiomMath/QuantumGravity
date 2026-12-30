import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePlane
import QG.Scalar.Geometry.Radial.Regularity.RadialHighCompletedRate
import QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

/-! Linearity of the physical rate on the original selected stationary graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields
open private generatorCoreCoordinates dense_generatorCoreCoordinates
  from QG.Scalar.Geometry.Radial.Evolution.RadialGeneratorLoss

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_native_rate_exists (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : smoothEnergies) : ∃ U : Component → Option Axis → Function3,
      (∀ c b, SpatialLpJets 2 6 (U c b)) ∧
      ∀ c b x, HasDerivAt (fun s => radialAffineRow A t w c b s x) (U c b x) 0 := by
  have hK : IsCompact ({t} : Set ℝ) := isCompact_singleton
  have ht : t ∈ ({t} : Set ℝ) := mem_singleton _
  obtain ⟨_,_,hS⟩ := HighScalar.radial_affine_scalar_generator_jet_price A hK 6 le_rfl
  choose S hS hSD using hS t ht w w.property
  obtain ⟨_,_,hM⟩ := HighScalar.radial_affine_tensor_momentum_jet_price A hK 6 le_rfl
  obtain ⟨M,hM,_,hMD⟩ := hM t ht w w.property
  obtain ⟨_,_,hD⟩ := HighScalar.radial_affine_tensor_metric_gradient_jet_price A hK le_rfl
  choose D hD hDD _ using hD t ht w w.property
  let U (c : Component) (b : Option Axis) : Function3 :=
    match c, b with
    | .inr _, b => S b
    | .inl a, none => M a
    | .inl (i,j), some k => D k i j
  refine ⟨U,fun c b => ?_,fun c b x => ?_⟩
  · rcases c with ⟨i,j⟩ | ⟨⟩
    · cases b with
      | none => exact hM (i,j)
      | some k => exact hD k i j
    · exact ⟨(hS b).smooth,fun l hl => ((hS b).bound l hl).1⟩
  · rcases c with ⟨i,j⟩ | ⟨⟩
    · cases b with
      | none => exact hMD i j x
      | some k => exact hDD k i j x
    · exact hSD b x

private theorem spatialTensorL2_combination (V W : Axis → Axis → Function3)
    (hV : ∀ i j, MemLp (V i j) 2 volume)
    (hW : ∀ i j, MemLp (W i j) 2 volume)
    (a b : ℝ) (hU : ∀ i j, MemLp (a • V i j + b • W i j) 2 volume) :
    spatialTensorL2 (fun x => Matrix.of fun i j => (a • V i j + b • W i j) x) hU =
      a • spatialTensorL2 (fun x => Matrix.of fun i j => V i j x) hV +
      b • spatialTensorL2 (fun x => Matrix.of fun i j => W i j x) hW := by
  ext ⟨i,j⟩ : 1
  change (hU i j).toLp _ = a • (hV i j).toLp _ + b • (hW i j).toLp _
  rw [← MemLp.toLp_const_smul a (hV i j), ← MemLp.toLp_const_smul b (hW i j),
    ← MemLp.toLp_add ((hV i j).const_smul a) ((hW i j).const_smul b)]

private theorem radial_linear_word_combination (c : Component) (b : Option Axis)
    (v w : Phase) (p : ℝ × ℝ) :
    radialLinearWord (p.1 • v + p.2 • w) c b [] (by simp) =
      p.1 • radialLinearWord v c b [] (by simp) + p.2 • radialLinearWord w c b [] (by simp) := by
  cases b <;> simp only [radialLinearWord, map_add, map_smul]

private theorem radial_affine_phase_rate_combination (A : Canonical.BH.Continuation g J)
    (t : ℝ) (v w : smoothEnergies) (F G : Phase) (p : ℝ × ℝ)
    (hF : RadialAffinePhaseRate A t v F) (hG : RadialAffinePhaseRate A t w G) :
    RadialAffinePhaseRate A t (p.1 • (v : Amp) + p.2 • (w : Amp)) (p.1 • F + p.2 • G) := by
  obtain ⟨U,hU,hUD⟩ := radial_native_rate_exists A t v
  obtain ⟨V,hV,hVD⟩ := radial_native_rate_exists A t w
  have hMix (c : Component) (b : Option Axis) (x : Space3) : HasDerivAt
      (fun s => radialAffineRow A t (p.1 • (v : Amp) + p.2 • (w : Amp)) c b s x)
      (p.1 * U c b x + p.2 * V c b x) 0 := by
    obtain ⟨L,hL⟩ := radial_affine_plane_derivative A t v w c b x
    have h₁ : HasDerivAt (fun s => radialAffineRow A t v c b s x) (L (1,0)) 0 := by
      simpa only [one_smul, zero_smul, add_zero] using hL (1,0)
    have h₂ : HasDerivAt (fun s => radialAffineRow A t w c b s x) (L (0,1)) 0 := by
      simpa only [one_smul, zero_smul, zero_add] using hL (0,1)
    have hu := h₁.unique (hUD c b x)
    have hv := h₂.unique (hVD c b x)
    have hp : p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) = p := by
      ext <;> simp
    have hEq : L p = p.1 * U c b x + p.2 * V c b x := by
      conv_lhs => rw [← hp, map_add, map_smul, map_smul, hu, hv]
      rfl
    exact hEq ▸ hL p
  constructor
  · intro b N hN hND
    have he : N = p.1 • U sc b + p.2 • V sc b :=
      funext fun x => (hND x).unique (hMix sc b x)
    have hFU := hF.scalar b _ (hU sc b).value (hUD sc b)
    have hGV := hG.scalar b _ (hV sc b).value (hVD sc b)
    subst N
    rw [radial_linear_word_combination, hFU, hGV, ← MemLp.toLp_const_smul,
      ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  · intro N hN hND
    have he : N = fun i j => p.1 • U (tt i j) none + p.2 • V (tt i j) none :=
      funext fun i => funext fun j => funext fun x => (hND i j x).unique (hMix (tt i j) none x)
    subst N
    rw [map_add, map_smul, map_smul,
      hF.momentum _ (fun i j => hU (tt i j) none) (fun i j => hUD (tt i j) none),
      hG.momentum _ (fun i j => hV (tt i j) none) (fun i j => hVD (tt i j) none)]
    have he := spatialTensorL2_combination (fun i j => U (tt i j) none)
      (fun i j => V (tt i j) none)
      (fun i j => (hU (tt i j) none).value) (fun i j => (hV (tt i j) none).value)
      p.1 p.2 (fun i j => (hN i j).value)
    rw [he, map_add, map_smul, map_smul]
  · intro b N hN hND i j
    have he : N = fun x => Matrix.of fun i j =>
        (p.1 • U (tt i j) (some b) + p.2 • V (tt i j) (some b)) x := by
      funext x
      ext i j
      exact (hND i j x).unique (hMix (tt i j) (some b) x)
    subst N
    have he := spatialTensorL2_combination (fun i j => U (tt i j) (some b))
      (fun i j => V (tt i j) (some b))
      (fun i j => (hU (tt i j) (some b)).value) (fun i j => (hV (tt i j) (some b)).value)
      p.1 p.2 hN
    rw [radial_linear_word_combination,
      hF.gradient b (fun x => Matrix.of fun i j => U (tt i j) (some b) x)
        (fun i j => (hU (tt i j) (some b)).value) (fun i j => hUD (tt i j) (some b)) i j,
      hG.gradient b (fun x => Matrix.of fun i j => V (tt i j) (some b) x)
        (fun i j => (hV (tt i j) (some b)).value) (fun i j => hVD (tt i j) (some b)) i j,
      he, map_add, map_smul, map_smul]
    rfl

private theorem radial_affine_rate_coordinates_combination (A : Canonical.BH.Continuation g J)
    (L : smoothEnergies → smoothEnergies) (t : ℝ)
    (hL : ∀ w : smoothEnergies, RadialAffinePhaseRate A t w (coordinates 6 (L w)))
    (m : ℕ) (v w : smoothEnergies) (p : ℝ × ℝ) :
    coordinates m (L (p.1 • v + p.2 • w)) =
      p.1 • coordinates m (L v) + p.2 • coordinates m (L w) := by
  let z := p.1 • v + p.2 • w
  let U := p.1 • L v + p.2 • L w
  have he (k : ℕ) : coordinates k U =
      p.1 • coordinates k (L v) + p.2 • coordinates k (L w) :=
    (coordinates_add (x_smul _ ((L v).property k)) (x_smul _ ((L w).property k))).trans
      (congrArg₂ (· + ·) (coordinates_smul _ ((L v).property k))
        (coordinates_smul _ ((L w).property k)))
  have hRate : RadialAffinePhaseRate A t z (coordinates 6 U) := by
    rw [he]
    exact radial_affine_phase_rate_combination A t v w _ _ p (hL v) (hL w)
  have hEQ := radial_affine_phase_rate_unique A t z.property
    (coordinates_mem_freeSpace_of_order ((L z).property 6))
    (coordinates_mem_freeSpace_of_order (U.property 6)) (hL z) hRate
  exact (SmallBranch.coordinates_congr ((L z).property m) (U.property m)
    (SmallBranch.ae_eq_of_coordinates_eq ((L z).property 6) (U.property 6) hEQ)).trans (he m)

/-- The selected smooth amplitude representative. Its completed coordinates
are uniquely fixed by the physical affine equations. -/
def radialCompletedRate (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : smoothEnergies) : smoothEnergies :=
  ⟨(radial_affine_completed_rate_smooth A t w w.property).choose,
    (radial_affine_completed_rate_smooth A t w w.property).choose_spec.1⟩

theorem radial_completed_rate_spec (A : Canonical.BH.Continuation g J)
    (t : ℝ) (w : smoothEnergies) :
    RadialAffinePhaseRate A t w (coordinates 6 (radialCompletedRate A t w)) :=
  (radial_affine_completed_rate_smooth A t w w.property).choose_spec.2

private def radialCompletedCoordinates (A : Canonical.BH.Continuation g J)
    (t : ℝ) (m : ℕ) : smoothEnergies →ₗ[ℝ] Phase where
  toFun w := coordinates m (radialCompletedRate A t w)
  map_add' v w := by
    simpa only [one_smul] using radial_affine_rate_coordinates_combination A
      (radialCompletedRate A t) t (radial_completed_rate_spec A t) m v w (1,1)
  map_smul' a w := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using radial_affine_rate_coordinates_combination A
      (radialCompletedRate A t) t (radial_completed_rate_spec A t) m w w (a,0)

/-- The literal affine rate extends by density from smooth screened
directions to a bounded linear map at every fixed order at least six. -/
theorem radial_completed_rate_operator (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m) :
    ∃ C ≥ (0 : ℝ), ∃ B : ℝ → Phase →L[ℝ] Phase,
      ∀ t ∈ K, ‖B t‖ ≤ C ∧ ∀ w : smoothEnergies,
        B t (coordinates (m+1) w) = coordinates m (radialCompletedRate A t w) := by
  obtain ⟨D,hD,hPrice⟩ := radial_affine_completed_rate_price A hK hm
  let N := Real.sqrt (Fintype.card Component)
  let C := D * N
  have hC : 0 ≤ C := mul_nonneg hD (Real.sqrt_nonneg _)
  let j := generatorCoreCoordinates (m+1)
  have hj : DenseRange j := dense_generatorCoreCoordinates (m+1)
  let e (t : ℝ) := radialCompletedCoordinates A t m
  have hBound (t : ℝ) (ht : t ∈ K) (w : smoothEnergies) : ‖e t w‖ ≤ C * ‖j w‖ := by
    have hz := (radialCompletedRate A t w).property m
    change ‖coordinates m (radialCompletedRate A t w)‖ ≤ C * ‖coordinates (m+1) w‖
    calc
      _ ≤ xNorm m (radialCompletedRate A t w) := coordinates_norm_le_xNorm hz
      _ ≤ D * xNorm (m+1) w := hPrice t ht w.property hz (radial_completed_rate_spec A t w)
      _ ≤ C * ‖coordinates (m+1) w‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (xNorm_le_coordinates (w.property (m+1))) hD
  let B (t : ℝ) : Phase →L[ℝ] Phase := (e t).extendOfNorm j ∘L projectToFree
  refine ⟨C * ‖projectToFree‖, mul_nonneg hC projectToFree.opNorm_nonneg, B, fun t ht => ⟨?_,?_⟩⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right
        (LinearMap.opNorm_extendOfNorm_le hj hC (hBound t ht)) projectToFree.opNorm_nonneg)
  · intro w
    have hp : projectToFree (coordinates (m+1) w) = j w :=
      Subtype.ext (freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order (w.property (m+1))))
    change (e t).extendOfNorm j (projectToFree (coordinates (m+1) w)) = _
    rw [hp, LinearMap.extendOfNorm_eq hj ⟨C, hBound t ht⟩]
    rfl

end QG.Scalar.Geometry.Dirichlet
