import QG.Scalar.BlackHoles.Records.Memory.FinalClockEntropy
import QG.Scalar.BlackHoles.Records.Outgoing.RunDilation

/-! Returned-band and conditional ray estimates from untraced column comparisons. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Dial Mesh dimension)
open Canonical.BH.Driven

variable {H K L N E : Hilbert}

private theorem projection_contraction {P : Op H} (hP : IsStarProjection P) (v : H.E) :
    ‖P v‖ ≤ ‖v‖ :=
  (P.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg v)).trans_eq (one_mul _))

/-- A projected omitted component costs the square of the comparison error plus its own leakage. -/
theorem projection_comparison_sq {P : Op H} (hP : IsStarProjection P) (v a : H.E) :
    ‖P v‖ ^ 2 ≤ (‖v - a‖ + ‖P a‖) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    ‖P v‖ = ‖P (v - a) + P a‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖P (v - a)‖ + ‖P a‖ := norm_add_le _ _
    _ ≤ ‖v - a‖ + ‖P a‖ := add_le_add (projection_contraction hP _) le_rfl

private theorem projection_sq_add (v : H.E) {P Q T : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hT : IsStarProjection T)
    (h : P = Q + T) : ‖P v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖T v‖ ^ 2 := by
  have he : ev v P = ev v Q + ev v T := by
    rw [h]
    change ⟪v, Q v + T v⟫_ℂ = _
    exact inner_add_right _ _ _
  simpa only [projectionEv hP, projectionEv hQ, projectionEv hT, Complex.add_re, Complex.ofReal_re]
    using congrArg Complex.re he

/-- The joint failure of returned-band and ray tests consists of two orthogonal rows. -/
theorem returned_ray_rejection_sq {P T : Op H} (hP : IsStarProjection P)
    (hT : IsStarProjection T) (hTP : T * P = T) (v : H.E) :
    ‖(1 - T) v‖ ^ 2 = ‖(1 - P) v‖ ^ 2 + ‖(P - T) v‖ ^ 2 :=
  projection_sq_add v hT.one_sub hP.one_sub (hT.sub_of_mul_eq_left hP hTP) (by abel)

/-- A single comparison with the joint good ray bounds the total omitted mass. -/
theorem returned_ray_joint_bound {P T : Op H} (hP : IsStarProjection P)
    (hT : IsStarProjection T) (hTP : T * P = T) (v a : H.E) :
    ‖(1 - P) v‖ ^ 2 + ‖(P - T) v‖ ^ 2 ≤ (‖v - a‖ + ‖(1 - T) a‖) ^ 2 := by
  rw [← returned_ray_rejection_sq hP hT hTP]
  exact projection_comparison_sq hT.one_sub v a

private theorem success_projection_sq {P : Op H} (hP : IsStarProjection P) {v : H.E}
    (hv : ‖v‖ = 1) : ‖P v‖ ^ 2 = 1 - ‖(1 - P) v‖ ^ 2 := by
  have he := projection_sq_add v (IsStarProjection.one (Op H))
    hP.one_sub hP (by abel)
  change ‖v‖ ^ 2 = _ at he
  rw [hv, one_pow] at he
  linarith

/-- The missing ray probability on the normalized successful branch is the
omitted norm squared divided by the success probability. -/
theorem conditional_ray_rejection {P T : Op H} (hT : IsStarProjection T)
    (hTP : T * P = T) (v : H.E) (hPv : P v ≠ 0) :
    1 - (ev (NormedSpace.normalize (P v)) T).re = ‖(P - T) v‖ ^ 2 / ‖P v‖ ^ 2 := by
  let a := NormedSpace.normalize (P v)
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize hPv
  have hs : ‖P v‖ • a = P v := NormedSpace.norm_smul_normalize _
  have hPT (x : H.E) : T (P x) = T x := DFunLike.congr_fun hTP x
  have hab : ‖P v‖ • (1 - T) a = (P - T) v := by
    rw [← Complex.coe_smul, ← map_smul, Complex.coe_smul, hs]
    change P v - T (P v) = P v - T v
    rw [hPT]
  have he := success_projection_sq hT ha
  rw [projectionEv hT, Complex.ofReal_re]
  rw [← hab, norm_smul, Real.norm_of_nonneg (norm_nonneg (P v)), mul_pow,
    mul_comm (‖P v‖ ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hPv))]
  linarith

/-- Distinct norm comparisons may control the rare failure to return and the
larger clock-ray spread. The denominating probability is at least `1 - p`. -/
theorem returned_ray_from_comparisons {P T : Op H} (hP : IsStarProjection P)
    (hT : IsStarProjection T) (hTP : T * P = T) {v : H.E} (hv : ‖v‖ = 1)
    (a b : H.E) {p η : ℝ} (hp : p < 1) (hη : 0 ≤ η)
    (ha : (‖v - a‖ + ‖(1 - P) a‖) ^ 2 ≤ p)
    (hb : (‖v - b‖ + ‖(P - T) b‖) ^ 2 ≤ (1 - p) * η) :
    ‖(1 - P) v‖ ^ 2 ≤ p ∧
    1 - η ≤ (ev (NormedSpace.normalize (P v)) T).re := by
  have hreturn := (projection_comparison_sq hP.one_sub v a).trans ha
  have hsuccess : 1 - p ≤ ‖P v‖ ^ 2 := by rw [success_projection_sq hP hv]; linarith
  have hmass : 0 < ‖P v‖ ^ 2 := (sub_pos.mpr hp).trans_le hsuccess
  have hPv : P v ≠ 0 := by
    intro hz
    simp [hz] at hmass
  have hray := (projection_comparison_sq (hT.sub_of_mul_eq_left hP hTP) v b).trans hb
  have hcond : ‖(P - T) v‖ ^ 2 / ‖P v‖ ^ 2 ≤ η := by
    apply (div_le_iff₀ hmass).mpr
    rw [mul_comm η]
    exact hray.trans (mul_le_mul_of_nonneg_right hsuccess hη)
  refine ⟨hreturn, ?_⟩
  rw [← conditional_ray_rejection hT hTP v hPv] at hcond
  linarith

private theorem clock_ray_projections (D : Split K L N) (U : Iso E L) (z : E.E) (hz : ‖z‖ = 1) :
    let P := D.right.pull (projector U)
    let T := D.right.pull (outer (U z) (U z))
    IsStarProjection P ∧ IsStarProjection T ∧ T * P = T := by
  let P := D.right.pull (projector U)
  let T := D.right.pull (outer (U z) (U z))
  have hUz : ‖U z‖ = 1 := (U.norm_map z).trans hz
  have hT : IsStarProjection (outer (U z) (U z)) :=
    InnerProductSpace.isStarProjection_rankOne_self hUz
  refine ⟨split_left_projection (swapLegs D) (projector_star U),
    split_left_projection (swapLegs D) hT, ?_⟩
  have hfix : projector U (U z) = U z := by
    change U (U.toContinuousLinearMap.adjoint (U z)) = U z
    rw [adjointIso]
  have h (y : L.E) : ⟪U z, projector U y⟫_ℂ = ⟪U z, y⟫_ℂ := by
    exact ((projector_star U).isSelfAdjoint.isSymmetric (U z) y).symm.trans
      (congrArg (fun v => ⟪v, y⟫_ℂ) hfix)
  apply onTotal (pairTotal D)
  rintro ⟨x, y⟩
  change D.right.pull (outer (U z) (U z)) (D.right.pull (projector U) (D.pair x y)) = _
  rw [D.second, D.second, D.second]
  simp only [ScalarModel.outer, InnerProductSpace.rankOne_apply, h]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {body : Body.Calibration b}
variable {M : Body.Assignment f body} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Separate the actual dial inside the final environment while keeping the
detector's unused output with the other nonclock factors. -/
theorem final_environment_dial_split {V : Run Q r} (D : FinalRunDilation V) :
    ∃ (S : Hilbert) (B : Split D.stockField DetectorEnvironment S)
      (J : Split V.engine.dial.H S D.environment),
      (∀ a v e, J.pair a (B.pair v e) = D.detector.pair e (D.dial.pair v a)) ∧
      (∀ T, J.left.pull T = D.detector.right.pull (D.dial.right.pull T)) := by
  obtain ⟨S, ⟨B⟩⟩ := hasSplit D.stockField DetectorEnvironment
  obtain ⟨J, hp, hl, _, _⟩ := reassociateSplit_exists (swapLegs D.dial) (swapLegs D.detector) B
  exact ⟨S, B, J, hp, hl⟩

/-- Fix the nonclock returned line and retain the entire supplied clock leg. -/
def fixed_return_clock (J : Split E K L) (a : K.E) (ha : ‖a‖ = 1) : Iso E L where
  toLinearMap := (pairWith J a).toLinearMap
  norm_map' z := by
    change ‖J.pair z a‖ = ‖z‖
    rw [pairNorm, ha, mul_one]

theorem fixed_return_clock_projector (J : Split E K L) (a : K.E) (ha : ‖a‖ = 1) :
    projector (fixed_return_clock J a ha) = J.right.pull (outer a a) :=
  (right_outer J a a).symm

theorem fixed_return_clock_ray (J : Split E K L) (a : K.E) (ha : ‖a‖ = 1) (z : E.E) :
    outer (fixed_return_clock J a ha z) (fixed_return_clock J a ha z) =
      J.left.pull (outer z z) * J.right.pull (outer a a) :=
  split_outer_product J z z a a

/-- Feed vector comparisons on the actual final engine column directly to the
endpoint entropy theorem. The two comparison errors are independent premises. -/
theorem final_run_clock_entropy_from_comparisons {V : Run Q r} (D : FinalRunDilation V)
    [FiniteDimensional ℂ E.E] (U : Iso E D.environment) (z : E.E) (hz : ‖z‖ = 1)
    {p η : ℝ} (hp : p ≤ 1 / 2) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hcompare :
      let P := D.output.right.pull (projector U)
      let T := D.output.right.pull (outer (U z) (U z))
      ∀ u : Letters.E, ‖u‖ = 1 → ∃ a b : D.carrier.E,
        (‖D.column u - a‖ + ‖(1 - P) a‖) ^ 2 ≤ p ∧
        (‖D.column u - b‖ + ‖(P - T) b‖) ^ 2 ≤ (1 - p) * η) :
    Page.finalEntropy V.read
      (binaryEntropy p + p * Real.log (3 * (V.occupiedLabels Finset.univ).card : ℕ) +
        (binaryEntropy η + η * Real.log (Module.finrank ℂ E.E))) := by
  obtain ⟨hP, hT, hTP⟩ := clock_ray_projections D.output U z hz
  have hbound (u : Letters.E) (hu : ‖u‖ = 1) :
      ‖(1 - D.output.right.pull (projector U)) (D.column u)‖ ^ 2 ≤ p ∧
      1 - η ≤ (ev (NormedSpace.normalize (D.output.right.pull (projector U) (D.column u)))
        (D.output.right.pull (outer (U z) (U z)))).re := by
    obtain ⟨a, b, ha, hb⟩ := hcompare u hu
    exact returned_ray_from_comparisons hP hT hTP ((D.column.norm_map u).trans hu) a b
      (hp.trans_lt (by norm_num)) hη.le ha hb
  exact run_finalClockEntropy V D.output D.column D.record_pull U z hz hp hη hηhalf
    (fun u hu => (hbound u hu).1) (fun u hu => (hbound u hu).2)

/-- Use the whole actual dial as the successful band and its prescribed central ray. -/
theorem final_run_dial_entropy_from_comparisons {V : Run Q r} (D : FinalRunDilation V)
    {S : Hilbert} (J : Split V.engine.dial.H S D.environment)
    (hdial : ∀ T, J.left.pull T = D.detector.right.pull (D.dial.right.pull T))
    (a : S.E) (ha : ‖a‖ = 1) (z : V.engine.dial.H.E) (hz : ‖z‖ = 1)
    {p η : ℝ} (hp : p ≤ 1 / 2) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hcompare :
      let P := D.output.right.pull (J.right.pull (outer a a))
      let T := D.output.right.pull (D.detector.right.pull (D.dial.right.pull (outer z z)) *
        J.right.pull (outer a a))
      ∀ u : Letters.E, ‖u‖ = 1 → ∃ b c : D.carrier.E,
        (‖D.column u - b‖ + ‖(1 - P) b‖) ^ 2 ≤ p ∧
        (‖D.column u - c‖ + ‖(P - T) c‖) ^ 2 ≤ (1 - p) * η) :
    Page.finalEntropy V.read
      (binaryEntropy p + p * Real.log (3 * (V.occupiedLabels Finset.univ).card : ℕ) +
        (binaryEntropy η + η * Real.log (dimension R V.engine.dial.T))) := by
  have hdim : Module.finrank ℂ V.engine.dial.H.E = dimension R V.engine.dial.T := by
    change Module.finrank ℂ (EuclideanSpace ℂ (Fin (dimension R V.engine.dial.T))) = _
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [← hdim]
  apply final_run_clock_entropy_from_comparisons D (fixed_return_clock J a ha) z hz hp hη hηhalf
  dsimp only
  rw [fixed_return_clock_projector, fixed_return_clock_ray, hdial]
  exact hcompare

end QG.Scalar.Records
