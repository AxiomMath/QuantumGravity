import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContrast
import QG.Boson.Boost.Screen
import QG.Canonical.LogMass
import Mathlib.Topology.Instances.Matrix

/-! The canonical rest boost as a Lorentz transformation and its action on
the spatial null screen. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem boostTo_smul (P : Four) (a : ℝ) (q : Four) :
    boostTo P (a • q) = a • boostTo P q := by
  let m := invariantMass P
  apply Prod.ext
  · change (P.1 * (a * q.1) + ⟪P.2, a • q.2⟫_ℝ) / m =
      a * ((P.1 * q.1 + ⟪P.2, q.2⟫_ℝ) / m)
    rw [real_inner_smul_right]
    ring
  · change a • q.2 + ((a * q.1 + ⟪P.2, a • q.2⟫_ℝ / (P.1 + m)) / m) • P.2 =
      a • (q.2 + ((q.1 + ⟪P.2, q.2⟫_ℝ / (P.1 + m)) / m) • P.2)
    rw [real_inner_smul_right, smul_add, smul_smul]
    congr 2
    ring

private def boostLinear (P : Four) : Four →ₗ[ℝ] Four where
  toFun := boostTo P
  map_add' := boostTo_add P
  map_smul' := boostTo_smul P

private theorem minkowski_square_add (q r : Four) :
    minkowski (q + r) (q + r) =
      minkowski q q + minkowski r r + 2 * minkowski q r := by
  simp only [minkowski, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  rw [real_inner_comm r.2 q.2]
  ring

theorem boostTo_preserves_minkowski (P : Four) (hP : ‖P.2‖ < P.1) (q r : Four) :
    minkowski (boostTo P q) (boostTo P r) = minkowski q r := by
  have h := boostTo_preserves_square P hP (q + r)
  rw [boostTo_add, minkowski_square_add, minkowski_square_add,
    boostTo_preserves_square P hP q, boostTo_preserves_square P hP r] at h
  linarith only [h]

private theorem invariantMass_reverse (P : Four) :
    invariantMass (P.1, -P.2) = invariantMass P := by
  simp [invariantMass, minkowski]

private theorem minkowski_boostTo_left (P q r : Four) :
    minkowski (boostTo P q) r = minkowski q (rest P r) := by
  simp only [minkowski, rest, boostTo, invariantMass_reverse,
    inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_smul_left]
  rw [real_inner_comm q.2 P.2]
  ring

private theorem eq_of_minkowski_left {x y : Four} (h : ∀ q, minkowski q x = minkowski q y) :
    x = y := by
  have he : x.1 = y.1 := by simpa [minkowski] using h (1, 0)
  have hs (v : Space3) : ⟪v, x.2⟫_ℝ = ⟪v, y.2⟫_ℝ := by
    simpa [minkowski] using h (0, v)
  apply Prod.ext he
  have hz := hs (x.2 - y.2)
  have hn : ‖x.2 - y.2‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, hz, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    ((sq_eq_sq₀ (norm_nonneg _) (le_refl (0 : ℝ))).mp (by simpa using hn)))

theorem rest_boostTo (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    rest P (boostTo P q) = q := by
  apply eq_of_minkowski_left
  intro r
  rw [← minkowski_boostTo_left, boostTo_preserves_minkowski P hP]

theorem boostTo_rest (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    boostTo P (rest P q) = q := by
  simpa only [rest, neg_neg] using
    rest_boostTo ((P.1, -P.2) : Four) (by simpa only [norm_neg] using hP) q

private def flipSpace : Four →ₗ[ℝ] Four :=
  (LinearMap.fst ℝ ℝ Space3).prod (-LinearMap.snd ℝ ℝ Space3)

private theorem flipSpace_sq : flipSpace.comp flipSpace = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨t, x⟩
  change (t, -(-x)) = (t, x)
  rw [neg_neg]

private theorem boostLinear_flip (P : Four) :
    (boostLinear (P.1, -P.2)).comp flipSpace = flipSpace.comp (boostLinear P) := by
  apply LinearMap.ext
  intro q
  change boostTo (P.1, -P.2) (q.1, -q.2) = ((boostTo P q).1, -(boostTo P q).2)
  simp [boostTo, invariantMass_reverse, smul_neg, add_comm]

private theorem det_boostLinear_sq (P : Four) (hP : ‖P.2‖ < P.1) :
    (LinearMap.det (boostLinear P))^2 = 1 := by
  have hflip := congrArg LinearMap.det flipSpace_sq
  rw [LinearMap.det_comp, LinearMap.det_id] at hflip
  have hne : LinearMap.det flipSpace ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hflip
    exact zero_ne_one hflip
  have hs := congrArg LinearMap.det (boostLinear_flip P)
  simp only [LinearMap.det_comp] at hs
  rw [mul_comm (LinearMap.det flipSpace)] at hs
  have he := mul_right_cancel₀ hne hs
  have hi : (boostLinear (P.1, -P.2)).comp (boostLinear P) = LinearMap.id :=
    LinearMap.ext (rest_boostTo P hP)
  have hd := congrArg LinearMap.det hi
  rwa [LinearMap.det_comp, he, ← pow_two, LinearMap.det_id] at hd

private theorem continuousOn_boost_path (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    ContinuousOn (fun s : ℝ => boostTo (P.1, s • P.2) q) (Icc 0 1) := by
  let V (s : ℝ) := s • P.2
  let m (s : ℝ) := invariantMass (P.1, V s)
  have hV : Continuous V := continuous_id.smul continuous_const
  have h : ∀ s ∈ Icc (0 : ℝ) 1, ‖V s‖ < P.1 := by
    intro s hs
    change ‖s • P.2‖ < P.1
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hP
  have hm : Continuous m := by
    unfold m invariantMass minkowski
    dsimp only
    fun_prop
  have hm₀ (s : ℝ) (hs : s ∈ Icc 0 1) : 0 < m s := invariantMass_pos_of_future _ (h s hs)
  have hE := (norm_nonneg _).trans_lt hP
  have hI : Continuous (fun s => ⟪V s, q.2⟫_ℝ) := hV.inner continuous_const
  change ContinuousOn (fun s => ((P.1 * q.1 + ⟪V s, q.2⟫_ℝ) / m s,
    q.2 + ((q.1 + ⟪V s, q.2⟫_ℝ / (P.1 + m s)) / m s) • V s)) _
  exact ((continuousOn_const.add hI.continuousOn).div hm.continuousOn
    (fun s hs => (hm₀ s hs).ne')).prodMk
    (continuousOn_const.add (((continuousOn_const.add
      (hI.continuousOn.div (continuousOn_const.add hm.continuousOn)
        (fun s hs => (add_pos hE (hm₀ s hs)).ne'))).div hm.continuousOn
          (fun s hs => (hm₀ s hs).ne')).smul hV.continuousOn))

private theorem boostLinear_det (P : Four) (hP : ‖P.2‖ < P.1) :
    LinearMap.det (boostLinear P) = 1 := by
  let f (s : ℝ) := LinearMap.det (boostLinear (P.1, s • P.2))
  have hsq (s : ℝ) (hs : s ∈ Icc 0 1) : f s ^ 2 = 1 := by
    apply det_boostLinear_sq
    change ‖s • P.2‖ < P.1
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hP
  have hP₀ : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hstart : f 0 = 1 := by
    change LinearMap.det (boostLinear (P.1, (0 : ℝ) • P.2)) = 1
    rw [zero_smul, show boostLinear (P.1, 0) = LinearMap.id from
      LinearMap.ext (boostTo_at_rest hP₀), LinearMap.det_id]
  have hc : ContinuousOn f (Icc 0 1) := by
    let b := Module.finBasis ℝ Four
    have hm : ContinuousOn (fun s : ℝ => LinearMap.toMatrix b b (boostLinear (P.1, s • P.2))) (Icc 0 1) := by
      apply continuousOn_pi.mpr
      intro i
      apply continuousOn_pi.mpr
      intro j
      simp only [LinearMap.toMatrix_apply]
      exact ((b.coord i).toContinuousLinearMap.continuous.comp_continuousOn
        (continuousOn_boost_path P hP (b j)))
    simpa only [f, Function.comp_def, id_eq, LinearMap.det_toMatrix] using
      (continuous_id.matrix_det.comp_continuousOn hm)
  have hpos : 0 < f 1 := by
    by_contra! hn
    have hz : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨hn, hstart.symm ▸ zero_le_one⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' zero_le_one hc hz
    have h := hsq s hs
    rw [he] at h
    norm_num at h
  have he : f 1 = 1 := (sq_eq_sq₀ hpos.le zero_le_one).1 (by simpa using hsq 1 (by simp))
  simpa only [f, one_smul] using he

/-- The proper future Lorentz map sending the rest fibre to P. -/
def pairBoost (P : Four) (hP : ‖P.2‖ < P.1) : Lorentz where
  L := LinearEquiv.ofLinearMap (boostLinear P) (boostLinear (P.1, -P.2))
    (LinearMap.ext (boostTo_rest P hP)) (LinearMap.ext (rest_boostTo P hP))
  metric := boostTo_preserves_minkowski P hP
  proper := boostLinear_det P hP
  future := by
    change 0 < (boostTo P (1, 0)).1
    simpa only [boostTo, mul_one, inner_zero_right, add_zero] using
      div_pos ((norm_nonneg _).trans_lt hP) (invariantMass_pos_of_future P hP)

@[simp] theorem pairBoost_apply (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    (pairBoost P hP).L q = boostTo P q := rfl

@[simp] theorem pairBoost_symm_apply (P : Four) (hP : ‖P.2‖ < P.1) (q : Four) :
    (pairBoost P hP).L.symm q = rest P q := rfl

theorem screenTransport_boostTo_gram (P : Four) (hP : ‖P.2‖ < P.1) {k : Space3} (hk : k ≠ 0)
    (a b : Axis) :
    (∑ j, Canonical.LogMass.screenTransport (boostTo P) k a j *
      Canonical.LogMass.screenTransport (boostTo P) k b j) =
      (if a = b then 1 else 0) - k a * k b / ‖k‖ ^ 2 :=
  QG.Boson.screenMap_gram (pairBoost P hP) hk _ _

theorem screenTransport_rest_boostTo (P : Four) (hP : ‖P.2‖ < P.1)
    {k : Space3} (hk : k ≠ 0) (a i : Axis) :
    (∑ j, Canonical.LogMass.screenTransport (boostTo P) k a j *
      Canonical.LogMass.screenTransport (rest P) (boostMomentum P k) j i) =
      (if i = a then 1 else 0) - k a * k i / ‖k‖ ^ 2 :=
  QG.Boson.screenMap_inverse (pairBoost P hP) hk _ _

end QG.Scalar.Scattering
