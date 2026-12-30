import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Laboratory.Paths.PathPacket

/-! The actual joined reset input is the Lebesgue Schwartz product of the vacuum and packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Recognition Witness

open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete
open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private pathPacketProfile pathPacketProfile_memLp pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

variable {n : ℕ}

private def leftCoord (x : Coord (n+n)) : Coord n :=
  WithLp.toLp 2 (fun i => x (Fin.castAdd n i))

private def rightCoord (x : Coord (n+n)) : Coord n :=
  WithLp.toLp 2 (fun i => x (Fin.natAdd n i))

private theorem leftCoord_join (x y : Coord n) : leftCoord (joinCoord x y) = x := by
  ext i
  exact joinCoord_left x y i

private theorem rightCoord_join (x y : Coord n) : rightCoord (joinCoord x y) = y := by
  ext i
  exact joinCoord_right x y i

private theorem joinCoord_unjoin (x : Coord (n+n)) : joinCoord (leftCoord x) (rightCoord x) = x := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => joinCoord_left _ _ i, fun i => joinCoord_right _ _ i⟩

private def unjoinIso (n : ℕ) : Coord (n+n) ≃ₗᵢ[ℝ] WithLp 2 (Coord n × Coord n) where
  toFun x := WithLp.toLp 2 (leftCoord x, rightCoord x)
  invFun p := joinCoord p.fst p.snd
  left_inv := joinCoord_unjoin
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (leftCoord_join _ _) (rightCoord_join _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, leftCoord, rightCoord]

private def unjoin (n : ℕ) : Coord (n+n) ≃ᵐ Coord n × Coord n :=
  ((unjoinIso n).toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.toLp 2 _).symm

private theorem unjoin_measurePreserving (n : ℕ) :
    MeasurePreserving (unjoin n) volume ((volume : Measure (Coord n)).prod volume) :=
  (WithLp.volume_preserving_ofLp (Coord n) (Coord n)).comp (unjoinIso n).measurePreserving

private theorem leftCoord_qmp (n : ℕ) :
    Measure.QuasiMeasurePreserving (@leftCoord n) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (unjoin_measurePreserving n).quasiMeasurePreserving

private theorem rightCoord_qmp (n : ℕ) :
    Measure.QuasiMeasurePreserving (@rightCoord n) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp (unjoin_measurePreserving n).quasiMeasurePreserving

private theorem joined_memLp (u v : Osc n) :
    MemLp (fun x => u (leftCoord x) * v (rightCoord x)) 2 volume := by
  have hL := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving (leftCoord_qmp n)
  have hR := (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving (rightCoord_qmp n)
  apply (memLp_two_iff_integrable_sq_norm (hL.mul hR)).mpr
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  change Integrable (fun x => ‖u (leftCoord x) * v (rightCoord x)‖ ^ 2) volume
  simp only [norm_mul, mul_pow]
  exact ((unjoin_measurePreserving n).integrable_comp_emb (unjoin n).measurableEmbedding).mpr (hu.mul_prod hv)

private def lpPair (u v : Osc n) : Osc (n+n) := (joined_memLp u v).toLp _

private theorem lpPair_ae (u v : Osc n) :
    ⇑(lpPair u v) =ᵐ[volume] fun x => u (leftCoord x) * v (rightCoord x) :=
  (joined_memLp u v).coeFn_toLp

private theorem lpPair_inner (u v s t : Osc n) :
    ⟪lpPair u v, lpPair s t⟫_ℂ = ⟪u, s⟫_ℂ * ⟪v, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def u s, L2.inner_def v t]
  rw [← integral_prod_mul]
  rw [← (unjoin_measurePreserving n).integral_comp']
  apply integral_congr_ae
  filter_upwards [lpPair_ae u v, lpPair_ae s t] with x hx hy
  rw [hx, hy]
  change ⟪u (leftCoord x) * v (rightCoord x), s (leftCoord x) * t (rightCoord x)⟫_ℂ =
    ⟪u (leftCoord x), s (leftCoord x)⟫_ℂ * ⟪v (rightCoord x), t (rightCoord x)⟫_ℂ
  simp only [RCLike.inner_apply', map_mul]
  ring

private theorem lpPair_norm (u v : Osc n) : ‖lpPair u v‖ = ‖u‖ * ‖v‖ := by
  have h := lpPair_inner u v u v
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj, ← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

private def lpPairLeft (u : Osc n) : Osc n →L[ℂ] Osc (n+n) :=
  LinearMap.mkContinuous
    { toFun := lpPair u
      map_add' := fun v w => by
        apply Lp.ext
        have h := (Lp.coeFn_add v w).comp_tendsto (rightCoord_qmp n).tendsto_ae
        filter_upwards [lpPair_ae u (v+w), lpPair_ae u v, lpPair_ae u w,
          Lp.coeFn_add (lpPair u v) (lpPair u w), h] with x h1 h2 h3 h4 h5
        simp only [Function.comp_apply, Pi.add_apply] at h4 h5
        rw [h1, h4, h2, h3, h5, mul_add]
      map_smul' := fun z v => by
        apply Lp.ext
        have h := (Lp.coeFn_smul z v).comp_tendsto (rightCoord_qmp n).tendsto_ae
        filter_upwards [lpPair_ae u (z • v), lpPair_ae u v,
          Lp.coeFn_smul z (lpPair u v), h] with x h1 h2 h3 h4
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h3 h4
        rw [h1, RingHom.id_apply, h3, h2, h4]
        ring }
    ‖u‖ (fun v => (lpPair_norm u v).le)

private def vacConst (n : ℕ) : ℂ :=
  (‖core (H := oscillatorSpace n) one_pos (LinearIsometryEquiv.refl ℂ (Osc n)) (packet 1 (0 : Occupation n))‖ : ℂ)⁻¹

private theorem vacConst_ne (n : ℕ) : vacConst n ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (packet_norm_pos (H := oscillatorSpace n) one_pos
    (LinearIsometryEquiv.refl ℂ (Osc n)) 0).ne')

private theorem coordinateVacuum_ae (n : ℕ) :
    ⇑(show Osc n from coordinateVacuum n) =ᵐ[(volume : Measure (Coord n))] fun x => vacConst n * gaussian 1 x := by
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc n := LinearIsometryEquiv.refl ℂ _
  rw [show coordinateVacuum n = core one_pos U (unitPoly one_pos U 0) from
    occupationBasis_apply _ _ _]
  have h := core_rep one_pos U (unitPoly one_pos U 0)
  change ∀ᵐ x ∂volume, (show Osc n from core one_pos U (unitPoly one_pos U 0)) x =
      realize 1 (unitPoly one_pos U 0) x at h
  filter_upwards [h] with x hx
  rw [hx]
  change realize (n := n) 1 (vacConst n • packet 1 0) x = _
  rw [map_smul, packet_zero, realize_one, Pi.smul_apply, smul_eq_mul]

private theorem gaussian_unjoin (x : Coord (n+n)) :
    gaussian 1 x = gaussian 1 (leftCoord x) * gaussian 1 (rightCoord x) := by
  have h : ‖x‖ ^ 2 = ‖leftCoord x‖ ^ 2 + ‖rightCoord x‖ ^ 2 := by
    rw [← (unjoinIso n).norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [gaussian, gaussian, gaussian, h, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private def vacScale (n : ℕ) : ℂ := vacConst (n+n) / (vacConst n * vacConst n)

private theorem vacScale_lpPair (n : ℕ) :
    vacScale n • lpPair (coordinateVacuum n) (coordinateVacuum n) = coordinateVacuum (n+n) := by
  apply Lp.ext
  let g := coordinateVacuum n
  have hL := (coordinateVacuum_ae n).comp_tendsto (leftCoord_qmp n).tendsto_ae
  have hR := (coordinateVacuum_ae n).comp_tendsto (rightCoord_qmp n).tendsto_ae
  filter_upwards [Lp.coeFn_smul (vacScale n) (lpPair g g), lpPair_ae g g,
    coordinateVacuum_ae (n+n), hL, hR] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h4 h5
  change (vacScale n • lpPair g g) x = (show Osc (n+n) from coordinateVacuum (n+n)) x
  rw [h1, h2, h3, h4, h5, gaussian_unjoin, vacScale]
  field_simp [vacConst_ne]

private theorem lpPair_weyl_right (u v : Osc n) (q p : Coord n) :
    lpPair u (weylCoord 1 q p v) =
      weylCoord 1 (joinCoord 0 q) (joinCoord 0 p) (lpPair u v) := by
  apply Lp.ext
  have hR := Filter.EventuallyEq.comp_tendsto (weylCoord_apply 1 q p v) (rightCoord_qmp n).tendsto_ae
  have hS := (lpPair_ae u v).comp_tendsto
    (measurePreserving_sub_right volume (joinCoord 0 q)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [lpPair_ae u (weylCoord 1 q p v),
    weylCoord_apply 1 (joinCoord 0 q) (joinCoord 0 p) (lpPair u v), hR, hS]
    with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 h4
  have hl : leftCoord (x - joinCoord 0 q) = leftCoord x := by
    ext i
    simp [leftCoord, PiLp.sub_apply, joinCoord_left]
  have hr : rightCoord (x - joinCoord 0 q) = rightCoord x - q := by
    ext i
    change x (Fin.natAdd n i) - joinCoord 0 q (Fin.natAdd n i) =
      x (Fin.natAdd n i) - q i
    rw [joinCoord_right]
  have hp : ⟪joinCoord 0 p, x - (2 : ℝ)⁻¹ • joinCoord 0 q⟫_ℝ =
      ⟪p, rightCoord x - (2 : ℝ)⁻¹ • q⟫_ℝ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_add, PiLp.sub_apply, PiLp.smul_apply,
      joinCoord_left, joinCoord_right, PiLp.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add]
    rfl
  rw [h1, h2, h3, h4, hl, hr, hp]
  ring

private theorem pair_coordinateVacuum (J : Split (oscillatorSpace n) (oscillatorSpace n)
      (oscillatorSpace (n+n)))
    (hV : J.pair (coordinateVacuum n) (coordinateVacuum n) = coordinateVacuum (n+n))
    (hW : ∀ q p u v : Coord n,
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+n)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (v : Osc n) : J.pair (coordinateVacuum n) v = vacScale n • lpPair (coordinateVacuum n) v := by
  let g : Osc n := coordinateVacuum n
  let L : Osc n →L[ℂ] Osc (n+n) := pairWith (Records.swapLegs J) g
  let M : Osc n →L[ℂ] Osc (n+n) := vacScale n • lpPairLeft g
  suffices he : L = M by exact DFunLike.congr_fun he v
  apply onTotal (coordinateVacuum_spec n).2
  intro a
  let q := a.fst
  let p := a.snd
  change J.pair g (weylCoord 1 q p g) = vacScale n • lpPair g (weylCoord 1 q p g)
  have hh := DFunLike.congr_fun (hW 0 0 q p) (J.pair g g)
  rw [mul_apply_eq_comp, J.second, J.first] at hh
  change J.pair (weylCoord 1 0 0 g) (weylCoord 1 q p g) =
    weylCoord 1 (joinCoord 0 q) (joinCoord 0 p) (J.pair g g) at hh
  have hv : J.pair g g = coordinateVacuum (n+n) := hV
  rw [weylCoord_zero, hv, ← vacScale_lpPair n, map_smul] at hh
  exact hh.trans (congrArg (vacScale n • ·) (lpPair_weyl_right g g q p).symm)

variable {c : Constants} {l : Layout} {r : ℝ}

private theorem pathPacketProfile_compact (R : Reset l r c) :
    HasCompactSupport (pathPacketProfile R) := by
  let K : Set (Coord 4) := WithLp.toLp 2 '' (univ.pi fun _ : Fin 4 => Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ_pi (fun _ => isCompact_Icc)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  refine HasCompactSupport.intro hK fun y hy => ?_
  have hn : ¬∀ i : Fin 4, y i ∈ Icc (-1 : ℝ) 1 := by
    intro hi
    exact hy ⟨WithLp.ofLp y, mem_univ_pi.mpr hi, rfl⟩
  obtain ⟨i, hi⟩ := not_forall.mp hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have ht : y i ∉ tsupport (R.packet (pathSlotIndex i)) :=
    fun ht => hi (Ioo_subset_Icc_self ((R.fresh (pathSlotIndex i)).2.1 ht))
  simpa using congrArg Complex.ofReal (image_eq_zero_of_notMem_tsupport ht)

private theorem pathPacketProfile_smooth (R : Reset l r c) :
    ContDiff ℝ ∞ (pathPacketProfile R) := by
  rw [contDiff_infty]
  intro k
  apply contDiff_prod
  intro i _
  let P : Coord 4 →L[ℝ] ℝ := EuclideanSpace.proj i
  exact Complex.ofRealCLM.contDiff.comp (((R.fresh (pathSlotIndex i)).1 k).comp P.contDiff)

private theorem gaussian_smooth (n : ℕ) : ContDiff ℝ ∞ (gaussian 1 : Wave n) :=
  Complex.ofRealCLM.contDiff.comp (((contDiff_norm_sq ℝ).neg.div_const (2 * 1)).exp)

private theorem gaussian_ne (x : Coord n) : gaussian 1 x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private def resetMultiplier (R : Reset l r c) : Coord 4 → ℂ :=
  fun x => pathPacketProfile R x * (gaussian 1 x)⁻¹

private theorem resetMultiplier_temperate (R : Reset l r c) :
    (resetMultiplier R).HasTemperateGrowth := by
  have hC : HasCompactSupport (resetMultiplier R) := (pathPacketProfile_compact R).mul_right
  exact hC.hasTemperateGrowth ((pathPacketProfile_smooth R).mul ((gaussian_smooth 4).inv gaussian_ne))

private def rightCoordCLM (n : ℕ) : Coord (n+n) →L[ℝ] Coord n :=
  (WithLp.sndL 2 ℝ (Coord n) (Coord n)).comp (unjoinIso n).toContinuousLinearEquiv.toContinuousLinearMap

/-- A Schwartz representative of the actual joined reset input. -/
def pathResetSchwartz (R : Reset l r c) : SchwartzMap (Coord (4+4)) ℂ :=
  (vacScale 4 * vacConst 4) •
    SchwartzMap.smulLeftCLM ℂ (resetMultiplier R ∘ rightCoordCLM 4) (schwartzRealize one_pos 1)

private theorem pathResetSchwartz_apply (R : Reset l r c) (x : Coord (4+4)) :
    pathResetSchwartz R x =
      vacScale 4 * ((vacConst 4 * gaussian 1 (leftCoord x)) * pathPacketProfile R (rightCoord x)) := by
  have h := (resetMultiplier_temperate R).comp (rightCoordCLM 4).hasTemperateGrowth
  rw [pathResetSchwartz, smul_apply, SchwartzMap.smulLeftCLM_apply_apply h, schwartzRealize_apply, realize_one,
    smul_eq_mul, smul_eq_mul, gaussian_unjoin]
  change vacScale 4 * vacConst 4 * ((pathPacketProfile R (rightCoord x) *
    (gaussian 1 (rightCoord x))⁻¹) * (gaussian 1 (leftCoord x) * gaussian 1 (rightCoord x))) = _
  field_simp [gaussian_ne]

/-- The exact joined input, for any split with the verified vacuum and Weyl identities,
has a Lebesgue Schwartz representative depending only on the given reset. -/
theorem pathResetInput_schwartz (R : Reset l r c)
    (J : Split (oscillatorSpace 4) (oscillatorSpace 4) (oscillatorSpace (4+4)))
    (hV : J.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (hW : ∀ q p u v : Coord 4,
      J.left.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (4+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v))) :
    J.pair (coordinateVacuum 4) (pathPacketVector R) = (pathResetSchwartz R).toLp 2 volume := by
  rw [pair_coordinateVacuum J hV hW]
  apply Lp.ext
  let g : Osc 4 := coordinateVacuum 4
  let v := pathPacketVector R
  have hL := (coordinateVacuum_ae 4).comp_tendsto (leftCoord_qmp 4).tendsto_ae
  have hv : ⇑v =ᵐ[volume] pathPacketProfile R := (pathPacketProfile_memLp R).coeFn_toLp
  have hR := hv.comp_tendsto (rightCoord_qmp 4).tendsto_ae
  filter_upwards [Lp.coeFn_smul (vacScale 4) (lpPair g v), lpPair_ae g v,
    (pathResetSchwartz R).coeFn_toLp 2 volume, hL, hR] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h4 h5
  change (vacScale 4 • lpPair g v) x = ((pathResetSchwartz R).toLp 2 volume) x
  rw [h1, h2, h3, h4, h5, pathResetSchwartz_apply]

end QG.Scalar.Laboratory
