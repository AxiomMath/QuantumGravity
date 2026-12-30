import QG.Scalar.Laboratory.Resets.PaddedCubic
import QG.Scalar.Laboratory.Resets.PathResetProfile

/-! The selected coordinate split and its action on field-only cubic multipliers. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness
open private coordinateVacuum_spec joinCoord_inner from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private vacConst vacConst_ne coordinateVacuum_ae from QG.Scalar.Laboratory.Resets.PathResetProfile

variable {n m : ℕ}

private def joinedMemoryCoord (x : Coord (n + m)) : Coord m :=
  WithLp.toLp 2 (fun i => x (Fin.natAdd n i))

private theorem joinedFieldCoord_join (x : Coord n) (y : Coord m) :
    joinedFieldCoord (joinCoord x y) = x := by
  ext i
  exact joinCoord_left x y i

private theorem joinedMemoryCoord_join (x : Coord n) (y : Coord m) :
    joinedMemoryCoord (joinCoord x y) = y := by
  ext i
  exact joinCoord_right x y i

private theorem joinCoord_unjoin (x : Coord (n + m)) :
    joinCoord (joinedFieldCoord x) (joinedMemoryCoord x) = x := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => joinCoord_left _ _ i, fun i => joinCoord_right _ _ i⟩

private def unjoinIso (n m : ℕ) : Coord (n + m) ≃ₗᵢ[ℝ] WithLp 2 (Coord n × Coord m) where
  toFun x := WithLp.toLp 2 (joinedFieldCoord x, joinedMemoryCoord x)
  invFun p := joinCoord p.fst p.snd
  left_inv := joinCoord_unjoin
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (joinedFieldCoord_join _ _) (joinedMemoryCoord_join _ _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, joinedFieldCoord, joinedMemoryCoord]

private def unjoin (n m : ℕ) : Coord (n + m) ≃ᵐ Coord n × Coord m :=
  ((unjoinIso n m).toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.toLp 2 _).symm

private theorem unjoin_measurePreserving (n m : ℕ) :
    MeasurePreserving (unjoin n m) volume ((volume : Measure (Coord n)).prod volume) :=
  (WithLp.volume_preserving_ofLp (Coord n) (Coord m)).comp (unjoinIso n m).measurePreserving

private theorem joinedFieldCoord_qmp (n m : ℕ) :
    Measure.QuasiMeasurePreserving (@joinedFieldCoord n m) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (unjoin_measurePreserving n m).quasiMeasurePreserving

private theorem joinedMemoryCoord_qmp (n m : ℕ) :
    Measure.QuasiMeasurePreserving (@joinedMemoryCoord n m) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp (unjoin_measurePreserving n m).quasiMeasurePreserving

private theorem joined_memLp (u : Osc n) (v : Osc m) :
    MemLp (fun x => u (joinedFieldCoord x) * v (joinedMemoryCoord x)) 2 volume := by
  have hL := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving (joinedFieldCoord_qmp n m)
  have hR := (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving (joinedMemoryCoord_qmp n m)
  apply (memLp_two_iff_integrable_sq_norm (hL.mul hR)).mpr
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  change Integrable (fun x => ‖u (joinedFieldCoord x) * v (joinedMemoryCoord x)‖ ^ 2) volume
  simp only [norm_mul, mul_pow]
  exact ((unjoin_measurePreserving n m).integrable_comp_emb (unjoin n m).measurableEmbedding).mpr
    (hu.mul_prod hv)

private def lpPair (u : Osc n) (v : Osc m) : Osc (n + m) := (joined_memLp u v).toLp _

private theorem lpPair_ae (u : Osc n) (v : Osc m) :
    ⇑(lpPair u v) =ᵐ[volume] fun x => u (joinedFieldCoord x) * v (joinedMemoryCoord x) :=
  (joined_memLp u v).coeFn_toLp

private theorem lpPair_inner (u s : Osc n) (v t : Osc m) :
    ⟪lpPair u v, lpPair s t⟫_ℂ = ⟪u, s⟫_ℂ * ⟪v, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def u s, L2.inner_def v t]
  rw [← integral_prod_mul]
  rw [← (unjoin_measurePreserving n m).integral_comp']
  apply integral_congr_ae
  filter_upwards [lpPair_ae u v, lpPair_ae s t] with x hx hy
  rw [hx, hy]
  change ⟪u (joinedFieldCoord x) * v (joinedMemoryCoord x),
    s (joinedFieldCoord x) * t (joinedMemoryCoord x)⟫_ℂ =
    ⟪u (joinedFieldCoord x), s (joinedFieldCoord x)⟫_ℂ * ⟪v (joinedMemoryCoord x), t (joinedMemoryCoord x)⟫_ℂ
  simp only [RCLike.inner_apply', map_mul]
  ring

private theorem lpPair_norm (u : Osc n) (v : Osc m) : ‖lpPair u v‖ = ‖u‖ * ‖v‖ := by
  have h := lpPair_inner u u v v
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj, ← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

private def lpPairWithField (u : Osc n) : Osc m →L[ℂ] Osc (n + m) :=
  LinearMap.mkContinuous
    { toFun := lpPair u
      map_add' := fun v w => by
        apply Lp.ext
        have h := (Lp.coeFn_add v w).comp_tendsto (joinedMemoryCoord_qmp n m).tendsto_ae
        filter_upwards [lpPair_ae u (v+w), lpPair_ae u v, lpPair_ae u w,
          Lp.coeFn_add (lpPair u v) (lpPair u w), h] with x h1 h2 h3 h4 h5
        simp only [Function.comp_apply, Pi.add_apply] at h4 h5
        rw [h1, h4, h2, h3, h5, mul_add]
      map_smul' := fun z v => by
        apply Lp.ext
        have h := (Lp.coeFn_smul z v).comp_tendsto (joinedMemoryCoord_qmp n m).tendsto_ae
        filter_upwards [lpPair_ae u (z • v), lpPair_ae u v,
          Lp.coeFn_smul z (lpPair u v), h] with x h1 h2 h3 h4
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h3 h4
        rw [h1, RingHom.id_apply, h3, h2, h4]
        ring }
    ‖u‖ (fun v => (lpPair_norm u v).le)

private def lpPairWithMemory (v : Osc m) : Osc n →L[ℂ] Osc (n + m) :=
  LinearMap.mkContinuous
    { toFun := (lpPair · v)
      map_add' := fun u w => by
        apply Lp.ext
        have h := (Lp.coeFn_add u w).comp_tendsto (joinedFieldCoord_qmp n m).tendsto_ae
        filter_upwards [lpPair_ae (u + w) v, lpPair_ae u v, lpPair_ae w v,
          Lp.coeFn_add (lpPair u v) (lpPair w v), h] with x h₁ h₂ h₃ h₄ h₅
        simp only [Function.comp_apply, Pi.add_apply] at h₄ h₅
        rw [h₁, h₄, h₂, h₃, h₅, add_mul]
      map_smul' := fun z u => by
        apply Lp.ext
        have h := (Lp.coeFn_smul z u).comp_tendsto (joinedFieldCoord_qmp n m).tendsto_ae
        filter_upwards [lpPair_ae (z • u) v, lpPair_ae u v,
          Lp.coeFn_smul z (lpPair u v), h] with x h₁ h₂ h₃ h₄
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₃ h₄
        rw [h₁, RingHom.id_apply, h₃, h₂, h₄, mul_assoc] }
    ‖v‖ (fun u => (lpPair_norm u v).trans (mul_comm _ _) |>.le)

private theorem gaussian_unjoin (x : Coord (n + m)) :
    gaussian 1 x = gaussian 1 (joinedFieldCoord x) * gaussian 1 (joinedMemoryCoord x) := by
  have h : ‖x‖ ^ 2 = ‖joinedFieldCoord x‖ ^ 2 + ‖joinedMemoryCoord x‖ ^ 2 := by
    rw [← (unjoinIso n m).norm_map x, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [gaussian, gaussian, gaussian, h, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private def vacScale (n m : ℕ) : ℂ := vacConst (n + m) / (vacConst n * vacConst m)

private theorem vacScale_lpPair (n m : ℕ) :
    vacScale n m • lpPair (coordinateVacuum n) (coordinateVacuum m) =
      coordinateVacuum (n + m) := by
  apply Lp.ext
  let g : Osc n := coordinateVacuum n
  let k : Osc m := coordinateVacuum m
  have hL := (coordinateVacuum_ae n).comp_tendsto (joinedFieldCoord_qmp n m).tendsto_ae
  have hR := (coordinateVacuum_ae m).comp_tendsto (joinedMemoryCoord_qmp n m).tendsto_ae
  filter_upwards [Lp.coeFn_smul (vacScale n m) (lpPair g k), lpPair_ae g k,
    coordinateVacuum_ae (n + m), hL, hR] with x h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₄ h₅
  change (vacScale n m • lpPair g k) x = (show Osc (n + m) from coordinateVacuum (n + m)) x
  rw [h₁, h₂, h₃, h₄, h₅, gaussian_unjoin, vacScale]
  field_simp [vacConst_ne]

private theorem lpPair_weyl (u : Osc n) (v : Osc m) (q p : Coord n) (r s : Coord m) :
    lpPair (weylCoord 1 q p u) (weylCoord 1 r s v) =
      weylCoord 1 (joinCoord q r) (joinCoord p s) (lpPair u v) := by
  apply Lp.ext
  have hL := EventuallyEq.comp_tendsto (weylCoord_apply 1 q p u)
    (joinedFieldCoord_qmp n m).tendsto_ae
  have hR := EventuallyEq.comp_tendsto (weylCoord_apply 1 r s v)
    (joinedMemoryCoord_qmp n m).tendsto_ae
  have hS := (lpPair_ae u v).comp_tendsto
    (measurePreserving_sub_right volume (joinCoord q r)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [lpPair_ae (weylCoord 1 q p u) (weylCoord 1 r s v),
    weylCoord_apply 1 (joinCoord q r) (joinCoord p s) (lpPair u v), hL, hR, hS]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply, div_one] at h₂ h₃ h₄ h₅
  have hq : joinedFieldCoord (x - joinCoord q r) = joinedFieldCoord x - q := by
    apply PiLp.ext
    intro i
    exact congrArg (x (Fin.castAdd m i) - ·) (joinCoord_left q r i)
  have hr : joinedMemoryCoord (x - joinCoord q r) = joinedMemoryCoord x - r := by
    apply PiLp.ext
    intro i
    exact congrArg (x (Fin.natAdd n i) - ·) (joinCoord_right q r i)
  have hp : ⟪joinCoord p s, x - (2 : ℝ)⁻¹ • joinCoord q r⟫_ℝ =
      ⟪p, joinedFieldCoord x - (2 : ℝ)⁻¹ • q⟫_ℝ +
        ⟪s, joinedMemoryCoord x - (2 : ℝ)⁻¹ • r⟫_ℝ := by
    have he : x - (2 : ℝ)⁻¹ • joinCoord q r =
        joinCoord (joinedFieldCoord x - (2 : ℝ)⁻¹ • q)
          (joinedMemoryCoord x - (2 : ℝ)⁻¹ • r) := by
      apply PiLp.ext
      rw [Fin.forall_fin_add]
      constructor
      · intro i
        rw [joinCoord_left, PiLp.sub_apply, PiLp.smul_apply, joinCoord_left]
        rfl
      · intro i
        rw [joinCoord_right, PiLp.sub_apply, PiLp.smul_apply, joinCoord_right]
        rfl
    rw [he, joinCoord_inner]
  rw [h₁, h₂, h₃, h₄, h₅, hq, hr, hp, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

variable (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
variable (hV : J.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n + m))
variable (hW : ∀ (q p : Coord n) (r s : Coord m),
  J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
    J.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
      unitaryOp (H := oscillatorSpace (n + m)) (weylCoord 1 (joinCoord q r) (joinCoord p s)))

include hV hW in
private theorem pair_eq_vacScale_lpPair (u : Osc n) (v : Osc m) :
    J.pair u v = vacScale n m • lpPair u v := by
  let g : Osc n := coordinateVacuum n
  let k : Osc m := coordinateVacuum m
  have hcoh (a : PhaseSpace n) (b : PhaseSpace m) :
      J.pair (weylCoord 1 a.fst a.snd g) (weylCoord 1 b.fst b.snd k) =
        vacScale n m • lpPair (weylCoord 1 a.fst a.snd g) (weylCoord 1 b.fst b.snd k) := by
    have hh := DFunLike.congr_fun (hW a.fst a.snd b.fst b.snd) (J.pair g k)
    rw [mul_apply_eq_comp, J.second, J.first] at hh
    change J.pair (weylCoord 1 a.fst a.snd g) (weylCoord 1 b.fst b.snd k) =
      weylCoord 1 (joinCoord a.fst b.fst) (joinCoord a.snd b.snd) (J.pair g k) at hh
    rw [show J.pair g k = coordinateVacuum (n + m) from hV, ← vacScale_lpPair n m, map_smul] at hh
    exact hh.trans (congrArg (vacScale n m • ·) (lpPair_weyl g k a.fst a.snd b.fst b.snd).symm)
  have hfield (b : PhaseSpace m) : J.pair u (weylCoord 1 b.fst b.snd k) =
      vacScale n m • lpPair u (weylCoord 1 b.fst b.snd k) := by
    let w : Osc m := weylCoord 1 b.fst b.snd k
    let L : Osc n →L[ℂ] Osc (n + m) := pairWith J w
    let M : Osc n →L[ℂ] Osc (n + m) := vacScale n m • lpPairWithMemory w
    suffices he : L = M by exact DFunLike.congr_fun he u
    exact onTotal (coordinateVacuum_spec n).2 (fun a => hcoh a b)
  let L : Osc m →L[ℂ] Osc (n + m) := pairWith (Records.swapLegs J) u
  let M : Osc m →L[ℂ] Osc (n + m) := vacScale n m • lpPairWithField u
  suffices he : L = M by exact DFunLike.congr_fun he v
  exact onTotal (coordinateVacuum_spec m).2 hfield

private theorem multiplier_lpPair (B : CoordinateCubic n) (t : ℝ) (u : Osc n) (v : Osc m) :
    coordinateCubicMultiplier (padCoordinateCubic m B) t (lpPair u v) =
      lpPair (coordinateCubicMultiplier B t u) v := by
  apply Lp.ext
  have h := EventuallyEq.comp_tendsto (coordinateCubicMultiplier_apply_ae B t u)
    (joinedFieldCoord_qmp n m).tendsto_ae
  filter_upwards [coordinateCubicMultiplier_apply_ae (padCoordinateCubic m B) t (lpPair u v),
    lpPair_ae u v, lpPair_ae (coordinateCubicMultiplier B t u) v, h] with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, h₂, h₃, h₄, padCoordinateCubic_phaseAt, mul_assoc]

include hV hW in
/-- In the selected split, the joined padded phase is the original phase
amplified on the field factor. This is an equality of bounded operators on
the full joined Lebesgue L² space. -/
theorem padCoordinateCubic_leftAmplification (B : CoordinateCubic n) (t : ℝ) :
    J.left.pull (unitaryOp (H := oscillatorSpace n) (coordinateCubicMultiplier B t)) =
      unitaryOp (H := oscillatorSpace (n + m))
        (coordinateCubicMultiplier (padCoordinateCubic m B) t) := by
  apply onTotal (pairTotal J)
  rintro ⟨u, v⟩
  rw [J.first]
  change J.pair (coordinateCubicMultiplier B t u) v =
    coordinateCubicMultiplier (padCoordinateCubic m B) t (J.pair u v)
  let P := coordinateCubicMultiplier B t
  let Q := coordinateCubicMultiplier (padCoordinateCubic m B) t
  calc
    (show Osc (n + m) from J.pair (P u) v) = vacScale n m • lpPair (P u) v :=
      pair_eq_vacScale_lpPair J hV hW (P u) v
    _ = vacScale n m • Q (lpPair u v) :=
      congrArg (vacScale n m • ·) (multiplier_lpPair B t u v).symm
    _ = Q (vacScale n m • lpPair u v) := (map_smul Q _ _).symm
    _ = Q (J.pair u v) := congrArg Q (pair_eq_vacScale_lpPair J hV hW u v).symm

end QG.Scalar.Laboratory
