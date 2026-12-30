import QG.Scalar.Scattering.SoftLimits.Packets.SoftReference
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! A centered transverse numerator bounds the difference of nominal soft currents uniformly in the boost. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (transverse inner_transverse project_rank_one)

private theorem transverse_norm_sq (l x : Space3) (hl : ‖l‖ = 1) :
    ‖transverse l x‖ ^ 2 = ‖x‖ ^ 2 - ⟪l, x⟫_ℝ ^ 2 := by
  rw [transverse, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    real_inner_comm x l, hl]
  simp only [one_pow, div_one, mul_one, sq_abs]
  ring

private theorem transverse_add (l x y : Space3) :
    transverse l (x + y) = transverse l x + transverse l y := by
  simp only [transverse, inner_add_right, add_div, add_smul]
  abel

private def screenEntry (l y : Space3) (i j : Axis) : ℝ :=
  y i * y j - ‖y‖^2 / 2 * Project l i j

private theorem abs_project_entry_le_one (l : Space3) (hl : ‖l‖ = 1) (i j : Axis) :
    |Project l i j| ≤ 1 := by
  have hi : |l i| ≤ 1 := by simpa only [Real.norm_eq_abs, hl] using PiLp.norm_apply_le l i
  have hj : |l j| ≤ 1 := by simpa only [Real.norm_eq_abs, hl] using PiLp.norm_apply_le l j
  unfold Project kr
  simp only [Matrix.of_apply, hl, one_pow, div_one]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hi
    rw [sq_abs] at hs
    rw [abs_le]
    constructor <;> nlinarith
  · rw [ite_eq_right h, zero_sub, abs_neg, abs_mul]
    exact (mul_le_mul hi hj (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem abs_screenEntry_le (l y : Space3) (hl : ‖l‖ = 1) (i j : Axis) :
    |screenEntry l y i j| ≤ 2 * ‖y‖^2 := by
  have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hj : |y j| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  unfold screenEntry
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y‖^2 / 2)]
  have h₁ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg y)
  have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ ‖y‖^2 / 2)
    (abs_project_entry_le_one l hl i j)
  nlinarith [sq_nonneg ‖y‖]

private def softGap (l : Space3) (p : Four) : ℝ := p.1 - ⟪p.2, l⟫_ℝ

private theorem softGap_nonneg (l : Space3) (hl : ‖l‖ = 1) (p : Four) (hp : p.1 = ‖p.2‖) :
    0 ≤ softGap l p := by
  simpa only [softGap, sub_nonneg, hl, mul_one, hp] using real_inner_le_norm p.2 l

private theorem transverse_norm_sq_null (l : Space3) (hl : ‖l‖ = 1)
    (p : Four) (hp : p.1 = ‖p.2‖) :
    ‖transverse l p.2‖^2 = softGap l p * (p.1 + ⟪p.2, l⟫_ℝ) := by
  rw [transverse_norm_sq l p.2 hl, ← hp, softGap, real_inner_comm l p.2]
  ring

private theorem centered_trace_le (l : Space3) (hl : ‖l‖ = 1)
    (p : Four) (hp : p.1 = ‖p.2‖) (z : Space3) :
    ‖transverse l p.2 - softGap l p • z‖^2 / softGap l p ≤
      p.1 + ⟪p.2, l⟫_ℝ - 2 * ⟪transverse l p.2, z⟫_ℝ + softGap l p * ‖z‖^2 := by
  let a := softGap l p
  let y := transverse l p.2
  have ha := softGap_nonneg l hl p hp
  change 0 ≤ a at ha
  change ‖y - a • z‖^2 / a ≤ p.1 + ⟪p.2, l⟫_ℝ - 2 * ⟪y,z⟫_ℝ + a * ‖z‖^2
  have hy : ‖y‖^2 = a * (p.1 + ⟪p.2, l⟫_ℝ) := transverse_norm_sq_null l hl p hp
  by_cases h : a = 0
  · have hy₀ : y = 0 := by
      have hn : ‖y‖ = 0 := by rw [h, zero_mul] at hy; exact sq_eq_zero_iff.mp hy
      exact norm_eq_zero.mp hn
    rw [h, hy₀, div_zero, inner_zero_left, mul_zero, sub_zero, zero_mul, add_zero]
    have hb := neg_le_of_abs_le (abs_real_inner_le_norm p.2 l)
    rw [hl, mul_one, ← hp] at hb
    linarith
  · have ha' := lt_of_le_of_ne ha (Ne.symm h)
    rw [div_le_iff₀ ha', norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, mul_pow, hy]
    ring_nf
    exact le_rfl

private theorem soft_entry_center (l : Space3) (hl : ‖l‖ = 1) (p : Four)
    (hp : p.1 = ‖p.2‖) (z : Space3) (i j : Axis) :
    Tsoft p l i j =
      screenEntry l (transverse l p.2 - softGap l p • z) i j / softGap l p +
      (transverse l p.2 i * z j + z i * transverse l p.2 j -
        ⟪transverse l p.2,z⟫_ℝ * Project l i j) -
      softGap l p * screenEntry l z i j := by
  let a := softGap l p
  let y := transverse l p.2
  have hl₀ : l ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; norm_num)
  unfold Tsoft
  rw [Matrix.smul_apply, project_rank_one l p.2 hl₀ i j]
  change a⁻¹ * screenEntry l y i j = _
  change _ = screenEntry l (y - a • z) i j / a + (y i * z j + z i * y j -
    ⟪y,z⟫_ℝ * Project l i j) - a * screenEntry l z i j
  by_cases h : a = 0
  · have hy : ‖y‖^2 = a * (p.1 + ⟪p.2, l⟫_ℝ) := transverse_norm_sq_null l hl p hp
    have hy₀ : y = 0 := by
      have hn : ‖y‖ = 0 := by rw [h, zero_mul] at hy; exact sq_eq_zero_iff.mp hy
      exact norm_eq_zero.mp hn
    simp [h, hy₀]
  · have ha : 0 ≤ a := softGap_nonneg l hl p hp
    unfold screenEntry
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h]
    ring

private theorem centered_trace_pair (P p q : Four) (hP : ‖P.2‖ < P.1)
    (hp : p.1 = ‖p.2‖) (hq : q.1 = ‖q.2‖) (hs : p + q = P)
    (l : Space3) (hl : ‖l‖ = 1) :
    let a := softGap l P
    let z := a⁻¹ • transverse l P.2
    ‖transverse l p.2 - softGap l p • z‖^2 / softGap l p +
      ‖transverse l q.2 - softGap l q • z‖^2 / softGap l q ≤ (invariantMass P)^2 / a := by
  intro a z
  have hpd : p.1 + q.1 = P.1 := congrArg Prod.fst hs
  have hps : p.2 + q.2 = P.2 := congrArg Prod.snd hs
  have ha : 0 < a := by
    have hh := real_inner_le_norm P.2 l
    rw [hl, mul_one] at hh
    exact sub_pos.mpr (hh.trans_lt hP)
  have hasum : softGap l p + softGap l q = a := by
    dsimp [a, softGap]
    rw [← hpd, ← hps, inner_add_left]
    ring
  have htsum : transverse l p.2 + transverse l q.2 = transverse l P.2 := by
    rw [← transverse_add, hps]
  refine (add_le_add (centered_trace_le l hl p hp z) (centered_trace_le l hl q hq z)).trans ?_
  have hid : p.1 + ⟪p.2,l⟫_ℝ - 2 * ⟪transverse l p.2,z⟫_ℝ + softGap l p * ‖z‖^2 +
      (q.1 + ⟪q.2,l⟫_ℝ - 2 * ⟪transverse l q.2,z⟫_ℝ + softGap l q * ‖z‖^2) =
        P.1 + ⟪P.2,l⟫_ℝ - 2 * ⟪transverse l P.2,z⟫_ℝ + a * ‖z‖^2 := by
    rw [← htsum, inner_add_left, ← hpd, ← hps, inner_add_left, ← hasum]
    ring
  rw [hid]
  apply le_of_eq
  unfold z
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ha.le), mul_pow]
  have ht := transverse_norm_sq l P.2 hl
  rw [invariantMass_sq_of_future P hP]
  have ha' : a = P.1 - ⟪P.2,l⟫_ℝ := rfl
  rw [ht, real_inner_comm l P.2]
  field_simp [ha.ne']
  rw [ha', real_inner_comm l P.2]
  ring

private def centeredScreen (l z : Space3) (p : Four) (i j : Axis) : ℝ :=
  screenEntry l (transverse l p.2 - softGap l p • z) i j / softGap l p

private theorem abs_centered_pair_le (P p q : Four) (hP : ‖P.2‖ < P.1)
    (hp : p.1 = ‖p.2‖) (hq : q.1 = ‖q.2‖) (hs : p + q = P)
    (l : Space3) (hl : ‖l‖ = 1) (i j : Axis) :
    let a := softGap l P
    let z := a⁻¹ • transverse l P.2
    |centeredScreen l z p i j + centeredScreen l z q i j| ≤ 2 * ((invariantMass P)^2 / a) := by
  intro a z
  have hb (r : Four) (hr : r.1 = ‖r.2‖) :
      |centeredScreen l z r i j| ≤
        2 * (‖transverse l r.2 - softGap l r • z‖^2 / softGap l r) := by
    unfold centeredScreen
    rw [abs_div, abs_of_nonneg (softGap_nonneg l hl r hr), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (abs_screenEntry_le l _ hl i j)
      (softGap_nonneg l hl r hr)
  refine (abs_add_le _ _).trans ((add_le_add (hb p hp) (hb q hq)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (centered_trace_pair P p q hP hp hq hs l hl) (by norm_num)

private theorem soft_pair_center (P p q : Four)
    (hp : p.1 = ‖p.2‖) (hq : q.1 = ‖q.2‖) (hs : p + q = P)
    (l z : Space3) (hl : ‖l‖ = 1) (i j : Axis) :
    Tsoft p l i j + Tsoft q l i j =
      centeredScreen l z p i j + centeredScreen l z q i j +
      (transverse l P.2 i * z j + z i * transverse l P.2 j -
        ⟪transverse l P.2,z⟫_ℝ * Project l i j) -
      softGap l P * screenEntry l z i j := by
  have hpd : p.1 + q.1 = P.1 := congrArg Prod.fst hs
  have hps : p.2 + q.2 = P.2 := congrArg Prod.snd hs
  have htsum : transverse l p.2 + transverse l q.2 = transverse l P.2 := by
    rw [← transverse_add, hps]
  have hasum : softGap l P = softGap l p + softGap l q := by
    unfold softGap
    rw [← hpd, ← hps, inner_add_left]
    ring
  rw [soft_entry_center l hl p hp z i j, soft_entry_center l hl q hq z i j,
    ← htsum, inner_add_left, hasum]
  simp only [PiLp.add_apply, centeredScreen]
  ring

private theorem nominal_pair_total (P : Four) (hP : ‖P.2‖ < P.1)
    (n : Space3) (hn : ‖n‖ = 1) :
    let p := fun i => boostTo P (nullVec (opposite (invariantMass P) n i))
    p 0 + p 1 = P := by
  intro p
  let u : Angle := ⟨n, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hP' := total_boostedRestPair P hP u
  simp only [total, Fin.sum_univ_two] at hP'
  have he (i : Fin 2) : nullVec (boostedRestPair P u i) = p i := by
    apply Prod.ext
    · change ‖(p i).2‖ = (p i).1
      exact (boostTo_null_energy P hP _).symm
    · rfl
  rwa [he 0, he 1] at hP'

/-- The boost-dependent terms cancel when the two nominal null pairs carry
the same common total. The resulting bound includes the collinear values
with totalized division. -/
theorem abs_softSum_difference_le (c : Constants) (P : Four) (hP : ‖P.2‖ < P.1)
    (n n' l : Space3) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hl : ‖l‖ = 1) (i j : Axis) :
    |(softSum c P n l - softSum c P n' l) i j| ≤
      (2 * c.vertex * (invariantMass P)^2) / (P.1 - ⟪P.2,l⟫_ℝ) := by
  let p (i : Fin 2) := boostTo P (nullVec (opposite (invariantMass P) n i))
  let q (i : Fin 2) := boostTo P (nullVec (opposite (invariantMass P) n' i))
  let a := softGap l P
  let z := a⁻¹ • transverse l P.2
  have hp (i : Fin 2) : (p i).1 = ‖(p i).2‖ := boostTo_null_energy P hP _
  have hq (i : Fin 2) : (q i).1 = ‖(q i).2‖ := boostTo_null_energy P hP _
  have hps : p 0 + p 1 = P := nominal_pair_total P hP n hn
  have hqs : q 0 + q 1 = P := nominal_pair_total P hP n' hn'
  have he : Tsoft (p 0) l i j + Tsoft (p 1) l i j -
      (Tsoft (q 0) l i j + Tsoft (q 1) l i j) =
        (centeredScreen l z (p 0) i j + centeredScreen l z (p 1) i j) -
        (centeredScreen l z (q 0) i j + centeredScreen l z (q 1) i j) := by
    rw [soft_pair_center P _ _ (hp 0) (hp 1) hps l z hl i j,
      soft_pair_center P _ _ (hq 0) (hq 1) hqs l z hl i j]
    ring
  have hw : 0 ≤ c.vertex / 2 := div_nonneg (vertex_pos c).le (by norm_num)
  simp only [softSum, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  change |c.vertex / 2 * (Tsoft (p 0) l i j + Tsoft (p 1) l i j) -
    c.vertex / 2 * (Tsoft (q 0) l i j + Tsoft (q 1) l i j)| ≤ _
  rw [← mul_sub, he, abs_mul, abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (abs_centered_pair_le P _ _ hP (hp 0) (hp 1) hps l hl i j)
    (abs_centered_pair_le P _ _ hP (hq 0) (hq 1) hqs l hl i j))) hw).trans_eq ?_
  change c.vertex / 2 * (2 * ((invariantMass P)^2 / a) + 2 * ((invariantMass P)^2 / a)) =
    2 * c.vertex * (invariantMass P)^2 / a
  ring

private theorem boost_future (P Q : Four) (hP : ‖P.2‖ < P.1) (hQ : ‖Q.2‖ < Q.1) :
    ‖(boostTo P Q).2‖ < (boostTo P Q).1 := by
  have hP₀ := (norm_nonneg _).trans_lt hP
  have hQ₀ := (norm_nonneg _).trans_lt hQ
  have hm := invariantMass_pos_of_future P hP
  have hE : 0 < (boostTo P Q).1 := by
    change 0 < (P.1 * Q.1 + ⟪P.2,Q.2⟫_ℝ) / invariantMass P
    apply div_pos _ hm
    have hb := neg_le_of_abs_le (abs_real_inner_le_norm P.2 Q.2)
    have hh := mul_lt_mul_of_pos_left hQ hP₀
    have hh' := mul_le_mul_of_nonneg_right hP.le (norm_nonneg Q.2)
    linarith
  have hs := boostTo_preserves_square P hP Q
  rw [minkowski, minkowski, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
  have hz : 0 < Q.1 ^ 2 - ‖Q.2‖ ^ 2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hQ₀.le).mpr hQ)
  apply (sq_lt_sq₀ (norm_nonneg _) hE.le).mp
  nlinarith only [hs, hz]

private theorem boost_null_nonzero (P : Four) (hP : ‖P.2‖ < P.1)
    (k : Space3) (hk : k ≠ 0) : (boostTo P (nullVec k)).2 ≠ 0 := by
  have hm := invariantMass_pos_of_future P hP
  have hE : 0 < (boostTo P (nullVec k)).1 := by
    change 0 < (P.1 * ‖k‖ + ⟪P.2,k⟫_ℝ) / invariantMass P
    apply div_pos _ hm
    have hb := neg_le_of_abs_le (abs_real_inner_le_norm P.2 k)
    have hh := mul_lt_mul_of_pos_right hP (norm_pos_iff.mpr hk)
    linarith
  rw [boostTo_null_energy P hP k] at hE
  exact norm_pos_iff.mp hE

private theorem nullVec_boost_null (P : Four) (hP : ‖P.2‖ < P.1) (k : Space3) :
    nullVec (boostTo P (nullVec k)).2 = boostTo P (nullVec k) := by
  apply Prod.ext
  · exact (boostTo_null_energy P hP k).symm
  · rfl

private theorem first_of_timelike_pair_nonzero (p : Shell 2)
    (hp : ‖(total p).2‖ < (total p).1) : p 0 ≠ 0 := by
  intro h
  simp only [total, Fin.sum_univ_two, h, nullVec, norm_zero, Prod.mk_add_mk,
    zero_add] at hp
  exact (lt_irrefl _) hp

private theorem norm_unitDirection_eq_one {k : Space3} (hk : k ≠ 0) :
    ‖unitDirection k‖ = 1 := by
  rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

private theorem softRest_identity (P : Four) (k : Space3) :
    -minkowski P (nullVec k) =
      ‖k‖ * (P.1 - ⟪P.2, unitDirection k⟫_ℝ) := by
  by_cases hk : k = 0
  · simp [hk, minkowski, nullVec]
  · unfold minkowski unitDirection nullVec
    dsimp only
    rw [real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hk]
    ring

/-- Entrywise reference-mark estimate in rest soft energy, uniform in every
future timelike boost. The outgoing hard pair is required to be timelike. -/
theorem abs_originalMark_le_restEnergy (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis)
    (hp : ‖(total p).2‖ < (total p).1) (hk : q a ≠ 0) (hq : q (a+1) ≠ 0)
    (hB : ‖(total p - nullVec (q a)).2‖ < (total p - nullVec (q a)).1) :
    let P := total p
    let m := invariantMass P
    let t := m / c.mass
    let ε := -minkowski P (nullVec (q a)) / m
    |originalMark A c p q a i j| ≤
      |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
        (2 * c.vertex * m) / ε * |A.ratio t (ε / m)| / Real.sqrt 3 := by
  intro P m t ε
  let k := q a
  let l := unitDirection k
  let n := unitDirection (rest P (nullVec (p 0))).2
  let B := rest P (P - nullVec k)
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  let b := ⟪n, n'⟫_ℝ
  let d := ((1-b)/2) * (1 - (1-b)/2)
  let ell := 1 + |Real.log t|
  let diff := softSum c P n l - softSum c P n' l
  let P' : Four := (P.1, -P.2)
  let B' : Four := (B.1, -B.2)
  have hP' : ‖P'.2‖ < P'.1 := by simpa only [P', norm_neg] using hp
  have hBt : ‖B.2‖ < B.1 := boost_future P' (P - nullVec k) hP' hB
  have hB' : ‖B'.2‖ < B'.1 := by simpa only [B', norm_neg] using hBt
  have hl : ‖l‖ = 1 := norm_unitDirection_eq_one hk
  have hn : ‖n‖ = 1 := norm_unitDirection_eq_one
    (boost_null_nonzero P' hP' _ (first_of_timelike_pair_nonzero p hp))
  have hn' : ‖n'‖ = 1 := by
    apply norm_unitDirection_eq_one
    change (boostTo B' (boostTo P' (nullVec (q (a+1))))).2 ≠ 0
    rw [← nullVec_boost_null P' hP' (q (a+1))]
    exact boost_null_nonzero B' hB' _ (boost_null_nonzero P' hP' _ hq)
  have hd : |diff i j| ≤ 2 * c.vertex * m^2 / (P.1 - ⟪P.2,l⟫_ℝ) :=
    abs_softSum_difference_le c P hp n n' l hn hn' hl i j
  have hangular := reference_angular_factor_le A (c.vertex * m) b ell
    (le_add_of_nonneg_right (abs_nonneg (Real.log t)))
  have hm : 0 < m := invariantMass_pos_of_future P hp
  have hε : ε = ‖k‖ * (P.1 - ⟪P.2,l⟫_ℝ) / m := by
    unfold ε l
    rw [softRest_identity]
  have hρ : -minkowski P (nullVec k) / m^2 = ε / m := by
    unfold ε
    rw [div_div, pow_two]
  change |A.ceiling t * A.χ ((1 - b^2) * ell) *
    ((c.vertex * m)^2 / 8 * (d⁻¹ - 2 + d)) * diff i j /
      ‖k‖ * A.ratio t (-minkowski P (nullVec k) / m^2) / Real.sqrt 3| ≤ _
  rw [hρ, mul_assoc (A.ceiling t), abs_div, abs_mul, abs_div, abs_mul,
    abs_mul (A.ceiling t), abs_of_nonneg (norm_nonneg k), abs_of_nonneg (Real.sqrt_nonneg 3)]
  dsimp only at hangular
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hangular (abs_nonneg (A.ceiling t))) hd
          (abs_nonneg (diff i j))
          (mul_nonneg (abs_nonneg (A.ceiling t)) (by positivity))) (norm_nonneg k))
      (abs_nonneg (A.ratio t (ε / m)))) (Real.sqrt_nonneg 3)
  refine hh.trans_eq ?_
  rw [hε]
  have hGap : 0 < P.1 - ⟪P.2,l⟫_ℝ := by
    have hh' := real_inner_le_norm P.2 l
    rw [hl, mul_one] at hh'
    exact sub_pos.mpr (hh'.trans_lt hp)
  field_simp [hm.ne', hGap.ne', norm_ne_zero_iff.mpr hk]
  ring

end QG.Scalar.Scattering
