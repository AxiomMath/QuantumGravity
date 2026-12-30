import QG.Canonical.BlackHoles.PolygonView
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The normalized 41-coordinate section of the ordered sixteen-leg
polygon, before the carrier's scalar energy equation is imposed. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonGauge

open QG.Canonical.PolygonView

private def vec (x y z : ℝ) : Space3 := WithLp.toLp 2 ![x, y, z]

private theorem vec_coord (x y z : ℝ) (i : Fin 3) :
    vec x y z i = ![x, y, z] i := rfl

private theorem vec_eta (v : Space3) : vec (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

private theorem vec_first_ne : vec 1 0 0 ≠ 0 := by
  intro h
  have he := congrArg (fun v : Space3 => v 0) h
  norm_num [vec_coord] at he

/-- The coordinate slot for one entry of one of the thirteen free legs. -/
def freeIndex (j : Fin 13) (k : Fin 3) : Fin 41 :=
  ⟨2 + 3 * j.val + k.val, by omega⟩

/-- The complete list of independent legs in the affine first-axis gauge. -/
def head (z : Shape41) : Fin 15 → Space3 :=
  Fin.cons (vec 1 0 0)
    (Fin.cons (vec (z 0) (z 1) 0) (fun j => WithLp.toLp 2 (fun k => z (freeIndex j k))))

/-- In the affine gauge the final leg is the negative sum of the other fifteen. -/
def raw (z : Shape41) : Order :=
  Fin.snoc (head z) (-∑ j, head z j)

theorem raw_zero (z : Shape41) : raw z 0 = vec 1 0 0 := Fin.snoc_castSucc _ _ 0

theorem raw_one (z : Shape41) : raw z 1 = vec (z 0) (z 1) 0 := Fin.snoc_castSucc _ _ 1

theorem raw_free (z : Shape41) (j : Fin 13) (k : Fin 3) :
    raw z j.succ.succ.castSucc k = z (freeIndex j k) := by
  rw [raw, Fin.snoc_castSucc]
  simp only [head, Fin.cons_succ]

theorem raw_last (z : Shape41) : raw z (Fin.last 15) = -∑ j, head z j :=
  Fin.snoc_last _ _

theorem raw_closed (z : Shape41) : ∑ j, raw z j = 0 := by
  rw [Fin.sum_univ_castSucc, raw_last]
  simp only [raw, Fin.snoc_castSucc, add_neg_cancel]

/-- Read the two free entries of the second leg and every entry of
the next thirteen legs. -/
def readRaw (y : Order) (i : Fin 41) : ℝ :=
  if h : i.val < 2 then y 1 ⟨i.val, by omega⟩
  else
    let j : Fin 13 := ⟨(i.val - 2) / 3, by omega⟩
    let k : Fin 3 := ⟨(i.val - 2) % 3, by omega⟩
    y j.succ.succ.castSucc k

theorem readRaw_zero (y : Order) : readRaw y 0 = y 1 0 := by
  simp [readRaw]

theorem readRaw_one (y : Order) : readRaw y 1 = y 1 1 := by
  simp [readRaw]

theorem readRaw_free (y : Order) (j : Fin 13) (k : Fin 3) :
    readRaw y (freeIndex j k) = y j.succ.succ.castSucc k := by
  unfold readRaw
  have hi : ¬ (freeIndex j k).val < 2 := by
    change ¬ 2 + 3 * j.val + k.val < 2
    omega
  rw [dite_eq_right hi]
  have hj : (⟨((freeIndex j k).val - 2) / 3, by unfold freeIndex; omega⟩ : Fin 13) = j := by
    apply Fin.ext
    change (2 + 3 * j.val + k.val - 2) / 3 = j.val
    omega
  have hk : (⟨((freeIndex j k).val - 2) % 3, by omega⟩ : Fin 3) = k := by
    apply Fin.ext
    change (2 + 3 * j.val + k.val - 2) % 3 = k.val
    omega
  rw [hj, hk]

theorem readRaw_raw (z : Shape41) : readRaw (raw z) = z := by
  funext i
  by_cases hi : i.val < 2
  · have he : i = 0 ∨ i = 1 := by
      by_cases hz : i.val = 0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    rcases he with rfl | rfl
    · rw [readRaw_zero, raw_one]; rfl
    · rw [readRaw_one, raw_one]; rfl
  · let j : Fin 13 := ⟨(i.val - 2) / 3, by omega⟩
    let k : Fin 3 := ⟨(i.val - 2) % 3, by omega⟩
    have h : freeIndex j k = i := by
      apply Fin.ext
      change 2 + 3 * ((i.val - 2) / 3) + (i.val - 2) % 3 = i.val
      omega
    rw [← h, readRaw_free, raw_free]

/-- Direct readback on the affine gauge, with the closing equation used
only at the final leg. -/
theorem raw_readRaw (y : Order) (h0 : y 0 = vec 1 0 0) (h1 : y 1 2 = 0)
    (hclosed : ∑ j, y j = 0) : raw (readRaw y) = y := by
  have hh (j : Fin 15) : raw (readRaw y) j.castSucc = y j.castSucc := by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) j
    · exact (raw_zero _).trans h0.symm
    · change raw (readRaw y) 1 = y 1
      rw [raw_one, readRaw_zero, readRaw_one, ← h1]
      exact vec_eta _
    · ext k
      rw [raw_free, readRaw_free]
  funext j
  refine Fin.lastCases ?_ hh j
  have h := raw_closed (readRaw y)
  rw [Fin.sum_univ_castSucc] at h hclosed
  simp_rw [hh] at h
  exact add_left_cancel (h.trans hclosed.symm)

theorem readRaw_smul (a : ℝ) (y : Order) : readRaw (a • y) = a • readRaw y := by
  funext i
  by_cases h : i.val < 2 <;> simp [readRaw, h, Pi.smul_apply]

/-- Perimeter in the affine gauge. -/
def perimeter (z : Shape41) : ℝ := ∑ j, ‖raw z j‖

theorem perimeter_pos (z : Shape41) : 0 < perimeter z := by
  have hfirst : raw z 0 ≠ 0 := by rw [raw_zero]; exact vec_first_ne
  unfold perimeter
  apply lt_of_lt_of_le (norm_pos_iff.mpr hfirst)
  exact Finset.single_le_sum (fun j _ => norm_nonneg (raw z j)) (Finset.mem_univ 0)

/-- The perimeter-one body shape on the original 41 coordinates. -/
def normalize (z : Shape41) : Order :=
  (perimeter z)⁻¹ • raw z

theorem normalize_closed (z : Shape41) : ∑ j, normalize z j = 0 := by
  simp only [normalize, Pi.smul_apply, ← Finset.smul_sum, raw_closed, smul_zero]

theorem normalize_perimeter (z : Shape41) : ∑ j, ‖normalize z j‖ = 1 := by
  simp only [normalize, Pi.smul_apply, norm_smul, ← Finset.mul_sum]
  change ‖(perimeter z)⁻¹‖ * perimeter z = 1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (perimeter_pos z).le),
    inv_mul_cancel₀ (perimeter_pos z).ne']

/-- Recover the original coordinates by dividing by the positive first
gauge coordinate of a perimeter-one body shape. -/
def inverse (y : Order) : Shape41 :=
  (y 0 0)⁻¹ • readRaw y

theorem inverse_normalize (z : Shape41) : inverse (normalize z) = z := by
  have hfirst : normalize z 0 0 = (perimeter z)⁻¹ := by
    simp [normalize, raw_zero, vec_coord, Pi.smul_apply]
  rw [inverse, hfirst, normalize, readRaw_smul, readRaw_raw, smul_smul, inv_inv,
    mul_inv_cancel₀ (perimeter_pos z).ne', one_smul]

private theorem scaled_first (y : Order) (h : bodyGauge false y) :
    ((y 0 0)⁻¹ • y) 0 = vec 1 0 0 := by
  change y 0 1 = 0 ∧ y 0 2 = 0 ∧ 0 < y 0 0 ∧ y 1 2 = 0 ∧ 0 < y 1 1 ∧ 0 < y 2 2 at h
  ext i
  fin_cases i <;>
    simp [vec_coord, Pi.smul_apply, h.1, h.2.1, inv_mul_cancel₀ h.2.2.1.ne']

theorem raw_inverse (y : Order) (h : bodyGauge false y) (hclosed : ∑ j, y j = 0) :
    raw (inverse y) = (y 0 0)⁻¹ • y := by
  rw [inverse, ← readRaw_smul]
  have hy : y 1 2 = 0 := h.2.2.2.1
  apply raw_readRaw _ (scaled_first y h)
  · change (y 0 0)⁻¹ * y 1 2 = 0
    rw [hy, mul_zero]
  · simp only [Pi.smul_apply, ← Finset.smul_sum, hclosed, smul_zero]

/-- The readback is also a right inverse on the canonical nonmirror
gauge with the two normalization equations. -/
theorem normalize_inverse (y : Order) (h : bodyGauge false y)
    (hclosed : ∑ j, y j = 0) (hunit : ∑ j, ‖y j‖ = 1) :
    normalize (inverse y) = y := by
  have hpos : 0 < y 0 0 := h.2.2.1
  let a := (y 0 0)⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  have hr : raw (inverse y) = a • y := raw_inverse y h hclosed
  have hp : perimeter (inverse y) = a := by
    simp only [perimeter, hr, Pi.smul_apply, norm_smul, ← Finset.mul_sum, hunit,
      mul_one, Real.norm_of_nonneg ha.le]
  rw [normalize, hp, hr, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

theorem contDiff_raw (n : ℕ) : ContDiff ℝ n raw := by
  have hhead (j : Fin 15) : ContDiff ℝ n (fun z => head z j) := by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) j
    · exact contDiff_const
    · apply (contDiff_piLp 2).2
      intro k
      fin_cases k
      · exact contDiff_apply ℝ ℝ 0
      · exact contDiff_apply ℝ ℝ 1
      · exact contDiff_const
    · exact (contDiff_piLp 2).2 (fun k => contDiff_apply ℝ ℝ (freeIndex j k))
  apply contDiff_pi.2
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [raw_last]
    exact (ContDiff.sum (fun j _ => hhead j)).neg
  · simp only [raw, Fin.snoc_castSucc]
    exact hhead k

private theorem contDiff_coord (n : ℕ) (j : Fin 16) (k : Fin 3) :
    ContDiff ℝ n (fun y : Order => y j k) :=
  (contDiff_piLp_apply (p := 2) (i := k)).comp (contDiff_apply ℝ Space3 j)

theorem contDiff_readRaw (n : ℕ) : ContDiff ℝ n readRaw := by
  apply contDiff_pi.2
  intro i
  by_cases h : i.val < 2
  · simp only [readRaw, dite_eq_left h]
    exact contDiff_coord n _ _
  · simp only [readRaw, dite_eq_right h]
    exact contDiff_coord n _ _

theorem contDiffAt_inverse (n : ℕ) {y : Order} (h : y 0 0 ≠ 0) :
    ContDiffAt ℝ n inverse y :=
  ((contDiff_coord n 0 0).contDiffAt.inv h).smul (contDiff_readRaw n).contDiffAt

theorem continuous_normalize : Continuous normalize := by
  have hraw := (contDiff_raw 0).continuous
  have hp : Continuous perimeter :=
    continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp hraw).norm)
  exact (continuous_iff_continuousAt.2 fun z => hp.continuousAt.inv₀
    (perimeter_pos z).ne').smul hraw

theorem contDiffAt_normalize (n : ℕ) {z : Shape41} (h : ∀ j, raw z j ≠ 0) :
    ContDiffAt ℝ n normalize z := by
  have hp : ContDiffAt ℝ n perimeter z := by
    apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_norm ℝ (h j)).comp z
      (contDiff_pi.1 (contDiff_raw n) j).contDiffAt
  exact (hp.inv (perimeter_pos z).ne').smul (contDiff_raw n).contDiffAt

private def centerHead (j : Fin 15) : Space3 :=
  if j.val = 1 then vec 0 2 0 else if j.val = 2 then vec 0 0 3 else vec (j.val + 1) 0 0

private def centerLegs : Order :=
  Fin.snoc centerHead (vec (-115) (-2) (-3))

private theorem centerLegs_closed : ∑ j, centerLegs j = 0 := by
  ext k
  let proj : Space3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
  change proj (∑ j, centerLegs j) = proj 0
  rw [map_sum, map_zero, Fin.sum_univ_castSucc]
  simp only [centerLegs, Fin.snoc_castSucc, Fin.snoc_last]
  change ∑ j, centerHead j k + vec (-115) (-2) (-3) k = 0
  fin_cases k <;> norm_num [Fin.sum_univ_succ, centerHead, vec_coord]

/-- Coordinates of the explicitly ordered polygon. Its first three
legs before normalization are the positive coordinate axes. -/
def center : Shape41 := readRaw centerLegs

private theorem raw_center : raw center = centerLegs := by
  apply raw_readRaw _ _ _ centerLegs_closed
  · change centerLegs (0 : Fin 15).castSucc = _
    simp [centerLegs, centerHead]
  · change centerLegs (1 : Fin 15).castSucc 2 = 0
    rw [centerLegs, Fin.snoc_castSucc]
    norm_num [centerHead, vec_coord]

private theorem norm_vec_sq (x y z : ℝ) : ‖vec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [vec_coord, Fin.sum_univ_three, add_assoc]

private theorem centerHead_length (j : Fin 15) : ‖centerHead j‖ = (j.val : ℝ) + 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold centerHead
  split_ifs with h1 h2
  · norm_num [h1, norm_vec_sq]
  · norm_num [h2, norm_vec_sq]
  · norm_num [norm_vec_sq]

private theorem centerLast_length : (16 : ℝ) ≤ ‖vec (-115) (-2) (-3)‖ := by
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  norm_num [norm_vec_sq]

theorem center_raw_lengths (j : Fin 16) : 1 ≤ ‖raw center j‖ := by
  rw [raw_center]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [centerLegs, Fin.snoc_last] using (show (1 : ℝ) ≤ 16 by norm_num).trans centerLast_length
  · simp only [centerLegs, Fin.snoc_castSucc, centerHead_length]
    have hk : 0 ≤ (k.val : ℝ) := by positivity
    linarith

theorem center_raw_gaps (j : Fin 15) : 1 ≤ ‖raw center j.succ‖ - ‖raw center j.castSucc‖ := by
  rw [raw_center]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [show (Fin.last 14).succ = Fin.last 15 from rfl]
    simp only [centerLegs, Fin.snoc_last, Fin.snoc_castSucc, centerHead_length]
    have h := centerLast_length
    change 1 ≤ ‖vec (-115) (-2) (-3)‖ - (14 + 1)
    linarith
  · rw [show k.castSucc.succ = k.succ.castSucc from rfl]
    simp only [centerLegs, Fin.snoc_castSucc, centerHead_length, Fin.val_succ,
      Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith

theorem center_raw_ordered : StrictMono (fun j => ‖raw center j‖) :=
  Fin.strictMono_iff_lt_succ.2 fun j => sub_pos.mp (lt_of_lt_of_le zero_lt_one (center_raw_gaps j))

theorem center_raw_gauge : bodyGauge false (raw center) := by
  rw [raw_center]
  norm_num [bodyGauge, centerLegs, Fin.snoc, centerHead, vec_coord]

/-- The adjacent length difference in the prescribed order. -/
def legGap (y : Order) (j : Fin 15) : ℝ := ‖y j.succ‖ - ‖y j.castSucc‖

/-- The diagonal of the first three legs in the triangular body gauge. -/
def gaugeAxis (y : Order) (i : Fin 3) : ℝ := y (i.castAdd 13) i

theorem center_raw_axes (i : Fin 3) : 1 ≤ gaugeAxis (raw center) i := by
  rw [raw_center]
  fin_cases i <;> norm_num [gaugeAxis, centerLegs, Fin.snoc, centerHead, vec_coord]

theorem normalize_norm (z : Shape41) (j : Fin 16) :
    ‖normalize z j‖ = (perimeter z)⁻¹ * ‖raw z j‖ := by
  rw [normalize, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (perimeter_pos z).le)]

theorem normalize_gap (z : Shape41) (j : Fin 15) :
    legGap (normalize z) j = (perimeter z)⁻¹ * legGap (raw z) j := by
  simp only [legGap, normalize_norm, mul_sub]

theorem normalize_axis (z : Shape41) (i : Fin 3) :
    gaugeAxis (normalize z) i = (perimeter z)⁻¹ * gaugeAxis (raw z) i := rfl

theorem normalize_length_le_one (z : Shape41) (j : Fin 16) : ‖normalize z j‖ ≤ 1 := by
  rw [← normalize_perimeter z]
  exact Finset.single_le_sum (fun k _ => norm_nonneg (normalize z k)) (Finset.mem_univ j)

/-- Strict uniform lower bounds for the lengths, adjacent gaps, and gauge axes. -/
def HasMargins (δ : ℝ) (y : Order) : Prop :=
  (∀ j, δ < ‖y j‖) ∧ (∀ j, δ < legGap y j) ∧ ∀ i, δ < gaugeAxis y i

/-- All shape coordinates with the prescribed margins after normalization. -/
def marginPatch (δ : ℝ) : Set Shape41 := {z | HasMargins δ (normalize z)}

theorem marginPatch_open (δ : ℝ) : IsOpen (marginPatch δ) := by
  have hnorm (j : Fin 16) : Continuous (fun z => ‖normalize z j‖) :=
    ((continuous_apply j).comp continuous_normalize).norm
  have hgap (j : Fin 15) : Continuous (fun z => legGap (normalize z) j) :=
    (hnorm j.succ).sub (hnorm j.castSucc)
  have haxis (i : Fin 3) : Continuous (fun z => gaugeAxis (normalize z) i) :=
    ((contDiff_coord 0 (i.castAdd 13) i).continuous.comp continuous_normalize)
  have h (f : Shape41 → ℝ) (hf : Continuous f) : IsOpen {z | δ < f z} :=
    isOpen_lt continuous_const hf
  unfold marginPatch HasMargins
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun j => h _ (hnorm j)).inter
    ((isOpen_iInter_of_finite fun j => h _ (hgap j)).inter
      (isOpen_iInter_of_finite fun i => h _ (haxis i)))

/-- One explicit uniform margin, half the smallest normalized reference length. -/
def patchMargin : ℝ := (perimeter center)⁻¹ / 2

theorem patchMargin_pos : 0 < patchMargin :=
  half_pos (inv_pos.mpr (perimeter_pos center))

theorem center_mem_marginPatch : center ∈ marginPatch patchMargin := by
  have hp : 0 < (perimeter center)⁻¹ := inv_pos.mpr (perimeter_pos center)
  have h (x : ℝ) (hx : 1 ≤ x) : patchMargin < (perimeter center)⁻¹ * x := by
    apply lt_of_lt_of_le (half_lt_self hp)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx hp.le
  exact ⟨fun j => by rw [normalize_norm]; exact h _ (center_raw_lengths j),
    fun j => by rw [normalize_gap]; exact h _ (center_raw_gaps j),
    fun i => by rw [normalize_axis]; exact h _ (center_raw_axes i)⟩

theorem marginPatch_gauge {δ : ℝ} (hδ : 0 ≤ δ) {z : Shape41} (hz : z ∈ marginPatch δ) :
    bodyGauge false (normalize z) := by
  have h (i : Fin 3) : 0 < gaugeAxis (normalize z) i := hδ.trans_lt (hz.2.2 i)
  change normalize z 0 1 = 0 ∧ normalize z 0 2 = 0 ∧
    0 < normalize z 0 0 ∧ normalize z 1 2 = 0 ∧
    0 < normalize z 1 1 ∧ 0 < normalize z 2 2
  exact ⟨by simp [normalize, Pi.smul_apply, raw_zero, vec_coord],
    by simp [normalize, Pi.smul_apply, raw_zero, vec_coord], h 0,
    by simp [normalize, Pi.smul_apply, raw_one, vec_coord], h 1, h 2⟩

theorem marginPatch_ordered {δ : ℝ} (hδ : 0 ≤ δ) {z : Shape41} (hz : z ∈ marginPatch δ) :
    StrictMono (fun j => ‖normalize z j‖) :=
  Fin.strictMono_iff_lt_succ.2 fun j => sub_pos.mp (hδ.trans_lt (hz.2.1 j))

theorem marginPatch_contDiff (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContDiffOn ℝ n normalize (marginPatch δ) := by
  intro z hz
  apply (contDiffAt_normalize n fun j => ?_).contDiffWithinAt
  intro hzero
  have h : 0 < ‖normalize z j‖ := hδ.trans_lt (hz.1 j)
  rw [normalize_norm, hzero, norm_zero, mul_zero] at h
  exact (lt_irrefl _ h)

/-- Exact perimeter-one nonmirror gauge range with the same strict margins. -/
def gaugeRange (δ : ℝ) : Set Order :=
  {y | bodyGauge false y ∧ (∑ j, y j) = 0 ∧ (∑ j, ‖y j‖) = 1 ∧ HasMargins δ y}

theorem normalize_mapsTo (δ : ℝ) (hδ : 0 ≤ δ) :
    MapsTo normalize (marginPatch δ) (gaugeRange δ) :=
  fun _ hz => ⟨marginPatch_gauge hδ hz, normalize_closed _, normalize_perimeter _, hz⟩

theorem inverse_mapsTo (δ : ℝ) : MapsTo inverse (gaugeRange δ) (marginPatch δ) := by
  intro y hy
  change HasMargins δ (normalize (inverse y))
  rw [normalize_inverse y hy.1 hy.2.1 hy.2.2.1]
  exact hy.2.2.2

theorem normalize_bijOn (δ : ℝ) (hδ : 0 ≤ δ) :
    BijOn normalize (marginPatch δ) (gaugeRange δ) := by
  refine ⟨normalize_mapsTo δ hδ, ?_, ?_⟩
  · exact (Function.LeftInverse.injective inverse_normalize).injOn
  · intro y hy
    exact ⟨inverse y, inverse_mapsTo δ hy, normalize_inverse y hy.1 hy.2.1 hy.2.2.1⟩

theorem gaugeRange_inverse_contDiff (n : ℕ) (δ : ℝ) : ContDiffOn ℝ n inverse (gaugeRange δ) := by
  intro y hy
  have h : 0 < y 0 0 := hy.1.2.2.1
  exact (contDiffAt_inverse n h.ne').contDiffWithinAt

/-- A nonempty open coordinate patch with a common positive margin. -/
def patch : Set Shape41 := marginPatch patchMargin

theorem patch_open : IsOpen patch := marginPatch_open _

theorem patch_nonempty : patch.Nonempty := ⟨center, center_mem_marginPatch⟩

theorem patch_contDiff (n : ℕ) : ContDiffOn ℝ n normalize patch :=
  marginPatch_contDiff n patchMargin_pos.le

theorem patch_regular {z : Shape41} (hz : z ∈ patch) :
    bodyGauge false (normalize z) ∧ (∑ j, normalize z j) = 0 ∧
    (∑ j, ‖normalize z j‖) = 1 ∧ StrictMono (fun j => ‖normalize z j‖) ∧
    (∀ j, ‖normalize z j‖ ∈ Ioc patchMargin 1) ∧
    (∀ j, patchMargin < legGap (normalize z) j) ∧
    (∀ i, patchMargin < gaugeAxis (normalize z) i) :=
  ⟨marginPatch_gauge patchMargin_pos.le hz, normalize_closed z, normalize_perimeter z,
    marginPatch_ordered patchMargin_pos.le hz,
    fun j => ⟨hz.1 j, normalize_length_le_one z j⟩, hz.2.1, hz.2.2⟩

end QG.Scalar.Microscopic.PhysicalPolygonGauge
