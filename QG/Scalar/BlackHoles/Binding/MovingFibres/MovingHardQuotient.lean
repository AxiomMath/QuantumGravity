import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardMeasure
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-! Disjoint hard-shape bands and their common proper-rotation Haar law. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open scoped BigOperators Classical ENNReal Topology Matrix

namespace QG.Scalar.Binding.MovingHardQuotient

open MovingHardGeometry (patch)
open private RawCertificate rawShape totalLength rawShape_norm_bound normalized
  tilt tilt_sum tilt_total_pos tilt_continuous normalized_continuousAt normalized_tilt_zero
  normalized_sum normalized_total norm_first_increases splitBorder splitBorder_anti
  splitBorder_interval splitIntervals_disjoint isOpen_forall_finite isOpen_imp
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyShape
open private eightRaw nineRaw eightRaw_cert nineRaw_cert from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardGeometry

private def Nonparallel {n : ℕ} (y : Shell n) : Prop :=
  Pairwise fun i j => LinearIndependent ℝ ![y i, y j]

private theorem nonparallel_open (n : ℕ) : IsOpen {y : Shell n | Nonparallel y} := by
  apply isOpen_forall_finite
  intro i
  apply isOpen_forall_finite
  intro j
  apply isOpen_imp
  apply isOpen_setOfPred_linearIndependent.preimage
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_apply i
  · exact continuous_apply j

private theorem isometry_pair {u v : Space3} (g : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![g u, g v] := by
  have he : ![g u, g v] = g ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact h.map' g.toLinearEquiv.toLinearMap g.toLinearEquiv.ker

private theorem nonparallel_invariant {n : ℕ} (g : Space3 ≃ₗᵢ[ℝ] Space3)
    (e : Equiv.Perm (Fin n)) (y : Shell n) :
    Nonparallel (fun i => g (y (e i))) ↔ Nonparallel y := by
  constructor
  · intro h i j hij
    have hh := isometry_pair g.symm (h (e.symm.injective.ne hij))
    simpa only [Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply] using hh
  · intro h i j hij
    exact isometry_pair g (h (e.injective.ne hij))

private theorem smul_pair {u v : Space3} {s : ℝ} (hs : s ≠ 0)
    (h : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![s • u, s • v] := by
  have he : ![s • u, s • v] = fun i : Fin 2 => (Units.mk0 s hs) • ![u, v] i := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact h.units_smul (fun _ => Units.mk0 s hs)

private def minor {n : ℕ} (v : Fin n → Fin 3 → ℤ) (i j : Fin n) : ℤ :=
  v i 0 * v j 1 - v i 1 * v j 0

private theorem raw_nonparallel {n : ℕ} {v : Fin n → Fin 3 → ℤ}
    (h : Pairwise fun i j => minor v i j ≠ 0) : Nonparallel (rawShape v) := by
  intro i j hij
  have hdet : (v i 0 : ℝ) * (v j 1 : ℝ) - (v i 1 : ℝ) * (v j 0 : ℝ) ≠ 0 := by
    exact_mod_cast h hij
  have h0 : rawShape v i ≠ 0 := by
    intro hi
    have hzero (k : Fin 3) : (v i k : ℝ) = 0 := by
      simpa [rawShape] using congrArg (fun u : Space3 => u k) hi
    simp [hzero] at hdet
  rw [LinearIndependent.pair_iff' h0]
  intro t ht
  have hcoord (k : Fin 3) : t * (v i k : ℝ) = (v j k : ℝ) := by
    simpa [rawShape] using congrArg (fun u : Space3 => u k) ht
  exact hdet (by rw [← hcoord 1, ← hcoord 0]; ring)

private theorem normalized_nonparallel {n : ℕ} {y : Shell n}
    (hy : 0 < totalLength y) (h : Nonparallel y) : Nonparallel (normalized y) :=
  fun _ _ hij => smul_pair (inv_ne_zero hy.ne') (h hij)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem eight_minor : Pairwise fun i j => minor eightRaw i j ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem nine_minor : Pairwise fun i j => minor nineRaw i j ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | decide

private theorem raw_total_pos {n : ℕ} [NeZero n] {v : Fin n → Fin 3 → ℤ}
    (h : RawCertificate v) : 0 < totalLength (rawShape v) := by
  have hp := (rawShape_norm_bound h (0 : Fin n)).1
  have hl : ‖rawShape v 0‖ ≤ totalLength (rawShape v) :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)
  linarith

private theorem seed_exists {n : ℕ} (hn : n = 8 ∨ n = 9) :
    ∃ y : Shell n, y ∈ patch n ∧ Nonparallel y := by
  rcases hn with rfl | rfl
  · exact ⟨MovingHardGeometry.eight, MovingHardGeometry.eight_mem_patch,
      normalized_nonparallel (raw_total_pos eightRaw_cert) (raw_nonparallel eight_minor)⟩
  · exact ⟨MovingHardGeometry.nine, MovingHardGeometry.nine_mem_patch,
      normalized_nonparallel (raw_total_pos nineRaw_cert) (raw_nonparallel nine_minor)⟩

private def peak {n : ℕ} [NeZero n] (y : Shell n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ‖y i‖)

private theorem peak_continuous (n : ℕ) [NeZero n] : Continuous (peak (n := n)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => (continuous_apply i).norm

private theorem peak_invariant {n : ℕ} [NeZero n] (g : Space3 ≃ₗᵢ[ℝ] Space3)
    (e : Equiv.Perm (Fin n)) (y : Shell n) : peak (fun i => g (y (e i))) = peak y := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    simpa only [peak, g.norm_map] using
      (Finset.le_sup' (fun j => ‖y j‖) (Finset.mem_univ (e i)))
  · apply Finset.sup'_le
    intro i _
    simpa only [peak, g.norm_map, Equiv.apply_symm_apply] using
      (Finset.le_sup' (fun j => ‖g (y (e j))‖) (Finset.mem_univ (e.symm i)))

/-- Countably many nonempty, relatively open, orthogonally invariant bands in the hard patch. -/
structure Bands (n : ℕ) where
  sets : ℕ → Set (Shell n)
  subset : ∀ j, sets j ⊆ patch n
  nonparallel : ∀ j y, y ∈ sets j → Nonparallel y
  nonempty : ∀ j, (sets j).Nonempty
  relativeOpen : ∀ j, ∃ U, IsOpen U ∧ sets j = normalizedShapeSpace n ∩ U
  apart : Pairwise fun i j => Disjoint (sets i) (sets j)
  invariant : ∀ j (g : Space3 ≃ₗᵢ[ℝ] Space3) (e : Equiv.Perm (Fin n)) y,
    (fun i => g (y (e i))) ∈ sets j ↔ y ∈ sets j

private theorem bands_exists {n : ℕ} (hn : n = 8 ∨ n = 9) : Nonempty (Bands n) := by
  have hN : 2 ≤ n := by rcases hn with h | h <;> omega
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨y, hy, hpair⟩ := seed_exists hn
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖y i‖)
  change peak y = ‖y i‖ at hi
  let j : Fin n := if i = 0 then ⟨1, hN⟩ else 0
  have hij : i ≠ j := by by_cases he : i = 0 <;> simp [j, he]
  have hnorm : 0 < ‖y i‖ :=
    (by positivity : 0 < (99 / 100 : ℝ) / n).trans (hy.2.1 i).1
  have hsmall : ‖y i‖ < 1 / 2 := by
    apply (hy.2.1 i).2.trans
    rcases hn with h | h <;> norm_num [h]
  let U := (vacancyNearEqual n ∩ MovingHardGeometry.regular n) ∩ {z : Shell n | Nonparallel z}
  have hU : IsOpen U :=
    ((vacancyNearEqual_isOpen n).inter (MovingHardGeometry.regular_isOpen n)).inter
      (nonparallel_open n)
  let path (t : ℝ) := normalized (tilt y i j t)
  have h0 : path 0 = y := normalized_tilt_zero i j hy.1.2
  have hc {t : ℝ} (ht : 0 ≤ t) : ContinuousAt path t :=
    (normalized_continuousAt (tilt_total_pos hij hnorm ht).ne').comp (tilt_continuous y i j).continuousAt
  have he : {t | path t ∈ U} ∈ 𝓝 (0 : ℝ) :=
    (hc le_rfl).eventually (hU.eventually_mem (by rw [h0]; exact ⟨hy.2, hpair⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let T := ε / 2
  have hT : 0 < T := half_pos hε
  have hpU {t : ℝ} (ht : t ∈ Icc 0 T) : path t ∈ U := by
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using
      ht.2.trans_lt (show T < ε by dsimp [T]; linarith)
  have hpN {t : ℝ} (ht : 0 ≤ t) : path t ∈ normalizedShapeSpace n := by
    refine ⟨normalized_sum ?_, normalized_total (tilt_total_pos hij hnorm ht)⟩
    rw [tilt_sum]
    exact hy.1.1
  let f (t : ℝ) := peak (path t)
  have hf : ContinuousOn f (Icc 0 T) := fun t ht =>
    ((peak_continuous n).continuousAt.comp (hc ht.1)).continuousWithinAt
  have hgap : f 0 < f T := by
    have h := norm_first_increases hij hy.1.2 hnorm hsmall hT
    have ht : ‖path T i‖ ≤ peak (path T) :=
      Finset.le_sup' (fun j => ‖path T j‖) (Finset.mem_univ i)
    change peak (path 0) < peak (path T)
    rw [h0, hi]
    exact h.trans_le ht
  let I (j : ℕ) := Ioo (splitBorder (f 0) (f T) (j + 1)) (splitBorder (f 0) (f T) j)
  let S (j : ℕ) := {z ∈ patch n | Nonparallel z ∧ peak z ∈ I j}
  refine ⟨⟨S, fun _ _ hz => hz.1, fun _ _ hz => hz.2.1, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨v, hv⟩ : (I j).Nonempty :=
      nonempty_Ioo.mpr (splitBorder_anti hgap (Nat.lt_succ_self j))
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT.le hf (splitBorder_interval hgap j hv)
    exact ⟨path t, ⟨hpN ht.1, (hpU ht).1⟩, (hpU ht).2,
      show f t ∈ I j from hft.symm ▸ hv⟩
  · intro j
    refine ⟨U ∩ peak ⁻¹' I j, hU.inter (isOpen_Ioo.preimage (peak_continuous n)), ?_⟩
    ext z
    simp only [S, patch, U, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (splitIntervals_disjoint hgap hij) hi.2.2 hj.2.2
  · intro j g e z
    simp only [S, mem_sep_iff, MovingHardGeometry.patch_invariant, nonparallel_invariant,
      peak_invariant]

def bands {n : ℕ} (hn : n = 8 ∨ n = 9) : Bands n :=
  Classical.choice (bands_exists hn)

theorem Bands.measurable {n : ℕ} (F : Bands n) (j : ℕ) : MeasurableSet (F.sets j) := by
  obtain ⟨U, hU, h⟩ := F.relativeOpen j
  rw [h]
  exact (normalizedShapeSpace_closed n).measurableSet.inter hU.measurableSet

private def enlarge {n : ℕ} (y : Shell n) : Shell n := fun i => (3 / 2 : ℝ) • y i

private theorem enlarge_regular {n : ℕ} (hn : n = 8 ∨ n = 9) {y : Shell n}
    (hy : y ∈ patch n) (hp : Nonparallel y) : VacancyRegular (enlarge y) := by
  let L := LinearEquiv.smulOfNeZero ℝ Space3 (3 / 2 : ℝ) (by norm_num)
  have hsub {k : ℕ} {a : Fin k → Fin n} (ha : AffineIndependent ℝ (y ∘ a)) :
      AffineIndependent ℝ (enlarge y ∘ a) :=
    L.toAffineEquiv.affineIndependent_iff.mpr ha
  have hpair {i j : Fin n} (hij : i ≠ j) :
      LinearIndependent ℝ ![enlarge y i, enlarge y j] :=
    smul_pair (by norm_num) (hp hij)
  have hlen (i : Fin n) : ‖enlarge y i‖ = (3 / 2 : ℝ) * ‖y i‖ := by
    rw [enlarge, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨fun i => ?_, fun i j hij => ⟨?_, ?_⟩, ?_, fun a ha => hsub (hy.2.2.2 a ha)⟩
  · rw [hlen]
    obtain ⟨hl, hu⟩ := hy.2.1 i
    rcases hn with hc | hc <;> rw [hc] at hl hu <;> norm_num at hl hu <;>
      constructor <;> linarith only [hl, hu]
  · intro he
    rw [hlen, hlen] at he
    exact hy.2.2.1 hij (by linarith only [he])
  · have hu : enlarge y i ≠ 0 := (hpair hij).ne_zero 0
    have hv : 0 < ‖enlarge y i‖ := norm_pos_iff.mpr hu
    intro he
    have he' : (‖enlarge y j‖ / ‖enlarge y i‖) • enlarge y i = enlarge y j := by
      have hh := congrArg (fun w : Space3 => ‖enlarge y i‖⁻¹ • w) he
      simpa only [← div_eq_inv_mul, smul_smul, inv_mul_cancel₀ hv.ne', one_smul] using hh
    exact (LinearIndependent.pair_iff' hu).mp (hpair hij) _ he'
  · intro a ha
    have hN : 4 ≤ n := by rcases hn with H | H <;> omega
    let e := Fin.castSuccEmb (n := 3)
    obtain ⟨b, hb, hbe⟩ : ∃ b : Fin 4 → Fin n, Function.Injective b ∧ b ∘ e = a := by
      have hex : ∃ j : Fin n, j ∉ Set.range a := by
        by_contra! h
        have hh : Function.Surjective a := h
        have hle := Fintype.card_le_of_surjective a hh
        simp only [Fintype.card_fin] at hle
        omega
      obtain ⟨j, hj⟩ := hex
      refine ⟨Fin.snoc a j, Fin.snoc_injective_iff.mpr ⟨ha, hj⟩, ?_⟩
      funext k
      simp [e]
    have h := (hy.2.2.2 b hb).comp_embedding e
    change AffineIndependent ℝ (y ∘ (b ∘ e)) at h
    rw [hbe] at h
    exact hsub h

private theorem band_carrier {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {y : Shell (m + 2)} (hy : y ∈ patch _) (hp : Nonparallel y) :
    enlarge y ∈ vacancyFrameCarrier m := by
  apply (vacancyFrameCarrier_iff _).mpr
  have hr := enlarge_regular hn hy hp
  obtain ⟨i, j, hij, he, _, _⟩ := vacancyLeadingLegs_spec hr
  exact ⟨hr, by rw [he]; exact smul_pair (by norm_num) (hp hij)⟩

/-- The existing proper frame, evaluated on a uniformly enlarged hard shape. -/
def frame {m : ℕ} (y : Shell (m + 2)) : VacancySO3 :=
  if h : enlarge y ∈ vacancyFrameCarrier m then vacancyRotationFrameMatrix ⟨enlarge y, h⟩ else 1

theorem frame_measurable (m : ℕ) : Measurable (frame (m := m)) := by
  have he : Measurable (enlarge (n := m + 2)) :=
    (continuous_pi fun i => (continuous_apply i).const_smul (3 / 2 : ℝ)).measurable
  let S := enlarge ⁻¹' vacancyFrameCarrier m
  have hsub : Measurable (fun y : S => (⟨enlarge y.val, y.property⟩ : vacancyFrameCarrier m)) :=
    (he.comp measurable_subtype_coe).subtype_mk
  exact ((vacancyRotationFrameMatrix_measurable m).comp hsub).dite measurable_const
    ((vacancyFrameCarrier_measurable m).preimage he)

theorem frame_act {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {F : Bands (m + 2)} {j : ℕ} {y : Shell (m + 2)} (hy : y ∈ F.sets j)
    (R : VacancyRotation) (π : Equiv.Perm (Fin (m + 2))) :
    frame (vacancyAct R π y) = vacancySpatialRotationMatrix R * frame y := by
  have hk := band_carrier hn (F.subset j hy) (F.nonparallel j y hy)
  have he : enlarge (vacancyAct R π y) = vacancyAct R π (enlarge y) := by
    funext i
    exact (R.val.map_smul _ _).symm
  rw [frame, frame, dite_eq_left hk]
  have hnew := vacancyFrameCarrier_act hk R π
  simp only [he, dite_eq_left hnew]
  exact vacancyRotationFrameMatrix_act hk R π

theorem frame_perm {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {F : Bands (m + 2)} {j : ℕ} {y : Shell (m + 2)} (hy : y ∈ F.sets j)
    (π : Equiv.Perm (Fin (m + 2))) : frame (y ∘ π) = frame y := by
  have hk := band_carrier hn (F.subset j hy) (F.nonparallel j y hy)
  rw [frame, frame, dite_eq_left hk]
  have he : enlarge (y ∘ π) = enlarge y ∘ π := rfl
  rw [he, dite_eq_left (vacancyFrameCarrier_perm hk π)]
  exact congrArg VacancyProperFrame.matrix (vacancyRotationFrame_perm hk π)

theorem frame_neg {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {F : Bands (m + 2)} {j : ℕ} {y : Shell (m + 2)} (hy : y ∈ F.sets j) :
    frame (-y) = frame y * vacancyFrameHalfTurn := by
  have hk := band_carrier hn (F.subset j hy) (F.nonparallel j y hy)
  have he : enlarge (-y) = -enlarge y := by
    funext i
    simp [enlarge]
  simp only [frame, he, dite_eq_left hk, dite_eq_left (vacancyFrameCarrier_neg hk)]
  exact vacancyRotationFrameMatrix_neg hk

open HardFibreDensity

open private Patch.restShape Patch.mass Patch.mass_lt_top from QG.Scalar.BlackHoles.Binding.MovingFibres.HardFibreDensity
open private vacancyFrame_restrict_invariant vacancyFrame_map_withDensity vacancySO3_univ
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar

/-- The normalized angular reference of the canonical hard disintegration. -/
def reference (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :
    Measure (Shell (m + 2)) :=
  (MovingHardGeometry.densityPatch c (n := m + 1) hn).reference

theorem reference_probability (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :
    IsProbabilityMeasure (reference c hn) :=
  ⟨(MovingHardGeometry.densityPatch c (n := m + 1) hn).reference_normalized⟩

theorem reference_apply_of_subset (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S) (hsub : S ⊆ patch (m + 2)) :
    reference c hn S =
      (vacancyRestFibre c 1 (shape ⁻¹' patch (m + 2)))⁻¹ *
        vacancyRestFibre c 1 (shape ⁻¹' S) := by
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  change P.reference S = _
  rw [HardFibreDensity.Patch.reference, Measure.smul_apply, smul_eq_mul, Patch.restShape,
    Measure.map_apply (vacancyShape_measurable _) hS,
    Measure.restrict_apply (hS.preimage (vacancyShape_measurable _))]
  exact congrArg (fun s => (Patch.mass P)⁻¹ * vacancyRestFibre c 1 s)
    (inter_eq_left.mpr (preimage_mono hsub))

theorem reference_support (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9) :
    ∀ᵐ k ∂reference c hn, k ∈ patch (m + 2) := by
  let _ := reference_probability c hn
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  apply (ae_iff_prob_eq_one (MovingHardGeometry.patch_measurable _).mem).mpr
  change reference c hn (patch (m + 2)) = 1
  rw [reference_apply_of_subset c hn (MovingHardGeometry.patch_measurable _) (subset_refl _)]
  exact ENNReal.inv_mul_cancel P.mass_pos.ne' (Patch.mass_lt_top P).ne

theorem band_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) :
    0 < reference c hn (F.sets j) ∧ reference c hn (F.sets j) < ⊤ := by
  let _ := reference_probability c hn
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  refine ⟨?_, measure_lt_top _ _⟩
  rw [reference_apply_of_subset c hn (F.measurable j) (F.subset j)]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (Patch.mass_lt_top P).ne).ne'
    (MovingHardGeometry.restFibre_shape_pos c one_pos (F.relativeOpen j) (F.nonempty j)).ne'

theorem reference_rotation (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (R : VacancyRotation) :
    Measure.map (vacancyShellIsometry R.val (m + 2)) (reference c hn) = reference c hn := by
  let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
  let J := vacancyShellIsometry R.val (m + 2)
  let μ := vacancyRestFibre c (n := m + 1) 1
  let S := shape ⁻¹' P.shapes
  have hμ : Measure.map J μ = μ := vacancyRestFibre_frameIsometry c 1 R.val
  have hS : J ⁻¹' S = S := by
    ext k
    change shape (vacancyAct R (Equiv.refl _) k) ∈ P.shapes ↔ shape k ∈ P.shapes
    rw [vacancyFrameShape_act]
    exact P.invariant R.val (Equiv.refl _) (shape k)
  have hcomm : J ∘ shape = shape ∘ J := by
    funext k
    exact (vacancyFrameShape_act R (Equiv.refl _) k).symm
  have hJ := J.continuous.measurable
  have hs := vacancyShape_measurable (m + 2)
  change Measure.map J ((Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)) =
    (Patch.mass P)⁻¹ • Measure.map shape (μ.restrict S)
  rw [Measure.map_smul _ hJ.aemeasurable, Measure.map_map hJ hs, hcomm, ← Measure.map_map hs hJ,
    vacancyFrame_restrict_invariant μ R hS hμ]

private theorem band_rotation {m : ℕ} (F : Bands (m + 2)) (j : ℕ) (R : VacancyRotation) :
    vacancyShellIsometry R.val (m + 2) ⁻¹' F.sets j = F.sets j :=
  Set.ext (F.invariant j R.val (Equiv.refl _))

private theorem frame_marginal {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (μ : Measure (Shell (m + 2))) [IsFiniteMeasure μ]
    (hμ : ∀ R : VacancyRotation, Measure.map (vacancyShellIsometry R.val (m + 2)) μ = μ) :
    Measure.map frame (μ.restrict (F.sets j)) = μ (F.sets j) • vacancySO3Haar := by
  let ν := μ.restrict (F.sets j)
  let ρ := Measure.map frame ν
  let hRho : Measure.IsMulLeftInvariant ρ := by
    constructor
    intro g
    obtain ⟨R, rfl⟩ := vacancySpatialRotationMatrix_surjective g
    let J := vacancyShellIsometry R.val (m + 2)
    let Q := vacancySpatialRotationMatrix R
    have hF := frame_measurable m
    have hJ := J.continuous.measurable
    have hae : (Q * ·) ∘ frame =ᵐ[ν] frame ∘ J := by
      filter_upwards [ae_restrict_mem (μ := μ) (F.measurable j)] with y hy
      exact (frame_act hn hy R (Equiv.refl _)).symm
    change Measure.map (Q * ·) (Measure.map frame ν) = Measure.map frame ν
    rw [Measure.map_map (measurable_const_mul Q) hF, Measure.map_congr hae, ← Measure.map_map hF hJ,
      vacancyFrame_restrict_invariant μ R (band_rotation F j R) (hμ R)]
  let _ : IsFiniteMeasure ρ := ν.isFiniteMeasure_map frame
  let _ : Measure.IsMulLeftInvariant ρ := hRho
  have hh := Measure.haarMeasure_unique ρ vacancySO3_univ
  change ρ = ρ univ • vacancySO3Haar at hh
  have hmass : ρ univ = μ (F.sets j) := by
    dsimp [ρ, ν]
    rw [Measure.map_apply (frame_measurable m) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  rwa [hmass] at hh

/-- Every hard band has the same frame law up to its reference mass. -/
theorem band_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) :
    Measure.map frame ((reference c hn).restrict (F.sets j)) =
      reference c hn (F.sets j) • vacancySO3Haar := by
  let _ := reference_probability c hn
  exact frame_marginal hn F j (reference c hn) (reference_rotation c hn)

/-- The conditional reference on a band, divided by its positive mass. -/
def bandReference (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) : Measure (Shell (m + 2)) :=
  (reference c hn (F.sets j))⁻¹ • (reference c hn).restrict (F.sets j)

theorem bandReference_probability (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) : IsProbabilityMeasure (bandReference c hn F j) := by
  have hm := band_mass c hn F j
  refine ⟨?_⟩
  rw [bandReference, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne]

theorem bandReference_support (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) :
    ∀ᵐ y ∂bandReference c hn F j, y ∈ F.sets j := by
  rw [bandReference, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (band_mass c hn F j).2.ne)]
  exact ae_restrict_mem (F.measurable j)

theorem bandReference_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) :
    Measure.map frame (bandReference c hn F j) = vacancySO3Haar := by
  have hm := band_mass c hn F j
  rw [bandReference, Measure.map_smul _ (frame_measurable m).aemeasurable,
    band_haar c hn F j, smul_smul,
    ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne, one_smul]

/-- A bounded invariant density on a quotient band changes only the mass of its Haar marginal. -/
theorem band_weighted_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ)
    {w : Shell (m + 2) → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0∞} (hM : M < ⊤)
    (hbound : ∀ y, w y ≤ M)
    (hwrot : ∀ (R : VacancyRotation) y, w (vacancyShellIsometry R.val (m + 2) y) = w y) :
    Measure.map frame (((reference c hn).withDensity w).restrict (F.sets j)) =
      (∫⁻ y in F.sets j, w y ∂reference c hn) • vacancySO3Haar := by
  let _ := reference_probability c hn
  let μ := reference c hn
  let _ : IsFiniteMeasure (μ.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply (lintegral_mono hbound).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hM (measure_lt_top μ univ)⟩
  have h := frame_marginal hn F j (μ.withDensity w) (fun R =>
    vacancyFrame_map_withDensity μ R (reference_rotation c hn R) hw (hwrot R))
  rwa [withDensity_apply _ (F.measurable j)] at h

/-- The normalized conditional band law has the same weighted Haar factorization. -/
theorem bandReference_weighted_haar (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ)
    {w : Shell (m + 2) → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0∞} (hM : M < ⊤)
    (hbound : ∀ y, w y ≤ M)
    (hwrot : ∀ (R : VacancyRotation) y, w (vacancyShellIsometry R.val (m + 2) y) = w y) :
    Measure.map frame ((bandReference c hn F j).withDensity w) =
      (∫⁻ y, w y ∂bandReference c hn F j) • vacancySO3Haar := by
  rw [bandReference, withDensity_smul_measure, Measure.map_smul _ (frame_measurable m).aemeasurable,
    ← restrict_withDensity (F.measurable j), band_weighted_haar c hn F j hw hM hbound hwrot,
    lintegral_smul_measure, smul_smul, smul_eq_mul]

/-- The canonical half-density transports each physical band to the same conditional reference. -/
theorem fixedShape_bandReference (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (j : ℕ) (d : ℝ) (p : Space3) (hz : ‖p‖ < d / 100) :
    let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
    let μ := (vacancyMovingFibre c (d, p)).withDensity
      (fun k => ENNReal.ofReal (P.halfDensity k ^ 2))
    Measure.map shape ((reference c hn (F.sets j))⁻¹ • (μ.restrict (shape ⁻¹' F.sets j))) =
      bandReference c hn F j := by
  dsimp only
  rw [Measure.map_smul _ (vacancyShape_measurable _).aemeasurable,
    ← Measure.restrict_map (vacancyShape_measurable _) (F.measurable j),
    (MovingHardGeometry.densityPatch c (n := m + 1) hn).fixedShape d p hz]
  rfl

end QG.Scalar.Binding.MovingHardQuotient
