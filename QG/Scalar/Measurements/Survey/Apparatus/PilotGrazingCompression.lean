import QG.Scalar.Measurements.Survey.Apparatus.NativePilotFormPropagation
import QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

/-! The registered finite oscillator compression, with the full idle column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel hiding raise
open QG.Recognition QG.Spectral QG.Canonical QG.Canonical.PilotSettings
open private occupations mem_occupations occupationTotal raise lower columnMap columnMap_adjoint
  occupationColumns_total from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

private def grazingOccupations (cap : ℝ) : Finset (ι → ℕ) :=
  (occupations ⌊max cap 0⌋₊).filter (fun n => ((occupationTotal n : ℕ) : ℝ) ≤ cap)

private theorem mem_grazingOccupations (cap : ℝ) (n : ι → ℕ) :
    n ∈ grazingOccupations cap ↔ ((occupationTotal n : ℕ) : ℝ) ≤ cap := by
  simp only [grazingOccupations, Finset.mem_filter, mem_occupations]
  exact ⟨And.right, fun hn => ⟨(Nat.le_floor_iff (le_max_right _ _)).2
    (hn.trans (le_max_left _ _)), hn⟩⟩

private def upward (u : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) : ℂ :=
  (((u i false : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)) + (u i true : ℂ) * (Complex.I / Real.sqrt 2)) *
    Real.sqrt ((n i : ℝ) + 1)

private def downward (u : ι → Bool → ℝ) (n : ι → ℕ) (i : ι) : ℂ :=
  (((u i false : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)) - (u i true : ℂ) * (Complex.I / Real.sqrt 2)) *
    Real.sqrt (n i)

private theorem ladder_eq (T : OscFrame w ι) (u : ι → Bool → ℝ) (n : ι → ℕ)
    (z : T.rem.E) :
    ladder T u n z =
      ∑ i, (upward u n i • T.V (raise n i) z + downward u n i • T.V (lower n i) z) := by
  unfold ladder
  apply Finset.sum_congr rfl
  intro i _
  simp only [raise, lower, upward, downward, ← Complex.coe_smul, smul_add, smul_sub,
    add_mul, sub_mul, add_smul, sub_smul, smul_smul, mul_assoc]
  abel

private def grazingTransfer (T : OscFrame w ι) (cut : Op x.H) (m n : ι → ℕ) : Op x.H :=
  cut.comp ((columnMap T.toColumns m).comp (columnMap T.toColumns n).adjoint)

/-- A finite expansion of the registered compressed operator. Every
matrix entry is scalar on the entire complementary carrier. -/
def grazingCompression (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    (u : ι → Bool → ℝ) : Op x.H :=
  ∑ n ∈ grazingOccupations cap, ∑ i,
    (upward u n i • grazingTransfer T cut (raise n i) n +
      downward u n i • grazingTransfer T cut (lower n i) n)

theorem grazingCompression_eq (T : OscFrame w ι) (cut B : Op x.H) (cap : ℝ)
    (u : ι → Bool → ℝ) (h : linearCut T u cap cut B) :
    B = grazingCompression T cut cap u := by
  apply onTotal (occupationColumns_total T.toColumns)
  rintro ⟨n,z⟩
  change B (T.V n z) = _
  rw [h, ladder_eq, map_sum]
  simp only [grazingCompression, grazingTransfer, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, columnMap_adjoint]
  have he (m : ι → ℕ) :
      (∑ i, (upward u m i • cut (columnMap T.toColumns (raise m i) (if m = n then z else 0)) +
        downward u m i • cut (columnMap T.toColumns (lower m i) (if m = n then z else 0)))) =
      if m = n then
        ∑ i, (upward u n i • cut (T.V (raise n i) z) +
          downward u n i • cut (T.V (lower n i) z)) else 0 := by
    by_cases hm : m = n
    · subst m
      simp only [ite_true]
      rfl
    · simp [hm]
  simp_rw [he, Finset.sum_ite_eq', mem_grazingOccupations, map_add, map_smul, occupationTotal,
    Nat.cast_sum]

/-- Scalar cost of the exact finite matrix expansion. -/
def grazingCompressionCost (cap : ℝ) (u : ι → Bool → ℝ) : ℝ :=
  ∑ n ∈ grazingOccupations cap, ∑ i, (‖upward u n i‖ + ‖downward u n i‖)

theorem grazingCompressionCost_nonneg (cap : ℝ) (u : ι → Bool → ℝ) :
    0 ≤ grazingCompressionCost cap u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
private theorem grazingTransfer_norm (T : OscFrame w ι) (cut : Op x.H)
    (hcut : ‖cut‖ ≤ 1) (m n : ι → ℕ) : ‖grazingTransfer T cut m n‖ ≤ 1 := by
  have hm := (T.V m).norm_toContinuousLinearMap_le
  have hn := (T.V n).norm_toContinuousLinearMap_le
  have hprod : ‖(columnMap T.toColumns m).comp (columnMap T.toColumns n).adjoint‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul, columnMap] using mul_le_mul hm hn (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul hcut hprod (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem grazingCompression_norm (T : OscFrame w ι) (cut : Op x.H) (hcut : ‖cut‖ ≤ 1)
    (cap : ℝ) (u : ι → Bool → ℝ) :
    ‖grazingCompression T cut cap u‖ ≤ grazingCompressionCost cap u := by
  unfold grazingCompression grazingCompressionCost
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (grazingTransfer_norm T cut hcut _ _)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (grazingTransfer_norm T cut hcut _ _)

/-- True-energy comparison for the retained rows. Extraction controls
the idle's actual form graph from the incoming true graph. Insertion
compares that idle graph with the true graph of each retained number
column. The cut keeps the whole idle Hilbert space. -/
structure GrazingCutFormComparison (T : OscFrame w ι) (cap : ℝ)
    (idle : Spectrum T.rem) (extract insert : ℝ) : Prop where
  extract_nonneg : 0 ≤ extract
  insert_nonneg : 0 ≤ insert
  get : ∀ n : ι → ℕ, (∑ i, (n i : ℝ)) ≤ cap →
    ∀ {v p : x.H.E}, Graph x.D.energy.root v p →
      ∃ q, Graph idle.root ((T.V n).toContinuousLinearMap.adjoint v) q ∧
        ‖(T.V n).toContinuousLinearMap.adjoint v‖ + ‖q‖ ≤ extract * (‖v‖ + ‖p‖)
  put : ∀ n : ι → ℕ, (∑ i, (n i : ℝ)) ≤ cap →
    ∀ {v p : T.rem.E}, Graph idle.root v p →
      ∃ q, Graph x.D.energy.root (T.V n v) q ∧ ‖q‖ ≤ insert * (‖v‖ + ‖p‖)

private theorem grazingTransfer_root (T : OscFrame w ι) (cut : Op x.H) {cap : ℝ}
    (hcut : ∀ m z, cut (T.V m z) = if (∑ i, (m i : ℝ)) ≤ cap then T.V m z else 0)
    {idle : Spectrum T.rem} {extract insert : ℝ}
    (hcompare : GrazingCutFormComparison T cap idle extract insert)
    (m n : ι → ℕ) (hn : n ∈ grazingOccupations cap)
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ q, Graph x.D.energy.root (grazingTransfer T cut m n v) q ∧
      ‖q‖ ≤ insert * (extract * (‖v‖ + ‖p‖)) := by
  change ∃ q, Graph x.D.energy.root (cut (T.V m ((columnMap T.toColumns n).adjoint v))) q ∧ _
  rw [hcut]
  by_cases hm : (∑ i, (m i : ℝ)) ≤ cap
  · rw [ite_eq_left hm]
    have hn' := (mem_grazingOccupations cap n).mp hn
    rw [occupationTotal, Nat.cast_sum] at hn'
    obtain ⟨q,hq,hqN⟩ := hcompare.get n hn' hp
    obtain ⟨z,hz,hzN⟩ := hcompare.put m hm hq
    exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left hqN hcompare.insert_nonneg)⟩
  · rw [ite_eq_right hm]
    exact ⟨0, graphMem.mpr x.D.energy.root.graph.zero_mem, by
      rw [norm_zero]
      have := hcompare.extract_nonneg
      have := hcompare.insert_nonneg
      positivity⟩

private theorem root_finset_sum {α : Type*} (R : Finset α) {v : α → x.H.E} {b : α → ℝ}
    (h : ∀ i ∈ R, ∃ z, Graph x.D.energy.root (v i) z ∧ ‖z‖ ≤ b i) :
    ∃ z, Graph x.D.energy.root (∑ i ∈ R, v i) z ∧ ‖z‖ ≤ ∑ i ∈ R, b i := by
  classical
  let z (i : α) := if hi : i ∈ R then (h i hi).choose else 0
  have hz (i : α) (hi : i ∈ R) : Graph x.D.energy.root (v i) (z i) ∧ ‖z i‖ ≤ b i := by
    simpa only [z, dite_eq_left hi] using (h i hi).choose_spec
  refine ⟨∑ i ∈ R, z i, graphMem.mpr ?_, (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => (hz i hi).2)⟩
  have hs := x.D.energy.root.graph.sum_mem (fun i hi => graphMem.mp (hz i hi).1)
  have he : (∑ i ∈ R, (v i, z i)) = (∑ i ∈ R, v i, ∑ i ∈ R, z i) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]
  exact he ▸ hs

/-- The registered compression acts on the true-energy form domain with a
finite scalar cost and the two comparisons to the same idle graph. -/
theorem grazingCompression_root (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ)
    (u : ι → Bool → ℝ)
    (hcut : ∀ m z, cut (T.V m z) = if (∑ i, (m i : ℝ)) ≤ cap then T.V m z else 0)
    {idle : Spectrum T.rem} {extract insert : ℝ}
    (hcompare : GrazingCutFormComparison T cap idle extract insert)
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ q, Graph x.D.energy.root (grazingCompression T cut cap u v) q ∧
      ‖q‖ ≤ grazingCompressionCost cap u * (insert * (extract * (‖v‖ + ‖p‖))) := by
  let D := insert * (extract * (‖v‖ + ‖p‖))
  have h (n : ι → ℕ) (hn : n ∈ grazingOccupations cap) (i : ι) :
      ∃ q, Graph x.D.energy.root
        (upward u n i • grazingTransfer T cut (raise n i) n v +
          downward u n i • grazingTransfer T cut (lower n i) n v) q ∧
        ‖q‖ ≤ (‖upward u n i‖ + ‖downward u n i‖) * D := by
    obtain ⟨z,hz,hzN⟩ := grazingTransfer_root T cut hcut hcompare (raise n i) n hn hp
    obtain ⟨q,hq,hqN⟩ := grazingTransfer_root T cut hcut hcompare (lower n i) n hn hp
    refine ⟨upward u n i • z + downward u n i • q, graphMem.mpr
      (x.D.energy.root.graph.add_mem (x.D.energy.root.graph.smul_mem _ (graphMem.mp hz))
        (x.D.energy.root.graph.smul_mem _ (graphMem.mp hq))), ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hzN (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hqN (norm_nonneg _))
  obtain ⟨q,hq,hqN⟩ := root_finset_sum (grazingOccupations cap)
    (fun n hn => root_finset_sum Finset.univ (fun i _ => h n hn i))
  refine ⟨q, ?_, ?_⟩
  · simpa only [grazingCompression, sum_apply, add_apply, smul_apply] using hq
  · simpa only [grazingCompressionCost, Finset.sum_mul, D] using hqN

end QG.Scalar.Laboratory.NativePilotAdmission
