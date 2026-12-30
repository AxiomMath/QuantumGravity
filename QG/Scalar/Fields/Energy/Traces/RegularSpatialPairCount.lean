import QG.Scalar.Fields.Energy.Traces.RegularAnnularCount
import QG.Boson.Removal

/-! The factorial of a cut pair-removal column pays only for ordered active pairs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel BH Boson Removal

open private permModes permModes_apply permModes_preserving initialEmbedding card_embeddings
  from QG.Boson.Removal

/-- The raw pair column before contraction with the annular probes. -/
def regularAnnularRaw (ann : Set Space3) {n : ℕ} (u : Sector (2 + n))
    (a : Modes 2) (x : Modes n) : ℂ :=
  if ∀ i : Fin 2, a.1 i ∈ ann then raw u a x else 0

private def annularMark (ann : Set Space3) (k : Space3) : ℝ :=
  if k ∈ ann then 1 else 0

private def annularDensity {N : ℕ} (ann : Set Space3) (u : Sector N)
    (e : Fin 2 ↪ Fin N) (x : Modes N) : ℝ :=
  (∏ i, annularMark ann (x.1 (e i))) * ‖u x.1 x.2‖ ^ 2

private theorem annularDensity_nonneg {N : ℕ} (ann : Set Space3) (u : Sector N)
    (e : Fin 2 ↪ Fin N) (x : Modes N) : 0 ≤ annularDensity ann u e x := by
  unfold annularDensity
  exact mul_nonneg (Finset.prod_nonneg fun i _ => by simp [annularMark, apply_ite]) (sq_nonneg _)

private theorem annularDensity_integrable {N : ℕ} {ann : Set Space3} (ha : MeasurableSet ann)
    {u : Sector N} (hu : SymmetricSector u) (e : Fin 2 ↪ Fin N) :
    Integrable (annularDensity ann u e) (dm N) := by
  have hm (i : Fin 2) : Measurable (fun x : Modes N => annularMark ann (x.1 (e i))) := by
    exact measurable_const.ite (((measurable_pi_apply (e i)).comp measurable_fst) ha) measurable_const
  have hU := sector_memLp hu
  refine (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mono'
    ((Finset.measurable_prod _ fun i _ => hm i).aestronglyMeasurable.mul
      (hU.aestronglyMeasurable.norm.pow 2)) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (annularDensity_nonneg ann u e x)]
    unfold annularDensity
    apply mul_le_of_le_one_left (sq_nonneg _)
    exact Finset.prod_le_one₀ (fun i _ => by simp [annularMark, apply_ite])
      (fun i _ => by unfold annularMark; split <;> norm_num)

private theorem annularDensity_integrals_eq {N : ℕ} (ann : Set Space3)
    {u : Sector N} (hu : SymmetricSector u) (e f : Fin 2 ↪ Fin N) :
    (∫ x, annularDensity ann u e x ∂dm N) = ∫ x, annularDensity ann u f x ∂dm N := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
  rw [← (permModes_preserving σ).integral_comp']
  apply integral_congr_ae
  have hae : ∀ᵐ x : Modes N ∂dm N, ∀ i, u (x.1 ∘ σ) (i ∘ σ) = u x.1 i :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with x hx
  simp only [annularDensity, permModes_apply, Function.comp_apply, hσ, hx]

private theorem annularDensity_sum_le {N : ℕ} (ann : Set Space3) (u : Sector N) (x : Modes N)
    {C : ℝ}
    (hcount : u x.1 x.2 ≠ 0 → ((Finset.univ.filter fun i => x.1 i ∈ ann).card : ℝ) ≤ C) :
    (∑ e : Fin 2 ↪ Fin N, annularDensity ann u e x) ≤ C ^ 2 * ‖u x.1 x.2‖ ^ 2 := by
  by_cases hu : u x.1 x.2 = 0
  · simp [annularDensity, hu]
  let a (i : Fin N) := annularMark ann (x.1 i)
  have ha (i : Fin N) : 0 ≤ a i := by simp [a, annularMark, apply_ite]
  have hs : ∑ i, a i ≤ C := by
    have hs' : (∑ i : Fin N, a i) = ((Finset.univ.filter fun i => x.1 i ∈ ann).card : ℝ) := by
      unfold a annularMark
      rw [← Finset.sum_filter]
      simp
    rw [hs']
    exact hcount hu
  simp only [annularDensity, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (∑ e : Fin 2 ↪ Fin N, ∏ i, a (e i)) ≤ C ^ 2
  calc
    _ ≤ ∑ f : Fin 2 → Fin N, ∏ i, a (f i) :=
      Finset.sum_le_sum_of_injOn (fun e : Fin 2 ↪ Fin N => (e : Fin 2 → Fin N))
        DFunLike.coe_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun f _ _ => Finset.prod_nonneg (fun i _ => ha (f i)))
    _ = (∑ i, a i) ^ 2 := (Fintype.sum_pow _ _).symm
    _ ≤ C ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hs 2

private theorem annularRaw_square {n : ℕ} (ann : Set Space3) (u : Sector (2 + n))
    (a : Modes 2) (x : Modes n) :
    ‖regularAnnularRaw ann u a x‖ ^ 2 =
      (((2 + n).factorial : ℝ) / n.factorial) *
        annularDensity ann u (initialEmbedding 2 n) (Removal.join a x) := by
  have hF : 0 ≤ (((2 + n).factorial : ℝ) / n.factorial) := by positivity
  have hleft (i : Fin 2) : (Removal.join a x).1 (initialEmbedding 2 n i) = a.1 i := by
    change Fin.append a.1 x.1 (Fin.castAdd n i) = _
    exact Fin.append_left _ _ _
  simp only [regularAnnularRaw, annularDensity, hleft, Fin.prod_univ_two]
  by_cases h₀ : a.1 0 ∈ ann <;> by_cases h₁ : a.1 1 ∈ ann
  · have hh : ∀ i : Fin 2, a.1 i ∈ ann := by intro i; fin_cases i <;> assumption
    simp only [ite_eq_left hh, annularMark, ite_eq_left h₀, ite_eq_left h₁, one_mul, raw,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hF]
  · rw [ite_eq_right (fun h => h₁ (h 1))]
    simp [annularMark, h₁]
  · rw [ite_eq_right (fun h => h₀ (h 0))]
    simp [annularMark, h₀]
  · rw [ite_eq_right (fun h => h₀ (h 0))]
    simp [annularMark, h₀]

theorem regularAnnularRaw_memLp {n : ℕ} {ann : Set Space3} (ha : MeasurableSet ann)
    {u : Sector (2 + n)} (hu : SymmetricSector u) :
    MemLp (Function.uncurry (regularAnnularRaw ann u)) 2 ((dm 2).prod (dm n)) := by
  have hraw : MemLp (Function.uncurry (@raw 2 n u)) 2 ((dm 2).prod (dm n)) :=
    ((sector_memLp hu).comp_measurePreserving (join_preserving 2 n)).const_mul _
  have hm : MeasurableSet {p : Modes 2 × Modes n | ∀ i : Fin 2, p.1.1 i ∈ ann} := by
    have he : {p : Modes 2 × Modes n | ∀ i : Fin 2, p.1.1 i ∈ ann} =
        ⋂ i : Fin 2, {p : Modes 2 × Modes n | p.1.1 i ∈ ann} := by ext p; simp
    rw [he]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)) ha
  refine MemLp.ae_eq ?_ (hraw.indicator hm.nullMeasurableSet)
  exact ae_of_all _ fun p => by
    by_cases hp : p ∈ {q : Modes 2 × Modes n | ∀ i : Fin 2, q.1.1 i ∈ ann}
    · rw [Set.indicator_of_mem hp]
      change raw u p.1 p.2 = regularAnnularRaw ann u p.1 p.2
      rw [regularAnnularRaw, ite_eq_left (show ∀ i : Fin 2, p.1.1 i ∈ ann from hp)]
    · rw [Set.indicator_of_notMem hp]
      change 0 = regularAnnularRaw ann u p.1 p.2
      rw [regularAnnularRaw, ite_eq_right (show ¬ ∀ i : Fin 2, p.1.1 i ∈ ann from hp)]

/-- On an annular count cut the integrated factorial costs at most the
square of the annular count, even if the total occupation is arbitrary. -/
theorem regularAnnularRaw_integral_sq {n : ℕ} {ann : Set Space3} (ha : MeasurableSet ann)
    {u : Sector (2 + n)} (hu : SymmetricSector u) {C : ℝ}
    (hcount : ∀ᵐ z : Modes (2 + n) ∂dm (2 + n),
      u z.1 z.2 ≠ 0 → ((Finset.univ.filter fun i => z.1 i ∈ ann).card : ℝ) ≤ C) :
    (∫ p : Modes 2 × Modes n, ‖regularAnnularRaw ann u p.1 p.2‖ ^ 2 ∂(dm 2).prod (dm n)) ≤
      C ^ 2 * (sectorInner u u).re := by
  let N := 2 + n
  let G := annularDensity ann u (initialEmbedding 2 n)
  have he : MeasurePreserving (joinEquiv 2 n) ((dm 2).prod (dm n)) (dm N) := by
    simpa only [funext (joinEquiv_apply (d := 2) (n := n)), Function.uncurry_def] using join_preserving 2 n
  calc
    _ = (((2 + n).factorial : ℝ) / n.factorial) * ∫ x : Modes N, G x ∂dm N := by
      simp only [annularRaw_square, ← joinEquiv_apply, integral_const_mul]
      congr 1
      exact he.integral_comp' G
    _ = ∑ e : Fin 2 ↪ Fin N, ∫ x : Modes N, annularDensity ann u e x ∂dm N := by
      rw [← card_embeddings 2 n]
      conv_rhs => arg 2; intro e; rw [annularDensity_integrals_eq ann hu e (initialEmbedding 2 n)]
      simp [G, N, nsmul_eq_mul]
    _ = ∫ x : Modes N, (∑ e : Fin 2 ↪ Fin N, annularDensity ann u e x) ∂dm N :=
      (integral_finsetSum _ fun e _ => annularDensity_integrable ha hu e).symm
    _ ≤ ∫ x : Modes N, C ^ 2 * ‖u x.1 x.2‖ ^ 2 ∂dm N := by
      refine integral_mono_ae (integrable_finsetSum _ fun e _ => annularDensity_integrable ha hu e)
        (((sector_memLp hu).integrable_norm_pow (by decide)).const_mul _) ?_
      exact hcount.mono fun x hx => annularDensity_sum_le ann u x hx
    _ = _ := by rw [integral_const_mul, sector_integral_sq hu]


/-- The actual common support allowed for the removed probes. -/
def regularRemovalAnnulus (c : Constants) (s : Schedule) (j : ℕ) (L : ℝ) : Set Space3 :=
  {k | L / r j ≤ frequency c k ∧ r j * frequency c k ≤ (s.band j) ^ 2}

open private measurable_frequency from QG.Scalar.Fields.Occupation.Rounding

theorem regularRemovalAnnulus_measurable (c : Constants) (s : Schedule) (j : ℕ) (L : ℝ) :
    MeasurableSet (regularRemovalAnnulus c s j L) :=
  (measurableSet_le measurable_const (measurable_frequency c)).inter
    (measurableSet_le ((measurable_frequency c).const_mul _) measurable_const)

/-- The raw pair bound on the installed wide active spectrum. Its constant
contains only the number of annular legs allowed by that spectrum. -/
theorem regularCutAnnularRaw_integral_sq {H : Hilbert} (S : Sectors H) (c : Constants)
    (s : Schedule) (j n : ℕ) (wide : Plateau) (v : H.E) {L : ℝ} (hL : 0 < L) :
    let η := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    let u := S.wave (2 + n) (η v)
    let ann := regularRemovalAnnulus c s j L
    (∫ p : Modes 2 × Modes n, ‖regularAnnularRaw ann u p.1 p.2‖ ^ 2 ∂(dm 2).prod (dm n)) ≤
      ((2 * wide.edge j / L) * (r j) ^ 2) ^ 2 * (sectorInner u u).re := by
  dsimp only
  refine regularAnnularRaw_integral_sq (regularRemovalAnnulus_measurable c s j L) (S.valid _ _) ?_
  have hM := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (2 + n))))
    (ν := (Measure.count : Measure (Spins (2 + n))))
  filter_upwards [hM.ae (regularActiveCount_le S c s j (2 + n) wide v hL)] with z hz
  intro hz₀
  exact hz z.2 hz₀ _ (fun _ hi => (Finset.mem_filter.mp hi).2)

end QG.Scalar.Fields
