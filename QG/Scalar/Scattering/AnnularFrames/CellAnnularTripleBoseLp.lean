import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseSort
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp

/-! The screened Bose wave over each full annular cut is determined by its sorted copy. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson

private abbrev Labels := Equiv.Perm (Fin 3)

local instance : MeasurableSpace Labels := ⊤
local instance : MeasurableSingletonClass Labels := ⟨fun _ => trivial⟩

private abbrev SortedMeasure (b : Bool) :=
  Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) (occupationRestMeasure 1)

abbrev TripleLabelSpace (b : Bool) := sortedTriplePiece b × Labels

abbrev tripleLabelProduct (b : Bool) : Measure (TripleLabelSpace b) :=
  (SortedMeasure b).prod tripleLabelMeasure

/-- The pushforward to the sorted copy counts every one of its six labellings. -/
def tripleSortedBoseMeasure (b : Bool) : Measure (sortedTriplePiece b) :=
  (tripleLabelMeasure univ) • SortedMeasure b

private instance (b : Bool) : IsFiniteMeasure (SortedMeasure b) := by
  let _ := finite_occupationRestMeasure 1
  infer_instance

theorem tripleLabelMeasure_univ : tripleLabelMeasure univ = 6 := by
  norm_num [tripleLabelMeasure, Fintype.card_perm, Nat.factorial_succ]

private theorem measurePreserving_label_fst (b : Bool) :
    MeasurePreserving (Prod.fst : TripleLabelSpace b → sortedTriplePiece b)
      (tripleLabelProduct b) (tripleSortedBoseMeasure b) :=
  ⟨measurable_fst, Measure.map_fst_prod⟩

private theorem ae_tripleSortedBoseMeasure (b : Bool) :
    ae (tripleSortedBoseMeasure b) = ae (SortedMeasure b) := by
  rw [tripleSortedBoseMeasure, tripleLabelMeasure_univ, Measure.ae_ennreal_smul_measure_eq]
  norm_num

private theorem ae_tripleLabelProduct_iff {b : Bool} {p : TripleLabelSpace b → Prop} :
    (∀ᵐ z ∂tripleLabelProduct b, p z) ↔ ∀ σ : Labels, ∀ᵐ q ∂SortedMeasure b, p (q, σ) := by
  show (∀ᵐ z ∂(SortedMeasure b).prod tripleLabelMeasure, p z) ↔ _
  rw [tripleLabelMeasure, Measure.prod_sum_right, Measure.ae_sum_iff]
  refine forall_congr' fun σ => ?_
  rw [Measure.prod_dirac]
  exact (measurableEmbedding_prod_mk_right (β := sortedTriplePiece b) σ).ae_map_iff

private theorem tripleSpinRelabel_refl (v : FixedTotalSpin 1) :
    tripleSpinRelabel (Equiv.refl _) v = v := by
  apply WithLp.ofLp_injective 2
  funext i
  rfl

private theorem tripleSpinRelabel_trans (σ τ : Labels) (v : FixedTotalSpin 1) :
    tripleSpinRelabel (τ.trans σ) v = tripleSpinRelabel τ (tripleSpinRelabel σ v) := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [tripleSpinRelabel_apply, Equiv.symm_trans, comp_assoc]
  rfl

abbrev TripleSortedBoseLp (b : Bool) :=
  screenedTripleWave (tripleSortedBoseMeasure b) (Subtype.val : sortedTriplePiece b → Shell 3)

private def boseLabelWave (b : Bool) (f : Lp (FixedTotalSpin 1) 2 (tripleLabelProduct b)) : Prop :=
  (∀ᵐ z ∂tripleLabelProduct b, SpinScreened (labelSortedTriple b z) (f z).ofLp) ∧
  ∀ σ : Labels, ∀ᵐ q ∂SortedMeasure b, f (q, σ) = tripleSpinRelabel σ (f (q, Equiv.refl _))

/-- Screened waves satisfying the Bose relabelling relation in label coordinates. -/
def tripleBoseLabelSpace (b : Bool) : Submodule ℂ (Lp (FixedTotalSpin 1) 2 (tripleLabelProduct b)) where
  carrier := {f | boseLabelWave b f}
  zero_mem' := by
    have hz := Lp.coeFn_zero (FixedTotalSpin 1) 2 (tripleLabelProduct b)
    refine ⟨?_, fun σ => ?_⟩
    · filter_upwards [hz] with z he
      rw [he]
      intro l i
      exact screen_zero _
    · filter_upwards [ae_tripleLabelProduct_iff.mp hz σ,
        ae_tripleLabelProduct_iff.mp hz (Equiv.refl _)] with q hσ h₀
      simp only [hσ, h₀, Pi.zero_apply, map_zero]
  add_mem' {f g} hf hg := by
    have ha := Lp.coeFn_add f g
    refine ⟨?_, fun σ => ?_⟩
    · filter_upwards [hf.1, hg.1, ha] with z hf hg h
      rw [h]
      intro l i
      exact screen_add (hf l i) (hg l i)
    · filter_upwards [hf.2 σ, hg.2 σ, ae_tripleLabelProduct_iff.mp ha σ,
        ae_tripleLabelProduct_iff.mp ha (Equiv.refl _)] with q hf hg hσ h₀
      rw [hσ, h₀, Pi.add_apply, Pi.add_apply, hf, hg, map_add]
  smul_mem' c f hf := by
    have ha := Lp.coeFn_smul c f
    refine ⟨?_, fun σ => ?_⟩
    · filter_upwards [hf.1, ha] with z hf h
      rw [h]
      intro l i
      exact screen_smul c (hf l i)
    · filter_upwards [hf.2 σ, ae_tripleLabelProduct_iff.mp ha σ,
        ae_tripleLabelProduct_iff.mp ha (Equiv.refl _)] with q hf hσ h₀
      rw [hσ, h₀, Pi.smul_apply, Pi.smul_apply, hf, map_smul]


/-- The label-coordinate submodule uses the ordinary simultaneous Bose
permutation law at every label, with the exact product measure. -/
theorem mem_tripleBoseLabelSpace_iff (b : Bool)
    (f : Lp (FixedTotalSpin 1) 2 (tripleLabelProduct b)) :
    f ∈ tripleBoseLabelSpace b ↔
      (∀ᵐ z ∂tripleLabelProduct b, SpinScreened (labelSortedTriple b z) (f z).ofLp) ∧
      ∀ τ : Labels, ∀ᵐ z ∂tripleLabelProduct b,
        f (z.1, τ.trans z.2) = tripleSpinRelabel τ (f z) := by
  change boseLabelWave b f ↔ _
  constructor
  · intro h
    refine ⟨h.1, fun τ => ae_tripleLabelProduct_iff.mpr fun σ => ?_⟩
    filter_upwards [h.2 σ, h.2 (τ.trans σ)] with q hσ hτσ
    rw [hσ, hτσ, tripleSpinRelabel_trans]
  · intro h
    refine ⟨h.1, fun σ => ?_⟩
    simpa only [Equiv.trans_refl] using (ae_tripleLabelProduct_iff.mp (h.2 σ) (Equiv.refl _))

private def labelWave (b : Bool) (f : TripleSortedBoseLp b) (z : TripleLabelSpace b) :
    FixedTotalSpin 1 :=
  tripleSpinRelabel z.2 (f.val z.1)

private theorem memLp_labelWave (b : Bool) (f : TripleSortedBoseLp b) :
    MemLp (labelWave b f) 2 (tripleLabelProduct b) := by
  have hm : Measurable (labelWave b f) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact (tripleSpinRelabel σ).continuous.measurable.comp (Lp.stronglyMeasurable f.val).measurable
  exact ((Lp.memLp f.val).comp_measurePreserving (measurePreserving_label_fst b)).congr_norm
    hm.aestronglyMeasurable (ae_of_all _ fun z => ((tripleSpinRelabel z.2).norm_map _).symm)

private def labelWaveClass (b : Bool) (f : TripleSortedBoseLp b) : tripleBoseLabelSpace b := by
  let H := memLp_labelWave b f
  refine ⟨H.toLp _, ?_, fun σ => ?_⟩
  · have hs : ∀ᵐ q ∂tripleSortedBoseMeasure b, SpinScreened q.val (f.val q).ofLp := f.property
    filter_upwards [MemLp.coeFn_toLp H, (measurePreserving_label_fst b).quasiMeasurePreserving.ae hs]
      with z hz hs
    rw [hz]
    exact tripleSpinRelabel_screen z.2 hs
  · filter_upwards [ae_tripleLabelProduct_iff.mp (MemLp.coeFn_toLp H) σ,
      ae_tripleLabelProduct_iff.mp (MemLp.coeFn_toLp H) (Equiv.refl _)] with q hσ h₀
    rw [hσ, h₀]
    change tripleSpinRelabel σ (f.val q) = tripleSpinRelabel σ (tripleSpinRelabel (Equiv.refl _) (f.val q))
    rw [tripleSpinRelabel_refl]

private theorem ae_labelWaveClass (b : Bool) (f : TripleSortedBoseLp b) :
    ⇑(labelWaveClass b f).val =ᵐ[tripleLabelProduct b] labelWave b f :=
  MemLp.coeFn_toLp (memLp_labelWave b f)

private def labelWaveIsometry (b : Bool) : TripleSortedBoseLp b →ₗᵢ[ℂ] tripleBoseLabelSpace b where
  toFun := labelWaveClass b
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_labelWaveClass b (f + g), ae_labelWaveClass b f, ae_labelWaveClass b g,
      (measurePreserving_label_fst b).quasiMeasurePreserving.ae (Lp.coeFn_add f.val g.val),
      Lp.coeFn_add (labelWaveClass b f).val (labelWaveClass b g).val]
      with z hfg hf hg hs h
    change (labelWaveClass b (f + g)).val z = ((labelWaveClass b f).val + (labelWaveClass b g).val) z
    rw [hfg, h, Pi.add_apply, hf, hg]
    change tripleSpinRelabel z.2 ((f.val + g.val) z.1) = _
    rw [hs, Pi.add_apply, map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_labelWaveClass b (c • f), ae_labelWaveClass b f,
      (measurePreserving_label_fst b).quasiMeasurePreserving.ae (Lp.coeFn_smul c f.val),
      Lp.coeFn_smul c (labelWaveClass b f).val] with z hcf hf hs h
    change (labelWaveClass b (c • f)).val z = (c • (labelWaveClass b f).val) z
    rw [hcf, h, Pi.smul_apply, hf]
    change tripleSpinRelabel z.2 ((c • f.val) z.1) = _
    rw [hs, Pi.smul_apply, map_smul]
    rfl
  norm_map' f := by
    change ‖(labelWaveClass b f).val‖ = ‖f.val‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc
      _ = eLpNorm (labelWave b f) 2 (tripleLabelProduct b) :=
        eLpNorm_congr_ae (ae_labelWaveClass b f)
      _ = eLpNorm (f.val ∘ Prod.fst) 2 (tripleLabelProduct b) :=
        eLpNorm_congr_norm_ae (memLp_labelWave b f).aestronglyMeasurable
          ((Lp.memLp f.val).comp_measurePreserving (measurePreserving_label_fst b)).aestronglyMeasurable
          (ae_of_all _ fun z => (tripleSpinRelabel z.2).norm_map _)
      _ = _ := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f.val) (measurePreserving_label_fst b)


private theorem memLp_unlabelWave (b : Bool) (f : tripleBoseLabelSpace b) :
    MemLp (fun q : sortedTriplePiece b => f.val (q, Equiv.refl _)) 2 (tripleSortedBoseMeasure b) := by
  let σ : Labels := Equiv.refl _
  let μ := SortedMeasure b
  let e : sortedTriplePiece b → TripleLabelSpace b := fun q => (q, σ)
  have he : MeasurableEmbedding e := measurableEmbedding_prod_mk_right σ
  have hle : Measure.map e μ ≤ tripleLabelProduct b := by
    simp only [tripleLabelProduct, tripleLabelMeasure, Measure.prod_sum_right]
    rw [← Measure.prod_dirac]
    exact Measure.le_sum (fun p : Labels => (SortedMeasure b).prod (Measure.dirac p)) σ
  have hm := (Lp.memLp f.val).mono_measure hle
  exact (he.memLp_map_measure_iff.mp hm).smul_measure (by simp [tripleLabelMeasure_univ])

/-- The full Bose carrier on the label product is isometrically and
surjectively determined by the sorted copy with its exact pushforward measure. -/
def tripleBoseLabelEquiv (b : Bool) : TripleSortedBoseLp b ≃ₗᵢ[ℂ] tripleBoseLabelSpace b := by
  apply LinearIsometryEquiv.ofSurjective (labelWaveIsometry b)
  intro f
  let u (q : sortedTriplePiece b) : FixedTotalSpin 1 := f.val (q, Equiv.refl _)
  have H : MemLp u 2 (tripleSortedBoseMeasure b) := memLp_unlabelWave b f
  let g₀ : Lp (FixedTotalSpin 1) 2 (tripleSortedBoseMeasure b) := H.toLp u
  have hg₀ : ⇑g₀ =ᵐ[tripleSortedBoseMeasure b] u := MemLp.coeFn_toLp H
  have hf : boseLabelWave b f.val := f.property
  have hs : ∀ᵐ q ∂tripleSortedBoseMeasure b, SpinScreened q.val (g₀ q).ofLp := by
    have h₀ := ae_tripleLabelProduct_iff.mp hf.1 (Equiv.refl _)
    rw [← ae_tripleSortedBoseMeasure b] at h₀
    filter_upwards [hg₀, h₀] with q he hs
    rw [he]
    exact hs
  let g : TripleSortedBoseLp b := ⟨g₀, hs⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  change ⇑(labelWaveClass b g).val =ᵐ[tripleLabelProduct b] ⇑f.val
  refine (ae_tripleLabelProduct_iff (b := b)
    (p := fun z => (labelWaveClass b g).val z = f.val z)).mpr ?_
  intro σ
  rw [ae_tripleSortedBoseMeasure b] at hg₀
  filter_upwards [ae_tripleLabelProduct_iff.mp (ae_labelWaveClass b g) σ, hg₀, hf.2 σ]
    with q hσ hg hcov
  rw [hσ, hcov]
  change tripleSpinRelabel σ (g.val q) = tripleSpinRelabel σ (f.val (q, Equiv.refl _))
  exact congrArg (tripleSpinRelabel σ) hg

theorem ae_tripleBoseLabelEquiv (b : Bool) (f : TripleSortedBoseLp b) :
    ⇑(tripleBoseLabelEquiv b f).val =ᵐ[tripleLabelProduct b]
      fun z => tripleSpinRelabel z.2 (f.val z.1) :=
  ae_labelWaveClass b f

end QG.Scalar.Scattering.AnnularFrame
