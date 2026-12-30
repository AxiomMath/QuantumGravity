import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierEnergy
import QG.Boson.Removal.Transfer
import QG.Boson.Removal.Cost
import QG.Boson.Cone
import QG.Boson.Free
import QG.Boson.Coordinates
import QG.Scalar.Geometry.Normalization.PriorGaussianProduct
import QG.Scalar.Geometry.Normalization.PriorGaussianOccupationLaws
import QG.Recognition.Truncation

/-! Higher carrier moments on separated Cartesian shell slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Boson.Removal Canonical.BH.Calibration DifferenceProof

namespace HigherMoments

variable {p : Prior} {n : ℕ} {S : Tangent}

private def firstSlot {q : ℕ} (u : Sector (1 + q)) (rest : Modes q) : Amp :=
  fun k i => u (join (fun _ => k, fun _ => i) rest).1 (join (fun _ => k, fun _ => i) rest).2

private theorem firstSlot_exponential {q : ℕ} (f : Amp) (rest : Modes q) :
    firstSlot (exponentialSector f (1 + q)) rest =
      ((∏ i, f (rest.1 i) (rest.2 i)) / (Real.sqrt (1 + q).factorial : ℂ)) • f := by
  ext k i
  simp only [firstSlot, exponentialSector, Pi.smul_apply, smul_eq_mul, Removal.join,
    Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_one]
  ring

private theorem firstSlot_sum {q : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (f : ι → Amp) (rest : Modes q) :
    firstSlot (∑ i, a i • exponentialSector (f i) (1 + q)) rest =
      ∑ i, (a i * ((∏ j, f i (rest.1 j) (rest.2 j)) /
        (Real.sqrt (1 + q).factorial : ℂ))) • f i := by
  ext k j
  simp only [firstSlot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [exponentialSector, Removal.join, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Fin.prod_univ_one]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On every section obtained by fixing the other legs of a finite sum of
coherent shell components, the remaining one-particle amplitude stays in
the original covariance carrier. -/
theorem firstSlot_finite_coherent_span_mem {q : ℕ} {ι : Type*} [Fintype ι]
    (D : Difference p n S) (a : ι → ℂ) (f : ι → Amp) (rest : Modes q)
    (hf : ∀ i, Amplitude (f i)) (hF : ∀ i, ampLp (f i) ∈ carrier D) :
    let b := firstSlot (∑ i, a i • exponentialSector (f i) (1 + q)) rest
    Amplitude b ∧ ampLp b ∈ carrier D := by
  rw [firstSlot_sum]
  let c (i : ι) : ℂ := a i * ((∏ j, f i (rest.1 j) (rest.2 j)) / (Real.sqrt (1 + q).factorial : ℂ))
  change Amplitude (∑ i, c i • f i) ∧ ampLp (∑ i, c i • f i) ∈ _
  have hsum (s : Finset ι) : Amplitude (∑ i ∈ s, c i • f i) ∧
      ampLp (∑ i ∈ s, c i • f i) ∈ carrier D := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, ampLp_zero] using
        And.intro zero_amplitude ((carrier D).zero_mem)
    | insert i s his hs =>
      rw [Finset.sum_insert his]
      exact ⟨amplitude_add (amplitude_smul _ (hf i)) hs.1, by
        rw [ampLp_add (amplitude_smul _ (hf i)) hs.1, ampLp_smul _ (hf i)]
        exact (carrier D).add_mem ((carrier D).smul_mem _ (hF i)) hs.2⟩
  exact hsum Finset.univ

private theorem integrable_bounded_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ} (hf : Integrable f μ) (hw : Measurable w)
    {b : ℝ} (hb : ∀ x, 0 ≤ w x ∧ w x ≤ b) :
    Integrable (fun x => w x * f x) μ := by
  apply (hf.norm.const_mul b).mono' (hw.aestronglyMeasurable.mul hf.1)
  exact ae_of_all _ fun x => by
    change ‖w x * f x‖ ≤ b * ‖f x‖
    rw [norm_mul, Real.norm_of_nonneg (hb x).1]
    exact mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)

private theorem oneSlot_integral {f : Amp} (hf : Amplitude f)
    {w : Space3 → ℝ} (hw : Measurable w) {b : ℝ} (hb : ∀ k, 0 ≤ w k ∧ w k ≤ b) :
    (∫ x : Modes 1, w (x.1 0) * ‖f (x.1 0) (x.2 0)‖ ^ 2 ∂dm 1) =
      ∫ k, w k * ScalarModel.sq f k := by
  have hm : Measurable (fun x : Modes 1 => w (x.1 0)) :=
    hw.comp ((measurable_pi_apply 0).comp measurable_fst)
  have hi := integrable_bounded_weight ((modeProd_memLp (d := 1) hf).integrable_norm_pow (by decide))
    hm (fun x => hb (x.1 0))
  simp only [modeProd, Fin.prod_univ_one] at hi
  rw [dm, integral_prod _ hi]
  simp only [integral_count, ScalarModel.sq, ← Finset.mul_sum]
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).integral_comp'
    (fun k => w k * ∑ i, ‖f k i‖ ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  apply congrArg (w (k 0) * ·)
  exact Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Component))
    (fun i => ‖f (k 0) (i 0)‖ ^ 2) (fun i => ‖f (k 0) i‖ ^ 2) (fun _ => rfl)

private theorem coherentSector_firstSlot_form_bound (D : Difference p n S)
    {ω : Space3 → ℝ} {C : ℝ}
    (hbound : ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => ω k * ScalarModel.sq f k) volume ∧
        (∫ k, ω k * ScalarModel.sq f k) ≤ C * normAmp f ^ 2) :
    ∀ {q : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℂ) (f : ι → Amp),
      (∀ i, Amplitude (f i)) → (∀ i, ampLp (f i) ∈ carrier D) →
      ∀ {w : Space3 → ℝ}, Measurable w → (∃ B, ∀ k, 0 ≤ w k ∧ w k ≤ B) →
      (∀ k, w k ≤ ω k) →
      let u := ∑ i, a i • exponentialSector (f i) (1 + q)
      (∫ z : Modes 1 × Modes q, w (z.1.1 0) * ‖u (Removal.join z.1 z.2).1
          (Removal.join z.1 z.2).2‖ ^ 2 ∂(dm 1).prod (dm q)) ≤
        C * (∫ z : Modes (1 + q), ‖u z.1 z.2‖ ^ 2 ∂dm (1 + q)) := by
  intro q ι _ a f hf hF w hw hB hω u
  obtain ⟨B, hB⟩ := hB
  let U (z : Modes (1 + q)) := u z.1 z.2
  have hU : MemLp U 2 (dm (1 + q)) := by
    change MemLp (fun z : Modes (1 + q) =>
      (∑ i, a i • exponentialSector (f i) (1 + q)) z.1 z.2) 2 (dm (1 + q))
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact memLp_finsetSum _ fun i _ =>
      (sector_memLp (exponential_valid (hf i) (1 + q))).const_smul (a i)
  let L (z : Modes 1 × Modes q) := ‖U (Removal.join z.1 z.2)‖ ^ 2
  let W (z : Modes 1 × Modes q) := w (z.1.1 0)
  have hL : Integrable L ((dm 1).prod (dm q)) :=
    (hU.comp_measurePreserving (join_preserving 1 q)).integrable_norm_pow (by decide)
  have hW : Measurable W := hw.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst))
  have hI := integrable_bounded_weight hL hW (fun z => hB (z.1.1 0))
  have honemode (rest : Modes q) :
      (∫ z : Modes 1, W (z, rest) * L (z, rest) ∂dm 1) ≤
        C * (∫ z : Modes 1, L (z, rest) ∂dm 1) := by
    let b := firstSlot u rest
    obtain ⟨hb, hbC⟩ := firstSlot_finite_coherent_span_mem D a f rest hf hF
    have hpoint (z : Modes 1) : L (z, rest) = ‖b (z.1 0) (z.2 0)‖ ^ 2 := by
      have hsp : (fun _ : Fin 1 => z.1 0) = z.1 := funext fun i => congrArg z.1 (Subsingleton.elim _ _)
      have hss : (fun _ : Fin 1 => z.2 0) = z.2 := funext fun i => congrArg z.2 (Subsingleton.elim _ _)
      simp only [L, U, b, firstSlot, hsp, hss]
    simp_rw [hpoint]
    change (∫ z : Modes 1, w (z.1 0) * ‖b (z.1 0) (z.2 0)‖ ^ 2 ∂dm 1) ≤ _
    rw [oneSlot_integral hb hw hB]
    have hbase := oneSlot_integral hb (w := fun _ => 1) measurable_const (b := 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
    simp only [one_mul] at hbase
    rw [hbase]
    have hsq : Integrable (ScalarModel.sq b) volume :=
      integrable_finsetSum _ (fun i _ => Recognition.sqInt (hb.1 i))
    have hreal : (∫ k, ScalarModel.sq b k) = normAmp b ^ 2 := by
      rw [← pairSelfRe hb]
      simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_re]
      rfl
    rw [hreal]
    refine (integral_mono (integrable_bounded_weight hsq hw hB) (hbound hb hbC).1
      (fun k => mul_le_mul_of_nonneg_right (hω k) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
        (hbound hb hbC).2
  change (∫ z, W z * L z ∂(dm 1).prod (dm q)) ≤ C * (∫ z, ‖U z‖ ^ 2 ∂dm (1 + q))
  have hJoin : MeasurePreserving (joinEquiv 1 q) ((dm 1).prod (dm q)) (dm (1 + q)) := by
    rw [show ⇑(joinEquiv 1 q) = Function.uncurry (@Removal.join 1 q) from
      funext fun z => joinEquiv_apply z]
    exact join_preserving 1 q
  rw [← hJoin.integral_comp' (fun z => ‖U z‖ ^ 2)]
  simp only [joinEquiv_apply]
  change (∫ z, W z * L z ∂(dm 1).prod (dm q)) ≤ C * (∫ z, L z ∂(dm 1).prod (dm q))
  rw [integral_prod_symm _ hI, integral_prod_symm _ hL, ← integral_const_mul]
  exact integral_mono hI.integral_prod_right (hL.integral_prod_right.const_mul _) honemode

private def modePermutation {q : ℕ} (σ : Equiv.Perm (Fin q)) : Modes q ≃ᵐ Modes q :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm)

private theorem modePermutation_apply {q : ℕ} (σ : Equiv.Perm (Fin q)) (x : Modes q) :
    modePermutation σ x = (x.1 ∘ σ, x.2 ∘ σ) := by
  have h (α : Type) [MeasurableSpace α] (y : Fin q → α) :
      (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) y = y ∘ σ := by
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  exact Prod.ext (h Space3 x.1) (h Component x.2)

private theorem modePermutation_preserving {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    MeasurePreserving (modePermutation σ) (dm q) (dm q) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm
  have hs : MeasurePreserving e (Measure.count : Measure (Spins q)) Measure.count := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun a => ?_⟩
    rw [e.map_apply, show (e ⁻¹' {a}) = {e.symm a} by
      ext b
      exact e.toEquiv.eq_symm_apply.symm]
    simp
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin q => Space3) σ.symm).prod hs

private theorem clip_sum_le {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Recognition.clip B (∑ i, a i) ≤ ∑ i, Recognition.clip B (a i) := by
  classical
  by_cases h : ∃ i, B ≤ a i
  · obtain ⟨i, hi⟩ := h
    have he : Recognition.clip B (a i) = B := by
      rw [Recognition.clip, min_eq_right hi, max_eq_right hB]
    calc
      _ ≤ B := Recognition.clipLe hB _
      _ = Recognition.clip B (a i) := he.symm
      _ ≤ _ := Finset.single_le_sum (fun j _ => Recognition.clipNonneg B (a j))
        (Finset.mem_univ i)
  · have hlt (i : ι) : a i < B := lt_of_not_ge (fun hi => h ⟨i, hi⟩)
    simp_rw [fun i => Recognition.clipEq (ha i) (hlt i).le]
    exact Recognition.clipLtId (Finset.sum_nonneg fun i _ => ha i) B

private theorem coherentSector_totalClip_form_bound (D : Difference p n S)
    {ω : Space3 → ℝ} (hωm : Measurable ω) (hω : ∀ k, 0 ≤ ω k) {C : ℝ}
    (hbound : ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => ω k * ScalarModel.sq f k) volume ∧
        (∫ k, ω k * ScalarModel.sq f k) ≤ C * normAmp f ^ 2) :
    ∀ {q : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℂ) (f : ι → Amp),
      (∀ i, Amplitude (f i)) → (∀ i, ampLp (f i) ∈ carrier D) →
      ∀ {B : ℝ}, 0 ≤ B →
      let u := ∑ i, a i • exponentialSector (f i) q
      (∫ z : Modes q, Recognition.clip B (∑ i, ω (z.1 i)) * ‖u z.1 z.2‖ ^ 2 ∂dm q)
        ≤ (q : ℝ) * (C) * (∫ z : Modes q, ‖u z.1 z.2‖ ^ 2 ∂dm q) := by
  let hfirst := @coherentSector_firstSlot_form_bound p n S D ω C hbound
  intro q
  cases q with
  | zero =>
      intros
      simp [Recognition.clip, min_eq_left (by assumption : (0 : ℝ) ≤ _)]
  | succ q =>
      intro ι _ a f hf hF B hB
      rw [Nat.add_comm q 1]
      intro u
      let U (z : Modes (1 + q)) := u z.1 z.2
      let w (k : Space3) := Recognition.clip B (ω k)
      let l (i : Fin (1 + q)) (z : Modes (1 + q)) := w (z.1 i) * ‖U z‖ ^ 2
      have hw : Measurable w := measurable_const.max (hωm.min measurable_const)
      have hU : MemLp U 2 (dm (1 + q)) := by
        dsimp only [U, u]
        simp only [Finset.sum_apply, Pi.smul_apply]
        exact memLp_finsetSum _ fun i _ =>
          (sector_memLp (exponential_valid (hf i) (1 + q))).const_smul (a i)
      have hN : Integrable (fun z => ‖U z‖ ^ 2) (dm (1 + q)) := hU.integrable_norm_pow (by decide)
      have hli (i : Fin (1 + q)) : Integrable (l i) (dm (1 + q)) :=
        integrable_bounded_weight hN (hw.comp ((measurable_pi_apply i).comp measurable_fst))
          (fun z => ⟨Recognition.clipNonneg _ _, Recognition.clipLe hB _⟩)
      have h0 : (∫ z, l 0 z ∂dm (1 + q)) ≤
          C * ∫ z, ‖U z‖ ^ 2 ∂dm (1 + q) := by
        have hJoin : MeasurePreserving (joinEquiv 1 q) ((dm 1).prod (dm q)) (dm (1 + q)) := by
          rw [show ⇑(joinEquiv 1 q) = Function.uncurry (@Removal.join 1 q) from
            funext fun z => joinEquiv_apply z]
          exact join_preserving 1 q
        rw [← hJoin.integral_comp' (l 0)]
        have h := hfirst (q := q) a f hf hF hw
          ⟨B, fun k => ⟨Recognition.clipNonneg _ _, Recognition.clipLe hB _⟩⟩
          (fun k => Recognition.clipLtId (hω k) B)
        convert h using 2
        funext z
        simp only [l, U, joinEquiv_apply, Removal.join]
        rw [show (0 : Fin (1 + q)) = Fin.castAdd q (0 : Fin 1) from rfl, Fin.append_left]
      have hall (i : Fin (1 + q)) : (∫ z, l i z ∂dm (1 + q)) = ∫ z, l 0 z ∂dm (1 + q) := by
        let σ := Equiv.swap (0 : Fin (1 + q)) i
        rw [← (modePermutation_preserving σ).integral_comp' (l 0)]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          simp only [l, modePermutation_apply, Function.comp_apply, σ, Equiv.swap_apply_left]
          congr 2
          dsimp only [U, u]
          simp only [Finset.sum_apply, Pi.smul_apply, exponentialSector, Function.comp_apply]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [Equiv.prod_comp (Equiv.swap (0 : Fin (1+q)) i)
            (fun k => f j (z.1 k) (z.2 k))]
      let A (z : Modes (1 + q)) := Recognition.clip B (∑ i, ω (z.1 i)) * ‖U z‖ ^ 2
      have hm : Measurable (fun z : Modes (1 + q) => Recognition.clip B (∑ i, ω (z.1 i))) := by
        have hs : Measurable (fun z : Modes (1 + q) => ∑ i, ω (z.1 i)) :=
          Finset.measurable_fun_sum _ fun i _ => hωm.comp ((measurable_pi_apply i).comp measurable_fst)
        exact measurable_const.max (hs.min measurable_const)
      have hA : Integrable A (dm (1 + q)) := integrable_bounded_weight hN hm
        (fun z => ⟨Recognition.clipNonneg _ _, Recognition.clipLe hB _⟩)
      change (∫ z, A z ∂dm (1 + q)) ≤ ((1 + q : ℕ) : ℝ) * (C) *
        (∫ z, ‖U z‖ ^ 2 ∂dm (1 + q))
      calc
        _ ≤ ∫ z, ∑ i, l i z ∂dm (1 + q) := by
          apply integral_mono hA (integrable_finsetSum _ fun i _ => hli i)
          intro z
          simp only [A, l, w, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (clip_sum_le hB _ fun i => hω (z.1 i)) (sq_nonneg _)
        _ = ((1 + q : ℕ) : ℝ) * (∫ z, l 0 z ∂dm (1 + q)) := by
          rw [integral_finsetSum _ fun i _ => hli i]
          simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)

open Recognition

private def modeWave {H : Hilbert} (F : Fock H ħ) (q : ℕ) (v : H.E)
    (z : Modes q) : ℂ := F.wave q v z.1 z.2

private theorem modeWave_mem {H : Hilbert} (F : Fock H ħ) (q : ℕ) (v : H.E) :
    MemLp (modeWave F q v) 2 (dm q) := sector_memLp (F.valid q v)

private theorem modeWave_add {H : Hilbert} (F : Fock H ħ) (q : ℕ) (v w : H.E) :
    modeWave F q (v + w) =ᵐ[dm q] modeWave F q v + modeWave F q w := by
  let B : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (B.wave_add q v w)] with z h
  exact congrFun h z.2

private theorem modeWave_smul {H : Hilbert} (F : Fock H ħ) (q : ℕ) (c : ℂ) (v : H.E) :
    modeWave F q (c • v) =ᵐ[dm q] c • modeWave F q v := by
  let B : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (B.wave_smul q c v)] with z h
  exact congrFun h z.2

private theorem modeWave_sum {H : Hilbert} (F : Fock H ħ) (q : ℕ)
    {ι : Type*} (s : Finset ι) (v : ι → H.E) :
    modeWave F q (∑ i ∈ s, v i) =ᵐ[dm q] ∑ i ∈ s, modeWave F q (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa using modeWave_smul F q 0 (0 : H.E)
  | insert i s hi h =>
      simp only [Finset.sum_insert hi]
      exact (modeWave_add F q _ _).trans (EventuallyEq.rfl.add h)

private theorem modeWave_norm_le {H : Hilbert} (F : Fock H ħ) (q : ℕ) (v : H.E) :
    ‖sqRep (dm q) (modeWave F q v)‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [sqNorm (modeWave_mem F q v), show (∫ z, ‖modeWave F q v z‖ ^ 2 ∂dm q) =
    (sectorInner (F.wave q v) (F.wave q v)).re from sector_integral_sq (F.valid q v)]
  have hs : HasSum (fun j => (sectorInner (F.wave j v) (F.wave j v)).re) (‖v‖ ^ 2) := by
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using Complex.hasSum_re (F.inner v v)
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum q fun j _ => by
    rw [← sector_integral_sq (F.valid j v)]
    exact integral_nonneg fun _ => sq_nonneg _

private theorem sqRep_eq_of_ae {q : ℕ} {u v : Modes q → ℂ}
    (hu : MemLp u 2 (dm q)) (hv : MemLp v 2 (dm q)) (h : u =ᵐ[dm q] v) :
    sqRep (dm q) u = sqRep (dm q) v :=
  Lp.ext ((sqCoe hu).trans (h.trans (sqCoe hv).symm))

private def weightedModeWave {H : Hilbert} (F : Fock H ħ) (q : ℕ)
    {m : Modes q → ℂ} (hm : IsBoundedBorel m) : H.E →L[ℂ] Lp ℂ 2 (dm q) := by
  let C := (bbBound hm).choose
  have hC := (bbBound hm).choose_spec.1
  have hbound := (bbBound hm).choose_spec.2
  let T : H.E →ₗ[ℂ] Lp ℂ 2 (dm q) := {
    toFun v := sqRep (dm q) (m * modeWave F q v)
    map_add' v w := by
      rw [← sqAdd (bbTimes hm (modeWave_mem F q v)) (bbTimes hm (modeWave_mem F q w))]
      apply sqRep_eq_of_ae (bbTimes hm (modeWave_mem F q (v + w)))
        ((bbTimes hm (modeWave_mem F q v)).add (bbTimes hm (modeWave_mem F q w)))
      filter_upwards [modeWave_add F q v w] with z hz
      simp only [Pi.mul_apply, Pi.add_apply] at hz ⊢
      rw [hz, mul_add]
    map_smul' c v := by
      change sqRep (dm q) (m * modeWave F q (c • v)) = _
      rw [RingHom.id_apply, ← sqSmul c (bbTimes hm (modeWave_mem F q v))]
      apply sqRep_eq_of_ae (bbTimes hm (modeWave_mem F q (c • v)))
        ((bbTimes hm (modeWave_mem F q v)).const_smul c)
      filter_upwards [modeWave_smul F q c v] with z hz
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
      rw [hz]
      ring }
  refine T.mkContinuous C fun v => ?_
  exact (sqBound (bbTimes hm (modeWave_mem F q v)) (modeWave_mem F q v)
    le_rfl hC (fun z => by
      simp only [Pi.mul_apply, norm_mul]
      gcongr
      exact hbound z)).trans (mul_le_mul_of_nonneg_left (modeWave_norm_le F q v) hC)

private theorem weightedModeWave_apply {H : Hilbert} (F : Fock H ħ) (q : ℕ)
    {m : Modes q → ℂ} (hm : IsBoundedBorel m) (v : H.E) :
    weightedModeWave F q hm v = sqRep (dm q) (m * modeWave F q v) := rfl

private theorem carrierSector_totalClip_form_bound (D : Difference p n S)
    {ω : Space3 → ℝ} (hωm : Measurable ω) (hω : ∀ k, 0 ≤ ω k) {C : ℝ}
    (hbound : ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => ω k * ScalarModel.sq f k) volume ∧
        (∫ k, ω k * ScalarModel.sq f k) ≤ C * normAmp f ^ 2) :
    ∀ {H : Hilbert} (F : Fock H ħ) (q : ℕ) {v : H.E},
      v ∈ fockCarrier F (carrier D) → ∀ {B : ℝ}, 0 ≤ B →
      (∫ z : Modes q, clip B (∑ i, ω (z.1 i)) * ‖modeWave F q v z‖ ^ 2 ∂dm q)
        ≤ (q : ℝ) * (C) * (∫ z : Modes q, ‖modeWave F q v z‖ ^ 2 ∂dm q) := by
  let hspan := @coherentSector_totalClip_form_bound p n S D ω hωm hω C hbound
  intro H F q v hv B hB
  let e (z : Modes q) := (∑ i, ω (z.1 i))
  have he : Measurable e := Finset.measurable_fun_sum _ fun i _ =>
    hωm.comp ((measurable_pi_apply i).comp measurable_fst)
  let g := clippedRoot B ∘ e
  have hg : IsBoundedBorel g := by
    obtain ⟨b, hb⟩ := (clippedBB hB).2
    exact ⟨(clippedBB hB).1.comp he, b, fun z => hb (e z)⟩
  let A := weightedModeWave F q hg
  let K := weightedModeWave F q (bbOne (X := Modes q))
  have hA (u : H.E) : ‖A u‖ ^ 2 =
      ∫ z, clip B (e z) * ‖modeWave F q u z‖ ^ 2 ∂dm q := by
    rw [weightedModeWave_apply, sqNorm (bbTimes hg (modeWave_mem F q u))]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [Pi.mul_apply, norm_mul, mul_pow, g, Function.comp_apply]
      rw [clippedRoot, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (clipNonneg _ _)]
  have hK (u : H.E) : ‖K u‖ ^ 2 = ∫ z, ‖modeWave F q u z‖ ^ 2 ∂dm q := by
    rw [weightedModeWave_apply, one_mul, sqNorm (modeWave_mem F q u)]
  let price := (q : ℝ) * (C)
  let good := {u : H.E | ‖A u‖ ^ 2 ≤ price * ‖K u‖ ^ 2}
  have hclosed : IsClosed good := isClosed_le
    (A.continuous.norm.pow 2) (continuous_const.mul (K.continuous.norm.pow 2))
  rw [← hA v, ← hK v]
  change v ∈ good
  let gens : Set H.E := {u | ∃ f : Amp, Amplitude f ∧ ampLp f ∈ carrier D ∧ u = F.expVec f}
  let span := Submodule.span ℂ gens
  have hv' : v ∈ closure (span : Set H.E) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hv
  have hsubset : (span : Set H.E) ⊆ good := by
    rintro u hu
    obtain ⟨d, a, y, rfl⟩ := Submodule.mem_span_set'.mp hu
    choose f hf hF hy using fun i : Fin d => (y i).property
    have hmatch : modeWave F q (∑ i, a i • (y i : H.E)) =ᵐ[dm q]
        (fun z => (∑ i, a i • exponentialSector (f i) q) z.1 z.2) := by
      refine (modeWave_sum F q Finset.univ _).trans ?_
      have hi (i : Fin d) : modeWave F q (a i • (y i : H.E)) =ᵐ[dm q]
          (fun z => a i * exponentialSector (f i) q z.1 z.2) := by
        rw [hy i]
        refine (modeWave_smul F q _ _).trans ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (F.exponential (f i) (hf i) q)]
          with z hz
        change a i * F.wave q (F.expVec (f i)) z.1 z.2 = _
        rw [hz]
      filter_upwards [ae_all_iff.2 hi] with z hz
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hz]
    show ‖A _‖ ^ 2 ≤ price * ‖K _‖ ^ 2
    rw [hA, hK]
    let u := ∑ i, a i • exponentialSector (f i) q
    have hfirst : (∫ z, clip B (e z) * ‖modeWave F q (∑ i, a i • (y i : H.E)) z‖ ^ 2 ∂dm q) =
        ∫ z, clip B (e z) * ‖u z.1 z.2‖ ^ 2 ∂dm q := by
      apply integral_congr_ae
      exact hmatch.mono fun z hz => congrArg (fun zc : ℂ => clip B (e z) * ‖zc‖ ^ 2) hz
    have hsecond : (∫ z, ‖modeWave F q (∑ i, a i • (y i : H.E)) z‖ ^ 2 ∂dm q) =
        ∫ z, ‖u z.1 z.2‖ ^ 2 ∂dm q := by
      apply integral_congr_ae
      exact hmatch.mono fun _ hz => congrArg (fun zc : ℂ => ‖zc‖ ^ 2) hz
    rw [hfirst, hsecond]
    exact hspan a f hf hF hB
  exact (closure_minimal hsubset hclosed) hv'

private theorem carrierSector_sum_form_bound (D : Difference p n S)
    {ω : Space3 → ℝ} (hωm : Measurable ω) (hω : ∀ k, 0 ≤ ω k) {C : ℝ}
    (hbound : ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => ω k * ScalarModel.sq f k) volume ∧
        (∫ k, ω k * ScalarModel.sq f k) ≤ C * normAmp f ^ 2) :
    ∀ {H : Hilbert} (F : Fock H ħ) (q : ℕ) {v : H.E},
      v ∈ fockCarrier F (carrier D) →
      (∫⁻ z : Modes q, ENNReal.ofReal ((∑ i, ω (z.1 i)) * ‖F.wave q v z.1 z.2‖ ^ 2) ∂dm q)
        ≤ ENNReal.ofReal ((q : ℝ) * (C) *
          (sectorInner (F.wave q v) (F.wave q v)).re) := by
  intro H F q v hv
  let e (z : Modes q) := (∑ i, ω (z.1 i))
  let w (z : Modes q) := ‖modeWave F q v z‖ ^ 2
  have he : Measurable e := Finset.measurable_fun_sum _ fun i _ =>
    hωm.comp ((measurable_pi_apply i).comp measurable_fst)
  have hp (z : Modes q) : 0 ≤ e z := Finset.sum_nonneg fun i _ => hω (z.1 i)
  have hw : Integrable w (dm q) := (modeWave_mem F q v).integrable_norm_pow (by decide)
  have hw' (z : Modes q) : 0 ≤ w z := sq_nonneg _
  let u (b : ℕ) (z : Modes q) := ENNReal.ofReal (clip b (e z) * w z)
  have hI (b : ℕ) : Integrable (fun z => clip b (e z) * w z) (dm q) :=
    integrable_bounded_weight hw (by unfold clip; fun_prop) fun z =>
      ⟨clipNonneg _ _, clipLe (Nat.cast_nonneg b) _⟩
  have hMono : Monotone u := by
    intro b d h z
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (max_le_max le_rfl (min_le_min le_rfl (Nat.cast_le.mpr h))) (hw' z))
  have hmeas (b : ℕ) : AEMeasurable (u b) (dm q) := (hI b).aemeasurable.ennreal_ofReal
  have hSup (z : Modes q) : (⨆ b, u b z) = ENNReal.ofReal (e z * w z) := by
    apply le_antisymm
    · exact iSup_le fun b => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (clipLtId (hp z) _) (hw' z))
    · obtain ⟨b, hb⟩ := exists_nat_ge (e z)
      exact (le_iSup (fun b => u b z) b).trans_eq' (by dsimp [u]; rw [clipEq (hp z) hb])
  change (∫⁻ z, ENNReal.ofReal (e z * w z) ∂dm q) ≤ _
  simp_rw [← hSup]
  rw [lintegral_iSup' hmeas (ae_of_all _ fun z _ _ h => hMono h z), ← sector_integral_sq (F.valid q v)]
  refine iSup_le fun b => ?_
  rw [show u b = fun z => ENNReal.ofReal (clip b (e z) * w z) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (hI b) (ae_of_all _ fun z => mul_nonneg (clipNonneg _ _) (hw' z))]
  exact ENNReal.ofReal_le_ofReal (carrierSector_totalClip_form_bound D hωm hω hbound F q hv (Nat.cast_nonneg b))

private theorem pack_modeMoment {H : Hilbert} (F : Fock H ħ) (v : H.E)
    (E : ∀ q, Shell q → ℝ) (hm : ∀ q, Measurable (E q)) (hp : ∀ q k, 0 ≤ E q k) :
    (∑' i : WaveIndex, ∫⁻ k, ENNReal.ofReal (E i.1 k)
      ∂(Recognition.weight (waveMeasure i) (fun k => F.wave i.1 v k i.2))) =
      ∑' q, ∫⁻ z : Modes q, ENNReal.ofReal (E q z.1 * ‖modeWave F q v z‖ ^ 2) ∂dm q := by
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun q => ?_
  have hprod : AEMeasurable (fun z : Modes q =>
      ENNReal.ofReal (E q z.1 * ‖modeWave F q v z‖ ^ 2)) (dm q) :=
    (((hm q).comp measurable_fst).aemeasurable.mul
      ((modeWave_mem F q v).aestronglyMeasurable.norm.pow 2).aemeasurable).ennreal_ofReal
  change _ = ∫⁻ z : Modes q, ENNReal.ofReal (E q z.1 * ‖modeWave F q v z‖ ^ 2)
    ∂(volume.prod Measure.count)
  rw [lintegral_prod_symm _ hprod, lintegral_count]
  refine tsum_congr fun j => ?_
  let density (k : Shell q) := ENNReal.ofReal (‖F.wave q v k j‖ ^ 2)
  have hDensity : AEMeasurable density (volume : Measure (Shell q)) :=
    (((F.valid q v).1 j).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  change (∫⁻ k, ENNReal.ofReal (E q k) ∂(volume.withDensity density)) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hDensity (hm q).aemeasurable.ennreal_ofReal]
  refine lintegral_congr fun k => ?_
  simp only [Pi.mul_apply, modeWave, density, ENNReal.ofReal_mul (hp q k), mul_comm]


private theorem carrier_particle_energy_pow (D : Difference p n S) (m : ℕ)
    {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Amp}, Amplitude f → ampLp f ∈ carrier D →
      Integrable (fun k => (ħ * ‖k‖) ^ (2 * m + 1) * ScalarModel.sq f k) volume ∧
      (∫ k, (ħ * ‖k‖) ^ (2 * m + 1) * ScalarModel.sq f k) ≤ C * normAmp f ^ 2 := by
  obtain ⟨C,hC,h⟩ := carrier_energy_bound D m
  refine ⟨ħ ^ (2 * m + 1) * C ^ 2, by positivity, fun {f} hf hF => ?_⟩
  let a := xWeight m (toEnergy units f)
  obtain ⟨ha,hn⟩ := h hf hF
  have hSq (k : Space3) : ScalarModel.sq a k = bracket k ^ (2 * m) * (‖k‖ * ScalarModel.sq f k) := by
    simp only [a, ScalarModel.sq, xWeight, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    change (bracket k ^ m) ^ 2 * ((Real.sqrt (1 * ‖k‖)) ^ 2 * ∑ i, ‖f k i‖ ^ 2) = _
    rw [one_mul, Real.sq_sqrt (norm_nonneg _), ← pow_mul, Nat.mul_comm m 2]
  have hI : Integrable (ScalarModel.sq a) volume :=
    integrable_finsetSum _ (fun i _ => Recognition.sqInt (ha.1 i))
  have hReal : (∫ k, ScalarModel.sq a k) = normAmp a ^ 2 := by
    rw [← pairSelfRe ha]
    simp only [pairAmp, ScalarModel.sq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      integral_complex_ofReal, Complex.ofReal_re, a]
  let w (k : Space3) := (ħ * ‖k‖) ^ (2 * m + 1) * ScalarModel.sq f k
  have hpoint (k : Space3) : w k ≤ ħ ^ (2 * m + 1) * ScalarModel.sq a k := by
    have hbr : ‖k‖ ≤ bracket k := by
      rw [bracket, Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    have h := pow_le_pow_left₀ (norm_nonneg k) hbr (2 * m)
    have hm := mul_le_mul_of_nonneg_right h
      (show 0 ≤ ‖k‖ * ScalarModel.sq f k from mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc
      _ = ħ ^ (2 * m + 1) * (‖k‖ ^ (2 * m) * (‖k‖ * ScalarModel.sq f k)) := by
        dsimp only [w]
        rw [mul_pow, pow_succ]
        ring
      _ ≤ ħ ^ (2 * m + 1) * (bracket k ^ (2 * m) * (‖k‖ * ScalarModel.sq f k)) :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg hħ _)
      _ = _ := by rw [hSq]
  have hwI : Integrable w volume := by
    apply (hI.const_mul (ħ ^ (2 * m + 1))).mono' _ (ae_of_all _ fun k => ?_)
    · have hFInt : Integrable (ScalarModel.sq f) volume :=
        integrable_finsetSum _ fun i _ => Recognition.sqInt (hf.1 i)
      exact ((continuous_norm.const_mul ħ).pow _).aestronglyMeasurable.mul hFInt.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (show 0 ≤ w k by dsimp only [w]; unfold ScalarModel.sq; positivity)]
      exact hpoint k
  refine ⟨hwI, (integral_mono hwI (hI.const_mul _) hpoint).trans ?_⟩
  rw [integral_const_mul, hReal, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn _) (pow_nonneg hħ _)

private theorem sum_pow_le_card_pow_mul_sum {q : ℕ}
    (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (m : ℕ) :
    (∑ i, x i) ^ (m + 1) ≤ (q : ℝ) ^ (m + 1) * (∑ i, x i ^ (m + 1)) := by
  cases q with
  | zero => simp
  | succ q =>
      obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (q+1))) x Finset.univ_nonempty
      have hsum : (∑ j, x j) ≤ (q+1 : ℕ) * x i := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum fun j hj => hmax j hj : (∑ j, x j) ≤ ∑ _ : Fin (q+1), x i)
      calc
        _ ≤ (((q+1 : ℕ) : ℝ) * x i) ^ (m+1) :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hx i) hsum _
        _ = ((q+1 : ℕ) : ℝ) ^ (m+1) * x i ^ (m+1) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => pow_nonneg (hx j) _) hi) (by positivity)

/-- Every odd integer free-energy moment on the completed carrier is
bounded by a higher integer occupation moment. Zero occupation gives zero
physical energy, with one constant for all occupation sectors. -/
theorem carrier_freeEnergy_pow_le_number_pow (D : Difference p n S) (m : ℕ)
    {ħ : ℝ} (hħ : 0 ≤ ħ) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (F : Fock H ħ) {v : H.E},
      v ∈ fockCarrier F (carrier D) →
      (∫⁻ e, ENNReal.ofReal (e ^ (2 * m + 1)) ∂F.energy.law v) ≤
        ENNReal.ofReal C * ∫⁻ n, ENNReal.ofReal (n ^ (2 * m + 2)) ∂F.number.law v := by
  let ω (k : Space3) := (ħ * ‖k‖) ^ (2 * m + 1)
  obtain ⟨C,hC,hParticle⟩ := carrier_particle_energy_pow D m hħ
  have hωm : Measurable ω := by dsimp only [ω]; fun_prop
  have hω (k : Space3) : 0 ≤ ω k := by dsimp only [ω]; positivity
  refine ⟨C,hC,?_⟩
  intro H F v hv
  have hE (q : ℕ) : Measurable (fun k : Shell q => ((freeTotal ħ k).1) ^ (2 * m + 1)) :=
    (measurable_fst.comp ((ShellObservable.charge ħ).measurable q)).pow_const _
  have hp (q : ℕ) (k : Shell q) : 0 ≤ (freeTotal ħ k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun i _ => mul_nonneg hħ (norm_nonneg (k i))
  rw [fock_energy_shellMoment F v (g := fun e => ENNReal.ofReal (e ^ (2 * m + 1)))
      ((measurable_id.pow_const _).ennreal_ofReal),
    pack_modeMoment F v _ hE (fun q k => pow_nonneg (hp q k) _),
    fock_number_shellMoment F v (g := fun e => ENNReal.ofReal (e ^ (2 * m + 2)))
      ((measurable_id.pow_const _).ennreal_ofReal),
    pack_modeMoment F v (fun q _ => (q : ℝ) ^ (2 * m + 2)) (fun _ => measurable_const)
      (fun q _ => pow_nonneg (Nat.cast_nonneg q) _), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  let e (z : Modes q) := (freeTotal ħ z.1).1
  let W (z : Modes q) := ‖modeWave F q v z‖ ^ 2
  let P : ℝ := (q : ℝ) ^ (2 * m + 1)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hm (z : Modes q) : e z ^ (2 * m + 1) ≤ P * ∑ i, ω (z.1 i) := by
    dsimp only [e]
    rw [freeTotal_time]
    exact sum_pow_le_card_pow_mul_sum (fun i => ħ * ‖z.1 i‖)
      (fun i => mul_nonneg hħ (norm_nonneg _)) (2 * m)
  have hI := carrierSector_sum_form_bound D hωm hω hParticle F q hv
  have hW := (modeWave_mem F q v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hJ : (∫⁻ z : Modes q, ENNReal.ofReal ((q : ℝ) ^ (2 * m + 2) * W z) ∂dm q) =
      ENNReal.ofReal ((q : ℝ) ^ (2 * m + 2) * (sectorInner (F.wave q v) (F.wave q v)).re) := by
    rw [← sector_integral_sq (F.valid q v)]
    change _ = ENNReal.ofReal ((q : ℝ) ^ (2 * m + 2) * ∫ z, W z ∂dm q)
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hW.const_mul _)
      (ae_of_all _ fun _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (sq_nonneg _))]
  rw [hJ, ← ENNReal.ofReal_mul hC]
  change (∫⁻ z, ENNReal.ofReal (e z ^ (2 * m + 1) * W z) ∂dm q) ≤ _
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (P * ((∑ i, ω (z.1 i)) * W z)) ∂dm q := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hm z) (sq_nonneg _))
    _ = ENNReal.ofReal P * ∫⁻ z : Modes q, ENNReal.ofReal ((∑ i, ω (z.1 i)) * W z) ∂dm q := by
      simp_rw [ENNReal.ofReal_mul hP]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal P * ENNReal.ofReal ((q : ℝ) * C * (sectorInner (F.wave q v) (F.wave q v)).re) :=
      mul_le_mul_of_nonneg_left hI zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hP]
      congr 1
      dsimp only [P]
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
      ring

end HigherMoments

export HigherMoments (carrier_freeEnergy_pow_le_number_pow)

end QG.Scalar.Geometry.PriorGaussian
