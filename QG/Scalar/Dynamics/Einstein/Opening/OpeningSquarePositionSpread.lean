import QG.Scalar.Integration.LocalTests.RegisteredTransferGraph

/-! Fourier transfer for the squared momentum norm capped on the opening energy band. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Scalar.Integration.RegisteredNearby
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private delayToShell_inner from QG.Scalar.Scattering.Delay.DelaySectorFourier
open private pairFourier_density pairFourier_pairing from QG.Scalar.Scattering.Delay.FieldPairFourier
open private fieldPositionMultiplier fieldPositionMultiplier_ae fieldPositionPairArgument
  from QG.Scalar.Scattering.Delay.FieldPositionClose

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {n : ℕ}

local notation "P" => Position n
local notation "vol" => (volume : Measure P)
local notation "H" => Lp ℂ 2 vol

/-- The output Fourier wave is supported in the open energy neighbourhood
of any measurable energy set supporting the input Fourier wave. -/
private def SquareFourierSpread (e : P → ℝ) (w : ℝ) (A : H →L[ℂ] H) : Prop :=
  ∀ {t : Set ℝ}, MeasurableSet t → ∀ v : H,
    (∀ᵐ z ∂vol, (𝓕 v : H) z ≠ 0 → e z ∈ t) →
    ∀ᵐ z ∂vol, (𝓕 (A v) : H) z ≠ 0 → ∃ y ∈ t, |e z - y| < w

/-- If every shift in the Fourier density changes the energy by less than
`w`, the relative position multiplier has strict energy spread `w`. -/
private theorem square_pair_spread (e : P → ℝ) (hE : Measurable e) (g : Bump) {w : ℝ}
    (S : Space3 → P) (hS : Measurable S) (L : P → Space3)
    (had : ∀ r z, ⟪S r, z⟫_ℝ = ⟪r, L z⟫_ℝ) (A : H →L[ℂ] H)
    (hA : ∀ u, ⇑(A u) =ᵐ[vol] fun z => (g.g (L z) : ℂ) * u z)
    (hd : ∀ r, pairFourier_density g r ≠ 0 → ∀ z, |e z - e (z - S r)| < w) :
    SquareFourierSpread e w A := by
  intro t ht v hv
  let O := {x : ℝ | ∃ y ∈ t, |x - y| < w}
  have hO : IsOpen O := by
    have he : O = ⋃ y ∈ t, Metric.ball y w := by
      ext x
      simp only [O, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]
    rw [he]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let T := e ⁻¹' t
  let B := (e ⁻¹' O)ᶜ
  have hT : MeasurableSet T := ht.preimage hE
  have hB : MeasurableSet B := (hO.measurableSet.preimage hE).compl
  let F := Lp.fourierTransformₗᵢ P ℂ
  let u := F v
  let a := F (A v)
  let U := T.indicator ⇑u
  let W := B.indicator ⇑a
  have hUm : Measurable U := (Lp.stronglyMeasurable u).measurable.indicator hT
  have hWm : Measurable W := (Lp.stronglyMeasurable a).measurable.indicator hB
  have hU : ⇑u =ᵐ[vol] U := by
    filter_upwards [hv] with z hz
    change u z = T.indicator ⇑u z
    by_cases htz : z ∈ T
    · rw [indicator_of_mem htz]
    · rw [indicator_of_notMem htz]
      by_contra hne
      exact htz (hz hne)
  let hMem := (Lp.memLp a).indicator hB.nullMeasurableSet
  let cut := hMem.toLp W
  have hW : ⇑cut =ᵐ[vol] W := hMem.coeFn_toLp
  have hPair : ⟪F.symm cut, A (F.symm u)⟫_ℂ =
      ∫ z, ∫ r, pairFourier_density g r * (conj (W z) * U (z - S r)) :=
    pairFourier_pairing g S hS L had A hA cut u hWm hUm hW hU
  have hIntegrand (z : P) (r : Space3) :
      pairFourier_density g r * (conj (W z) * U (z - S r)) = 0 := by
    by_cases hr : pairFourier_density g r = 0
    · rw [hr, zero_mul]
    · by_cases hz : z ∈ B
      · have hNot : z - S r ∉ T := fun hs => hz ⟨e (z - S r), hs, hd r hr z⟩
        rw [show U (z - S r) = 0 from indicator_of_notMem hNot _, mul_zero, mul_zero]
      · rw [show W z = 0 from indicator_of_notMem hz _, map_zero, zero_mul, mul_zero]
  have hOrthogonal : ⟪cut, a⟫_ℂ = 0 := by
    calc
      _ = ⟪F.symm cut, F.symm a⟫_ℂ := (F.symm.inner_map_map _ _).symm
      _ = ⟪F.symm cut, A (F.symm u)⟫_ℂ := by
        change ⟪F.symm cut, F.symm (F (A v))⟫_ℂ = ⟪F.symm cut, A (F.symm (F v))⟫_ℂ
        rw [F.symm_apply_apply, F.symm_apply_apply]
      _ = 0 := by rw [hPair]; simp only [hIntegrand, integral_zero]
  have hSelf : ⟪cut, cut⟫_ℂ = ⟪cut, a⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW] with z hz
    rw [hz]
    by_cases hzB : z ∈ B
    · simp only [W, indicator_of_mem hzB]
    · simp only [W, indicator_of_notMem hzB, inner_zero_left]
  have hCutZero : cut = 0 := inner_self_eq_zero.mp (hSelf.trans hOrthogonal)
  have hOutside : ∀ᵐ z ∂vol, W z = 0 := by
    rw [hCutZero] at hW
    filter_upwards [hW, Lp.coeFn_zero ℂ 2 vol] with z hz hZero
    exact hz.symm.trans hZero
  change ∀ᵐ z ∂vol, a z ≠ 0 → e z ∈ O
  filter_upwards [hOutside] with z hz hNe
  by_contra hNot
  exact hNe ((indicator_of_mem (show z ∈ B from hNot) _).symm.trans hz)


section

variable {e : Position n → ℝ}

private theorem square_spread_mono {a b : ℝ} {A : H →L[ℂ] H} (h : SquareFourierSpread e a A) (hab : a ≤ b) :
    SquareFourierSpread e b A := by
  intro t ht v hv
  filter_upwards [h ht v hv] with z hz hNe
  obtain ⟨y, hy, hd⟩ := hz hNe
  exact ⟨y, hy, hd.trans_le hab⟩

/-- The spread of a composition is the sum of the two strict widths. -/
private theorem square_spread_comp {a b : ℝ} {A B : H →L[ℂ] H}
    (hA : SquareFourierSpread e a A) (hB : SquareFourierSpread e b B) :
    SquareFourierSpread e (a + b) (A.comp B) := by
  intro t ht v hv
  let U := {x : ℝ | ∃ y ∈ t, |x - y| < b}
  have hU : MeasurableSet U := by
    have he : U = ⋃ y ∈ t, Metric.ball y b := by
      ext x
      simp only [U, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]
    rw [he]
    exact (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
  filter_upwards [hA hU (B v) (hB ht v hv)] with z hz hNe
  obtain ⟨y, hy, hzy⟩ := hz hNe
  obtain ⟨x, hx, hyx⟩ := hy
  exact ⟨x, hx, (abs_sub_le _ _ _).trans_lt (add_lt_add hzy hyx)⟩

private theorem square_spread_one {w : ℝ} (hw : 0 < w) : SquareFourierSpread e w (1 : H →L[ℂ] H) := by
  intro t ht v hv
  filter_upwards [hv] with z hz hNe
  change (𝓕 v : H) z ≠ 0 at hNe
  exact ⟨e z, hz hNe, by simpa only [sub_self, abs_zero] using hw⟩

/-- Taking the operator complement preserves every positive strict width. -/
private theorem square_spread_complement {w : ℝ} (hw : 0 < w) {A : H →L[ℂ] H} (h : SquareFourierSpread e w A) :
    SquareFourierSpread e w (1 - A) := by
  intro t ht v hv
  let F := Lp.fourierTransformₗᵢ P ℂ
  have hSub : ⇑(F ((1 - A) v)) =ᵐ[vol] fun z => F v z - F (A v) z := by
    change ⇑(F (v - A v)) =ᵐ[vol] _
    rw [map_sub]
    exact Lp.coeFn_sub (F v) (F (A v))
  filter_upwards [hv, h ht v hv, hSub] with z hInput hOutput hz hNe
  by_cases hZero : F v z = 0
  · apply hOutput
    intro hAz
    change F (A v) z = 0 at hAz
    apply hNe
    change F ((1 - A) v) z = 0
    simpa only [hZero, hAz, sub_zero] using hz
  · exact ⟨e z, hInput hZero, by simpa only [sub_self, abs_zero] using hw⟩

/-- A product of bounded weights has a strict width of `(I.card + 1) * w`,
including the identity for the empty product. -/
private theorem square_spread_product {ι : Type} (I : Finset ι) (f : ι → P → ℝ)
    (hf : ∀ i, Measurable (f i)) (hB : ∀ i z, f i z ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : 0 < w)
    (h : ∀ i ∈ I, SquareFourierSpread e w (fieldPositionMultiplier (f i) (hf i) (hB i))) :
    SquareFourierSpread e (((I.card : ℝ) + 1) * w)
      (fieldPositionMultiplier (fun z => ∏ i ∈ I, f i z)
        (Finset.measurable_prod I fun i _ => hf i) (fun z =>
          ⟨Finset.prod_nonneg fun i _ => (hB i z).1,
            Finset.prod_le_one₀ (fun i _ => (hB i z).1) (fun i _ => (hB i z).2)⟩)) := by
  classical
  let M (J : Finset ι) := fieldPositionMultiplier (fun z => ∏ i ∈ J, f i z)
    (Finset.measurable_prod J fun i _ => hf i) (fun z =>
      ⟨Finset.prod_nonneg fun i _ => (hB i z).1,
        Finset.prod_le_one₀ (fun i _ => (hB i z).1) (fun i _ => (hB i z).2)⟩)
  have hM (J : Finset ι) (v : H) :
      ⇑(M J v) =ᵐ[vol] fun z => ((∏ i ∈ J, f i z : ℝ) : ℂ) * v z :=
    fieldPositionMultiplier_ae _ _ v
  change SquareFourierSpread e (((I.card : ℝ) + 1) * w) (M I)
  induction I using Finset.induction_on with
  | empty =>
    have he : M ∅ = 1 := by
      ext v : 1
      apply Lp.ext
      simpa only [Finset.prod_empty, Complex.ofReal_one, one_mul, one_apply_eq_self] using hM ∅ v
    rw [he, Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
    intro t ht v hv
    exact square_spread_one hw ht v hv
  | insert i J hi ih =>
    let F := fieldPositionMultiplier (f i) (hf i) (hB i)
    have he : M (insert i J) = F.comp (M J) := by
      ext v : 1
      change M (insert i J) v = F (M J v)
      apply Lp.ext
      filter_upwards [hM (insert i J) v, hM J v,
        fieldPositionMultiplier_ae (hf i) (hB i) (M J v)] with z hNew hOld hF
      rw [hNew, hF, hOld, Finset.prod_insert hi, Complex.ofReal_mul, mul_assoc]
    rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      show ((J.card : ℝ) + 1 + 1) * w = w + ((J.card : ℝ) + 1) * w by ring]
    have hI : SquareFourierSpread e w F := h i (Finset.mem_insert_self i J)
    have hJ : SquareFourierSpread e (((J.card : ℝ) + 1) * w) (M J) :=
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    intro t ht v hv
    exact square_spread_comp hI hJ ht v hv

/-- The complement of a bounded weight preserves every positive strict width. -/
private theorem square_spread_weight_complement (f : P → ℝ) (hf : Measurable f) (hB : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : 0 < w) (h : SquareFourierSpread e w (fieldPositionMultiplier f hf hB)) :
    SquareFourierSpread e w (fieldPositionMultiplier (fun z => 1 - f z)
      (measurable_const.sub hf) (fun z => ⟨sub_nonneg.mpr (hB z).2, sub_le_self _ (hB z).1⟩)) := by
  let F := fieldPositionMultiplier f hf hB
  let hSub (z : P) : 1 - f z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hB z).2, sub_le_self _ (hB z).1⟩
  let G := fieldPositionMultiplier (fun z => 1 - f z) (measurable_const.sub hf) hSub
  have he : G = 1 - F := by
    ext v : 1
    change G v = v - F v
    apply Lp.ext
    filter_upwards [fieldPositionMultiplier_ae (measurable_const.sub hf) hSub v,
      fieldPositionMultiplier_ae hf hB v, Lp.coeFn_sub v (F v)] with z hG hF hSub'
    change G v z = ((1 - f z : ℝ) : ℂ) * v z at hG
    change F v z = (f z : ℂ) * v z at hF
    rw [hG, hSub', Pi.sub_apply, hF, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  change SquareFourierSpread e w G
  rw [he]
  exact square_spread_complement hw h

end

private def openingSquareSymbol (c : Constants) (B : ℝ) (z : P) : ℝ :=
  (min (c.hbar * ‖z‖) B)^2

private theorem openingSquareSymbol_measurable (c : Constants) (B : ℝ) :
    Measurable (openingSquareSymbol (n := n) c B) :=
  ((measurable_const.mul measurable_norm).min measurable_const).pow_const 2

private theorem opening_norm_sq (z : P) :
    ‖z‖^2 = ∑ i : Fin n, ‖toShell z i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, delayToShell_inner]
  simp only [real_inner_self_eq_norm_sq]

private theorem opening_norm_le_total (z : P) :
    ‖z‖ ≤ ∑ i : Fin n, ‖toShell z i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  rw [opening_norm_sq, pow_two (∑ i : Fin n, ‖toShell z i‖), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖toShell z j‖) (fun _ _ => norm_nonneg _) hi)
    (norm_nonneg _)

private theorem opening_square_pair_shift (c : Constants) (g : Bump) {B w : ℝ}
    (hB : 0 < B) (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (i j : Fin n),
      ∃ S : Space3 → Position n, Measurable S ∧
        (∀ r z, ⟪S r, z⟫_ℝ = ⟪r, fieldPositionPairArgument c D i j z⟫_ℝ) ∧
        ∀ r, pairFourier_density g r ≠ 0 → ∀ z,
          |openingSquareSymbol c B z - openingSquareSymbol c B (z - S r)| < w := by
  have hScale : 0 < 2 * B := mul_pos two_pos hB
  filter_upwards [pair_energy_shift c g (div_pos hw hScale)] with D hD n i j
  obtain ⟨S, hS, hAdj, hShift⟩ := hD n i j
  refine ⟨S, hS, hAdj, ?_⟩
  intro r hr z
  have hTotal : c.hbar * (∑ i : Fin n, ‖toShell (S r) i‖) < w / (2 * B) := by
    have h := hShift r hr (S r)
    have hZero : (freeTotal c.hbar (toShell (0 : Position n))).1 = 0 := by
      have hLeg (k : Fin n) : toShell (0 : Position n) k = 0 :=
        WithLp.toLp_zero 2
      simp only [freeTotal_time, hLeg, norm_zero, mul_zero, Finset.sum_const_zero]
    have hNonneg : 0 ≤ c.hbar * (∑ i : Fin n, ‖toShell (S r) i‖) :=
      mul_nonneg c.quantum.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rwa [sub_self, hZero, sub_zero, freeTotal_time, ← Finset.mul_sum, abs_of_nonneg hNonneg] at h
  have hSize : c.hbar * ‖S r‖ < w / (2 * B) :=
    (mul_le_mul_of_nonneg_left (opening_norm_le_total (S r)) c.quantum.le).trans_lt hTotal
  let a := c.hbar * ‖z‖
  let b := c.hbar * ‖z - S r‖
  have ha : 0 ≤ a := mul_nonneg c.quantum.le (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg c.quantum.le (norm_nonneg _)
  have hab : |a - b| ≤ c.hbar * ‖S r‖ := by
    dsimp only [a, b]
    rw [← mul_sub, abs_mul, abs_of_pos c.quantum]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [sub_sub_cancel] using abs_norm_sub_norm_le z (z - S r)) c.quantum.le
  have hDiff : |min a B - min b B| ≤ c.hbar * ‖S r‖ := by
    have hMin := abs_min_sub_min_le_max a B b B
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg (a - b))] at hMin
    exact hMin.trans hab
  have hSum : 0 ≤ min a B + min b B :=
    add_nonneg (le_min ha hB.le) (le_min hb hB.le)
  change |(min a B)^2 - (min b B)^2| < w
  rw [show (min a B)^2 - (min b B)^2 =
    (min a B - min b B) * (min a B + min b B) by ring, abs_mul, abs_of_nonneg hSum]
  calc
    _ ≤ (c.hbar * ‖S r‖) * (2 * B) :=
      mul_le_mul hDiff (by linarith only [min_le_right a B, min_le_right b B]) hSum
        (mul_nonneg c.quantum.le (norm_nonneg _))
    _ < w := (lt_div_iff₀ hScale).mp hSize

private theorem square_cluster_size {A : Finset (Fin n)} (hA : A.card = 16) :
    ((nearbyPairs A).card : ℝ) + 1 ≤ 257 := by
  have h : nearbyPairs A ⊆ A ×ˢ A := by
    intro p hp
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
  have hc := Finset.card_le_card h
  rw [Finset.card_product, hA] at hc
  have hr : ((nearbyPairs A).card : ℝ) ≤ 16 * 16 := by exact_mod_cast hc
  linarith only [hr]

private theorem square_cluster_spread (c : Constants) (g : Bump) {B w : ℝ}
    (hB : 0 < B) (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (A : Finset (Fin n)), A.card = 16 →
      SquareFourierSpread (openingSquareSymbol c B) w (fieldPositionMultiplier (nearbyCluster c g D A)
        (nearbyCluster_continuous c g D A).measurable (nearbyCluster_bounds c g D A)) := by
  have hw' : 0 < w / 257 := by positivity
  filter_upwards [opening_square_pair_shift c g hB hw'] with D hD n A hA
  have hPair (p : Fin n × Fin n) :
      SquareFourierSpread (openingSquareSymbol c B) (w / 257) (fieldPositionMultiplier (delayPairWeight c g D p)
        (continuous_delayPairWeight c g D p).measurable (fun _ => g.bounds _)) := by
    obtain ⟨S, hS, had, hd⟩ := hD n p.1 p.2
    exact square_pair_spread _ (openingSquareSymbol_measurable c B) g S hS (fieldPositionPairArgument c D p.1 p.2) had _
      (fieldPositionMultiplier_ae _ _) hd
  have hWidth : (((nearbyPairs A).card : ℝ) + 1) * (w / 257) ≤ w :=
    (mul_le_mul_of_nonneg_right (square_cluster_size hA) hw'.le).trans_eq (by ring)
  intro t ht v hv
  exact square_spread_mono (square_spread_product (nearbyPairs A) (delayPairWeight c g D)
    (fun p => (continuous_delayPairWeight c g D p).measurable) (fun _ _ => g.bounds _)
    hw' (fun p _ => hPair p)) hWidth ht v hv

/-- At any requested positive width, one distance threshold suffices
for every sector and every choice of at most m tested legs. -/
private theorem square_nearbyMultiplier (c : Constants) (g : Bump) (m : ℕ) {B w : ℝ}
    (hB : 0 < B) (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      SquareFourierSpread (openingSquareSymbol c B) w (nearbyMultiplier c g D S) := by
  let b := (m : ℝ)^16 + 1
  have hb : 0 < b := by dsimp only [b]; positivity
  have hδ := div_pos hw hb
  filter_upwards [square_cluster_spread c g hB hδ] with D hD n S hS
  have hc : ((S.powersetCard 16).card : ℝ) + 1 ≤ b := by
    rw [Finset.card_powersetCard]
    apply add_le_add_left
    exact_mod_cast (Nat.choose_le_pow S.card 16).trans (Nat.pow_le_pow_left hS 16)
  have hWidth : (((S.powersetCard 16).card : ℝ) + 1) * (w / b) ≤ w :=
    (mul_le_mul_of_nonneg_right hc hδ.le).trans_eq (mul_div_cancel₀ _ hb.ne')
  intro t ht v hv
  exact square_spread_weight_complement _ _ _ hw (square_spread_mono
    (square_spread_product (S.powersetCard 16)
    (fun A z => 1 - nearbyCluster c g D A z)
    (fun A => measurable_const.sub (nearbyCluster_continuous c g D A).measurable)
    (fun A z => ⟨sub_nonneg.mpr (nearbyCluster_bounds c g D A z).2,
      sub_le_self _ (nearbyCluster_bounds c g D A z).1⟩)
    hδ (fun A hA => square_spread_weight_complement _ _ _ hδ
      (hD n A (Finset.mem_powersetCard.mp hA).2))) hWidth) ht v hv


end QG.Scalar.Dynamics.Einstein
