import QG.Canonical.BlackHoles.ExchangeAdmission
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SpectralBlockSum
import QG.Witness.SpectralStock
import QG.Witness.Split
import QG.Boson.Functional
import QG.Boson.Cylinder

/-! Field and equipment energies on the full receipt tensor split. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.ReceiptFreeCharge

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral
open QG.Scalar.Binding.SpectralBlockSum
open QG.Boson (bb_comp bounded_smul)

section Coordinates

variable {H K L : Hilbert} {ι : Type} [Countable ι]
  (J : Split H K L) (b : HilbertBasis ι ℂ K.E)

private theorem coordinates_exists :
    ∃ U : Unitary L (joint H ι), ∀ v w, U (J.pair v w) = tensorVector b v w := by
  obtain ⟨U, hU⟩ := totalEquiv (pairTotal J) (tensorTotal H b)
    (Matrix.ext fun p q => by
      rw [Matrix.gram_apply, Matrix.gram_apply, J.inner, tensorInner])
  exact ⟨U, fun v w => hU (v, w)⟩

/-- The field coordinates indexed by the equipment occupation basis. -/
def coordinates : Unitary L (joint H ι) :=
  (coordinates_exists J b).choose

theorem coordinates_pair (v : H.E) (w : K.E) (i : ι) :
    coordinates J b (J.pair v w) i = ⟪b i, w⟫_ℂ • v := by
  rw [show coordinates J b (J.pair v w) = tensorVector b v w from
    (coordinates_exists J b).choose_spec v w]
  rfl

end Coordinates

section Energies

variable {H K L : Hilbert} {ι : Type} [Countable ι] (J : Split H K L) (b : HilbertBasis ι ℂ K.E)
  (A : Spectrum H) (price : ι → ℝ)

private def attach (e : ℝ) (r : ℝ) : ℝ × ℝ := (r, e)

private theorem attach_measurable (e : ℝ) : Measurable (attach e) :=
  measurable_id.prodMk measurable_const

private def jointEnergy : Spectral L (ℝ × ℝ) :=
  blockSpectrum (coordinates J b)
    (fun i => (marginal A (attach_measurable (price i))).spectral)

/-- The energy of the whole tensor carrier, including the equipment price. -/
def totalEnergy : Spectrum L :=
  (marginal (jointEnergy J b A price) (measurable_fst.add measurable_snd)).spectral

private theorem jointEnergy_bounded {f : ℝ × ℝ → ℂ} (hf : IsBoundedBorel f)
    (v : L.E) (i : ι) :
    coordinates J b ((jointEnergy J b A price).bounded f v) i =
      A.bounded (f ∘ attach (price i)) (coordinates J b v i) := by
  rw [jointEnergy, blockSpectrum_bounded _ _ hf, marginalBounded _ _ hf]

private theorem jointEnergy_first {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    (jointEnergy J b A price).bounded (f ∘ Prod.fst) = J.left.pull (A.bounded f) := by
  apply onTotal (pairTotal J)
  rintro ⟨v, w⟩
  apply (coordinates J b).injective
  apply lp.ext
  funext i
  rw [jointEnergy_bounded J b A price (bb_comp hf measurable_fst), J.first,
    coordinates_pair, coordinates_pair]
  change A.bounded f (⟪b i, w⟫_ℂ • v) = ⟪b i, w⟫_ℂ • A.bounded f v
  exact map_smul _ _ _

private theorem bounded_const_apply {M : Hilbert} (D : Spectrum M) (c : ℂ) (v : M.E) :
    D.bounded (fun _ => c) v = c • v := by
  have he : (fun _ : ℝ => c) = c • (1 : ℝ → ℂ) := by ext; simp
  rw [he, bounded_smul D bbOne, boundedOne]

variable {B : Spectrum K} (hB : Diagonal B b price)

include hB in
private theorem jointEnergy_second {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    (jointEnergy J b A price).bounded (f ∘ Prod.snd) = J.right.pull (B.bounded f) := by
  apply onTotal (pairTotal J)
  rintro ⟨v, w⟩
  apply (coordinates J b).injective
  apply lp.ext
  funext i
  rw [jointEnergy_bounded J b A price (bb_comp hf measurable_snd), J.second,
    coordinates_pair, coordinates_pair, hB.boundedCoeff hf]
  change A.bounded (fun _ => f (price i)) (⟪b i, w⟫_ℂ • v) =
    (f (price i) * ⟪b i, w⟫_ℂ) • v
  rw [bounded_const_apply, smul_smul]

private theorem cut_fst {D : Set ℝ} (hD : MeasurableSet D) :
    ((marginal (jointEnergy J b A price) measurable_fst).spectral).P D =
      J.left.pull (A.P D) := by
  rw [← boundedInd _ hD, marginalBounded, jointEnergy_first J b A price (indBB hD),
    boundedInd _ hD]
  exact indBB hD

include hB in
private theorem cut_snd {D : Set ℝ} (hD : MeasurableSet D) :
    ((marginal (jointEnergy J b A price) measurable_snd).spectral).P D =
      J.right.pull (B.P D) := by
  rw [← boundedInd _ hD, marginalBounded, jointEnergy_second J b A price hB (indBB hD),
    boundedInd _ hD]
  exact indBB hD

private theorem forward_add_energy (hbar t e p : ℝ) :
    forward hbar t (e + p) = forward hbar t e * forward hbar t p := by
  simp only [forwardWave, wave, mul_add, Complex.ofReal_add, ← Complex.exp_add]

include hB in
/-- The total-energy wait acts as both original waits on every simple tensor. -/
theorem totalEnergy_wait_pair (hbar t : ℝ) (v : H.E) (w : K.E) :
    (totalEnergy J b A price).bounded (forward hbar t) (J.pair v w) =
      J.pair (A.bounded (forward hbar t) v) (B.bounded (forward hbar t) w) := by
  have he : forward hbar t ∘ (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) =
      (forward hbar t ∘ Prod.fst) * (forward hbar t ∘ Prod.snd) :=
    funext fun p => forward_add_energy hbar t p.1 p.2
  rw [totalEnergy, marginalBounded _ _ (forwardBB hbar t), he,
    ← boundedMul _ (bb_comp (forwardBB hbar t) measurable_fst)
      (bb_comp (forwardBB hbar t) measurable_snd) (J.pair v w),
    jointEnergy_first J b A price (forwardBB hbar t),
    jointEnergy_second J b A price hB (forwardBB hbar t), J.second, J.first]


private theorem jointEnergy_nonnegativeAE (hA : A.nonnegative)
    (hp : ∀ i, 0 ≤ price i) (v : L.E) :
    ∀ᵐ p ∂(jointEnergy J b A price).law v, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rw [jointEnergy, blockSpectrum_law, Measure.ae_sum_iff]
  intro i
  change ∀ᵐ p ∂(A.law (coordinates J b v i)).map (attach (price i)), 0 ≤ p.1 ∧ 0 ≤ p.2
  have hm : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  apply (ae_map_iff (attach_measurable (price i)).aemeasurable hm).mpr
  exact (positiveAE hA (coordinates J b v i)).mono fun _ h => ⟨h, hp i⟩

/-- The total resolution is supported on the nonnegative half-line. -/
theorem totalEnergy_nonnegative (hA : A.nonnegative) (hp : ∀ i, 0 ≤ price i) :
    (totalEnergy J b A price).nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  apply (lawZero (totalEnergy J b A price) measurableSet_Iio v).mp
  change ((jointEnergy J b A price).law v).map (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) (Iio 0) = 0
  rw [Measure.map_apply (measurable_fst.add measurable_snd) measurableSet_Iio]
  have hae : ∀ᵐ p ∂(jointEnergy J b A price).law v, ¬ p.1 + p.2 < 0 :=
    (jointEnergy_nonnegativeAE J b A price hA hp v).mono
      (fun _ h => not_lt.mpr (add_nonneg h.1 h.2))
  change (jointEnergy J b A price).law v {p | p.1 + p.2 < 0} = 0
  simpa only [not_not] using ae_iff.mp hae

private theorem stateLaw_map {M : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (D : Spectral M X) {q : X → Y} (hq : Measurable q) (σ : State M) :
    stateLaw σ (marginal D hq).spectral = (stateLaw σ D).map q := by
  unfold stateLaw
  rw [Measure.map_sum hq.aemeasurable]
  rfl

private theorem stateLaw_of_cut {M N : Hilbert} {D : Spectrum M} {E : Spectrum N} {Φ : Pull M N}
    {σ : State M} {ρ : State N} (hρ : Reduced Φ σ ρ)
    (hcut : ∀ {s}, MeasurableSet s → D.P s = Φ (E.P s)) :
    stateLaw σ D = stateLaw ρ E := by
  apply finiteMeasureExt
  intro s hs
  apply Complex.ofReal_injective
  rw [← readProjection σ D hs, ← readProjection ρ E hs, hcut hs, hρ]

include hB in
/-- This equality holds for every normal state, including infinite means. -/
theorem totalEnergy_mean (hA : A.nonnegative) (hp : ∀ i, 0 ≤ price i)
    (σ : State L) (ρ : State H) (τ : State K)
    (hρ : Reduced J.left.pull σ ρ) (hτ : Reduced J.right.pull σ τ) :
    σ.mean (totalEnergy J b A price) = ρ.mean A + τ.mean B := by
  let μ := stateLaw σ (jointEnergy J b A price)
  have hρlaw : μ.map Prod.fst = stateLaw ρ A := by
    rw [← stateLaw_map _ measurable_fst σ]
    exact stateLaw_of_cut hρ (cut_fst J b A price)
  have hτlaw : μ.map Prod.snd = stateLaw τ B := by
    rw [← stateLaw_map _ measurable_snd σ]
    exact stateLaw_of_cut hτ (cut_snd J b A price hB)
  have hμ : ∀ᵐ q ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    unfold μ stateLaw
    rw [Measure.ae_sum_iff]
    exact fun n => jointEnergy_nonnegativeAE J b A price hA hp (σ.vec n)
  rw [trueMean, trueMean, trueMean, totalEnergy, stateLaw_map, ← hρlaw, ← hτlaw,
    lintegral_map ENNReal.measurable_ofReal (measurable_fst.add measurable_snd),
    lintegral_map ENNReal.measurable_ofReal measurable_fst,
    lintegral_map ENNReal.measurable_ofReal measurable_snd]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) :=
    ENNReal.measurable_ofReal.comp measurable_fst
  rw [← lintegral_add_left hm (fun p : ℝ × ℝ => ENNReal.ofReal p.2)]
  exact lintegral_congr_ae (hμ.mono fun p h => ENNReal.ofReal_add h.1 h.2)

end Energies

section Canonical

open QG.ScalarModel.BH QG.ScalarModel.BH.Body
open QG.Canonical.ExchangeAdmission (FreeCharge)

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Null.Harmonics}

/-- Any canonical receipt with a diagonal equipment price has the free
total-energy resolution on its own kit. -/
def ofDiagonalKit (W : Swap x H l)
    (b : HilbertBasis (Fin l.count → ℕ) ℂ W.kit.equipment.E)
    (hB : Diagonal W.kit.A b (fun n => c.mass * l.charge n))
    (hp : ∀ n, 0 ≤ c.mass * l.charge n) : FreeCharge W where
  total := totalEnergy W.kit.split b x.D.energy (fun n => c.mass * l.charge n)
  nonnegative := totalEnergy_nonnegative W.kit.split b x.D.energy _ x.D.positive hp
  free t := by
    apply onTotal (pairTotal W.kit.split)
    rintro ⟨v, w⟩
    rw [totalEnergy_wait_pair W.kit.split b x.D.energy _ hB]
    change _ = W.kit.free t (W.kit.split.pair v w)
    rw [W.kit.action, Realized.wait, x.D.wait]
  mean σ ρ τ hρ hτ :=
    totalEnergy_mean W.kit.split b x.D.energy _ hB x.D.positive hp σ ρ τ hρ hτ

private theorem swap_orthonormal (W : Swap x H l) : Orthonormal ℂ W.basis :=
  orthonormal_iff_ite.mpr W.unit

private def swapBasis (W : Swap x H l) :
    HilbertBasis (Fin l.count → ℕ) ℂ W.kit.equipment.E :=
  HilbertBasis.mk (swap_orthonormal W) (by
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp W.full])

private theorem swap_diagonal (W : Swap x H l) :
    Diagonal W.kit.A (swapBasis W) (fun n => c.mass * l.charge n) := by
  change Diagonal W.kit.A (⇑(HilbertBasis.mk (swap_orthonormal W) _))
    (fun n => c.mass * l.charge n)
  rw [HilbertBasis.coe_mk]
  intro D hD n
  let p := c.mass * l.charge n
  have hcut := W.kit.A.inter D {p} hD (measurableSet_singleton p)
  have h := DFunLike.congr_fun hcut (W.basis n)
  change W.kit.A.P (D ∩ {p}) (W.basis n) =
    W.kit.A.P D (W.kit.A.P {p} (W.basis n)) at h
  rw [show W.kit.A.P {p} (W.basis n) = W.basis n from W.price n] at h
  rw [← h]
  change W.kit.A.P (D ∩ {p}) (W.basis n) = if p ∈ D then W.basis n else 0
  by_cases hp : p ∈ D
  · rw [ite_eq_left hp, inter_eq_right.mpr (singleton_subset_iff.mpr hp)]
    exact W.price n
  · rw [ite_eq_right hp, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hp)]
    exact (lawZero W.kit.A MeasurableSet.empty _).mp measure_empty

private theorem swap_price_nonnegative (W : Swap x H l) (n : Fin l.count → ℕ) :
    0 ≤ c.mass * l.charge n := by
  by_contra! hn
  have he := swap_diagonal W (Iio 0) measurableSet_Iio n
  have hm : c.mass * l.charge n ∈ Iio (0 : ℝ) := hn
  rw [ite_eq_left hm, W.kit.nonnegative, zero_apply] at he
  exact ((swapBasis W).orthonormal.ne_zero n) he.symm

/-- The free total energy on the actual apparatus of a canonical receipt swap. -/
def ofSwap (W : Swap x H l) : FreeCharge W :=
  ofDiagonalKit W (swapBasis W) (swap_diagonal W) (swap_price_nonnegative W)

end Canonical

end QG.Scalar.Binding.ReceiptFreeCharge
