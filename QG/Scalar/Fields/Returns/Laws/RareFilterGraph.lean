import QG.Scalar.Fields.Returns.Laws.RareFilters
import QG.Scalar.Fields.Returns.Laws.RareSector
import QG.Scalar.Fields.Returns.Laws.SectorCharge
import QG.Scalar.Fields.Returns.Laws.ChargeGraph

/-! Filtered rare-pair sectors and their half-order energy graph limit. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

private abbrev PairAmplitude := Space3 × Space3 → Axis → Axis → ℂ

private def tensorScalarValue (u : PairAmplitude) (z : Space3 × Space3)
    (a b : Component) : ℂ :=
  match a, b with
  | .inl (i, j), .inr _ => u z i j / (Real.sqrt 2 : ℂ)
  | .inr _, .inl (i, j) => u z.swap i j / (Real.sqrt 2 : ℂ)
  | _, _ => 0

private def tensorScalarSector (u : PairAmplitude) : Sector 2 :=
  fun k s => tensorScalarValue u (k 0, k 1) (s 0) (s 1)

/-- The ordered pair and its swap each enter with the normalization `1 / √2`.
The filters are evaluated in the order tensor momentum, scalar momentum. -/
def filteredRarePairSector (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) : Sector 2 :=
  tensorScalarSector (filteredRarePair c d cA cG)

theorem filteredRarePairSector_one (c : Constants) (d : History) :
    filteredRarePairSector c d 1 1 = rarePairSector c d := by
  have he : filteredRarePair c d 1 1 = rarePair c d :=
    funext fun z => funext fun i => funext fun j => filteredRarePair_one c d z i j
  rw [filteredRarePairSector, he]
  rfl

private theorem tensorScalarSector_sub (u v : PairAmplitude) :
    tensorScalarSector u - tensorScalarSector v =
      tensorScalarSector (fun z i j => u z i j - v z i j) := by
  funext k s
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨p, q⟩ | b <;>
    simp [tensorScalarSector, tensorScalarValue, h₀, h₁, sub_div]

private def pairMomenta : Shell 2 ≃ᵐ (Space3 × Space3) :=
  MeasurableEquiv.piFinTwo (fun _ => Space3)

private theorem pairMomenta_preserving :
    MeasurePreserving pairMomenta (volume : Measure (Shell 2)) volume :=
  volume_preserving_piFinTwo _

private theorem pairMomenta_apply (k : Shell 2) : pairMomenta k = (k 0, k 1) := rfl

private theorem spinSwap (u : PairAmplitude) (z : Space3 × Space3) (a b : Component) :
    tensorScalarValue u z.swap b a = tensorScalarValue u z a b := by
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨m, n⟩ | b <;> rfl

private theorem tensorScalarSector_perm (u : PairAmplitude) (σ : Equiv.Perm (Fin 2))
    (k : Shell 2) (s : Spins 2) :
    tensorScalarSector u (k ∘ σ) (s ∘ σ) = tensorScalarSector u k s := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [tensorScalarSector, Function.comp_apply]
  by_cases h : σ 0 = 0
  · have h₁ : σ 1 = 1 := Fin.eq_one_of_ne_zero _ (fun e => hne (σ.injective (e.trans h.symm)))
    rw [h, h₁]
  · have h₀ := Fin.eq_one_of_ne_zero _ h
    have h₁ : σ 1 = 0 := by
      by_contra! e
      exact hne (σ.injective ((Fin.eq_one_of_ne_zero _ e).trans h₀.symm))
    rw [h₀, h₁]
    exact spinSwap u (k 0, k 1) (s 0) (s 1)

private def tensorFibre (u : PairAmplitude) (z : Space3 × Space3) : Fibre :=
  fun s => match s with
    | .inl (i, j) => u z i j / (Real.sqrt 2 : ℂ)
    | .inr _ => 0

private theorem filteredTensorFibre_screen (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) (z : Space3 × Space3) :
    Screen z.1 (tensorFibre (filteredRarePair c d cA cG) z) := by
  obtain ⟨b, hb₀, hb⟩ := filteredRarePair_tensor_factor c d cA cG z
  by_cases hz : z.1 = 0
  · have he : tensorFibre (filteredRarePair c d cA cG) z = 0 := by
      funext s
      rcases s with ⟨i, j⟩ | s <;> simp [tensorFibre, hb, hb₀ hz]
    rw [he]
    exact screen_zero _
  · let r : Fibre := fun s => match s with
      | .inl (i, j) =>
        (TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j : ℂ)
      | .inr _ => 0
    have he : tensorFibre (filteredRarePair c d cA cG) z = (b / (Real.sqrt 2 : ℂ)) • r := by
      funext s
      rcases s with ⟨i, j⟩ | s
      · simp only [tensorFibre, r, Pi.smul_apply, smul_eq_mul, hb, div_eq_mul_inv]
        ring
      · simp [tensorFibre, r]
    rw [he]
    exact screen_smul _ (rankOne_projected_screen z.1 (z.1 + z.2) hz)

/-- Each tensor slot remains transverse, traceless and symmetric at its own
momentum for arbitrary real spatial filters. -/
theorem filteredRarePairSector_screen (c : Constants) (d : History)
    (cA cG : Space3 × Space3 → ℝ) (k : Shell 2) (s : Spins 2) (t : Fin 2) :
    Screen (k t) (fun a => filteredRarePairSector c d cA cG k (Function.update s t a)) := by
  let u := filteredRarePair c d cA cG
  change Screen (k t) (fun a => tensorScalarSector u k (Function.update s t a))
  by_cases ht : t = 0
  · subst t
    rcases h : s 1 with ⟨i, j⟩ | a
    · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
    · have he : (fun b => tensorScalarSector u k (Function.update s 0 b)) = tensorFibre u (k 0, k 1) := by
        funext b
        rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
      rw [he]
      exact filteredTensorFibre_screen c d cA cG _
  · rw [Fin.eq_one_of_ne_zero _ ht]
    rcases h : s 0 with ⟨i, j⟩ | a
    · simp [Screen, tensorScalarSector, tensorScalarValue, tt, h]
    · have he : (fun b => tensorScalarSector u k (Function.update s 1 b)) = tensorFibre u (k 1, k 0) := by
        funext b
        rcases b with ⟨i, j⟩ | b <;> simp [tensorScalarSector, tensorScalarValue, tensorFibre, h]
      rw [he]
      exact filteredTensorFibre_screen c d cA cG _

private theorem tensorScalarValue_memLp {u : PairAmplitude}
    (hu : ∀ i j, MemLp (fun z => u z i j) 2 volume) (a b : Component) :
    MemLp (fun z => tensorScalarValue u z a b) 2 volume := by
  have h (i j : Axis) : MemLp (fun z => u z i j / (Real.sqrt 2 : ℂ)) 2 volume := by
    simp_rw [div_eq_mul_inv, mul_comm _ ((Real.sqrt 2 : ℂ)⁻¹)]
    exact (hu i j).const_smul ((Real.sqrt 2 : ℂ)⁻¹)
  have hs : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3) volume volume :=
    Measure.measurePreserving_swap
  rcases a with ⟨i, j⟩ | a <;> rcases b with ⟨m, n⟩ | b
  · exact MemLp.zero
  · exact h i j
  · exact (h m n).comp_measurePreserving hs
  · exact MemLp.zero

/-- Bounded measurable filters produce a square-integrable symmetric sector. -/
theorem filteredRarePairSector_valid (c : Constants) (d : History) (hd : closing c d)
    {cA cG : Space3 × Space3 → ℝ} (hA : Measurable cA) (hG : Measurable cG)
    (hbA : ∀ᵐ z ∂volume, ‖cA z‖ ≤ 1) (hbG : ∀ᵐ z ∂volume, ‖cG z‖ ≤ 1) :
    SymmetricSector (filteredRarePairSector c d cA cG) := by
  have h (i j : Axis) : MemLp (fun z => filteredRarePair c d cA cG z i j) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (filteredRarePair_measurable c d hA hG i j).aestronglyMeasurable).mpr
    simpa only [Real.rpow_zero, one_mul] using
      (filteredRarePair_weighted_integrable c d hd
        (a := 0) (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) hA hG hbA hbG i j)
  refine ⟨fun s => ?_, fun σ => ae_of_all _ fun k s => tensorScalarSector_perm _ σ k s,
    ae_of_all _ fun k s t => filteredRarePairSector_screen c d cA cG k s t⟩
  exact (tensorScalarValue_memLp h (s 0) (s 1)).comp_measurePreserving pairMomenta_preserving

/-- The filtered sector is realized on any completed Fock carrier as its only
occupied sector. -/
theorem exists_filteredRarePairVector {H : Hilbert} (S : Sectors H) (c : Constants) (d : History)
    (hd : closing c d) {cA cG : Space3 × Space3 → ℝ} (hA : Measurable cA) (hG : Measurable cG)
    (hbA : ∀ᵐ z ∂volume, ‖cA z‖ ≤ 1) (hbG : ∀ᵐ z ∂volume, ‖cG z‖ ≤ 1) :
    ∃ v : H.E, (S.wave 2 v =ᵐ[volume] filteredRarePairSector c d cA cG) ∧
      ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 :=
  single_sector S (filteredRarePairSector_valid c d hd hA hG hbA hbG)

private theorem scaled_norm_sq (u : ℂ) :
    ‖u / (Real.sqrt 2 : ℂ)‖ ^ 2 = ‖u‖ ^ 2 / 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by norm_num)]

private def pairDensity (u : PairAmplitude) (z : Space3 × Space3) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, ‖u z i j‖ ^ 2

private theorem tensorScalarSector_density (u : PairAmplitude) (k : Shell 2) :
    (∑ s, ‖tensorScalarSector u k s‖ ^ 2) =
      pairDensity u (k 0, k 1) / 2 + pairDensity u (k 1, k 0) / 2 := by
  have he : (∑ s, ‖tensorScalarSector u k s‖ ^ 2) = ∑ a : Component × Component,
      ‖tensorScalarValue u (k 0, k 1) a.1 a.2‖ ^ 2 :=
    Fintype.sum_equiv (MeasurableEquiv.piFinTwo (fun _ => Component)).toEquiv _ _ (fun _ => rfl)
  rw [he, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, tensorScalarValue, Fintype.sum_unique,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add, add_zero,
    scaled_norm_sq, Prod.swap_prod_mk, ← Finset.sum_div, pairDensity]

private theorem freeTotal_two_rare (c : Constants) (k : Shell 2) :
    freeTotal c.hbar k = quantum c (k 0) + quantum c (k 1) := by
  simp only [freeTotal, quantum, nullVec, Fin.sum_univ_two]

private def weightedPairSlot (c : Constants) (a : ℝ) (u : PairAmplitude)
    (i j : Axis) (z : Space3 × Space3) : ℝ :=
  (1 + (quantum c z.1 + quantum c z.2).1) ^ a * ‖u z i j‖ ^ 2

private def weightedShell (c : Constants) (a : ℝ) (u : Sector 2) (k : Shell 2) : ℝ :=
  (1 + (freeTotal c.hbar k).1) ^ a * ∑ s, ‖u k s‖ ^ 2

private theorem tensorScalar_weighted_integral (c : Constants) (a : ℝ) (u : PairAmplitude)
    (h : ∀ i j, Integrable (weightedPairSlot c a u i j)) :
    Integrable (weightedShell c a (tensorScalarSector u)) ∧
      (∫ k, weightedShell c a (tensorScalarSector u) k) =
        ∑ i : Axis, ∑ j : Axis, ∫ z, weightedPairSlot c a u i j z := by
  let F (z : Space3 × Space3) := ∑ i : Axis, ∑ j : Axis, weightedPairSlot c a u i j z
  let G (z : Space3 × Space3) := F z.swap
  have hF : Integrable F := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Space3 × Space3 ≃ᵐ Space3 × Space3)
      volume volume := Measure.measurePreserving_swap
  have hG : Integrable G := (hs.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  have hFS (z : Space3 × Space3) :
      F z = (1 + (quantum c z.1 + quantum c z.2).1) ^ a * pairDensity u z := by
    simp only [F, weightedPairSlot, pairDensity, Finset.mul_sum]
  have he (k : Shell 2) : weightedShell c a (tensorScalarSector u) k =
      (F (pairMomenta k) + G (pairMomenta k)) / 2 := by
    simp only [weightedShell, freeTotal_two_rare, tensorScalarSector_density,
      pairMomenta_apply, G, hFS, Prod.swap_prod_mk]
    rw [add_comm (quantum c (k 1)) (quantum c (k 0))]
    ring
  have hi := (pairMomenta_preserving.integrable_comp_emb pairMomenta.measurableEmbedding).mpr
    ((hF.add hG).div_const 2)
  refine ⟨hi.congr (ae_of_all _ fun k => (he k).symm), ?_⟩
  simp_rw [he]
  rw [pairMomenta_preserving.integral_comp' (fun z => (F z + G z) / 2), integral_div, integral_add hF hG]
  have hGF : (∫ z, G z) = ∫ z, F z := hs.integral_comp' F
  rw [hGF, show ((∫ z, F z) + ∫ z, F z) / 2 = ∫ z, F z by ring]
  dsimp only [F]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

private theorem single_pair_energy_graph {H : Hilbert} (S : Sectors H) (c : Constants)
    (a : ℝ) {u : Sector 2} {v : H.E} (hv : S.wave 2 v =ᵐ[volume] u)
    (hz : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (hi : Integrable (weightedShell c a u)) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (a / 2)) v y ∧
      ‖y‖ ^ 2 = ∫ k, weightedShell c a u k := by
  let F := S.fock c.hbar
  let g : Four → ℂ := powerSymbol (a / 2) ∘ Prod.fst
  let f : Four → ℂ := fun p => (↑(‖g p‖ ^ 2) : ℂ)
  have hg : Measurable g := (powerMeas (a / 2)).comp measurable_fst
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp (hg.norm.pow_const 2)
  have he (k : Shell 2) : ‖g (freeTotal c.hbar k)‖ ^ 2 = (1 + (freeTotal c.hbar k).1) ^ a := by
    have hE : 0 ≤ (freeTotal c.hbar k).1 := by
      rw [freeTotal_two_rare]
      have hc := c.quantum
      simp only [quantum, nullVec, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      positivity
    have hp : 0 < 1 + (freeTotal c.hbar k).1 := by positivity
    simp only [g, Function.comp_apply, powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    rw [pow_two, ← Real.rpow_add hp, show a / 2 + a / 2 = a by ring]
  have htest (k : Shell 2) :
      f (freeTotal c.hbar k) * (↑(∑ s, ‖u k s‖ ^ 2) : ℂ) = (weightedShell c a u k : ℂ) := by
    simp only [f, weightedShell, he, Complex.ofReal_mul]
  have hfi : Integrable f (F.charge.law v) := by
    apply (single_sector_charge_integrable_iff S (hbar := c.hbar) hv hz hf).mpr
    simp_rw [htest]
    exact Complex.ofRealCLM.integrable_comp hi
  have hm : Integrable (fun p => ‖g p‖ ^ 2) (F.charge.law v) := by
    simpa only [f, RCLike.re_to_complex, Complex.ofReal_re] using hfi.re
  obtain ⟨y, hy⟩ := graphExists.mp ((F.charge.domain g hg v).mpr hm)
  refine ⟨y, (charge_power F (a / 2) v y).mpr hy, ?_⟩
  have hc := single_sector_charge_integral S (hbar := c.hbar) hv hz hf
  simp_rw [htest] at hc
  rw [graphNorm F.charge hg hy]
  have hh := congrArg Complex.re hc
  simpa only [f, integral_complex_ofReal, Complex.ofReal_re] using hh

private theorem filtered_pair_slot_integrable (c : Constants) (d : History) (hd : closing c d)
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {cA cG : Space3 × Space3 → ℝ}
    (hA : Measurable cA) (hG : Measurable cG)
    (hbA : ∀ᵐ z ∂volume, ‖cA z‖ ≤ 1) (hbG : ∀ᵐ z ∂volume, ‖cG z‖ ≤ 1) (i j : Axis) :
    Integrable (weightedPairSlot c a (filteredRarePair c d cA cG) i j) :=
  filteredRarePair_weighted_integrable c d hd ha hA hG hbA hbG i j

/-- Every actual filtered pair vector has a half-order energy graph image. -/
theorem filteredRarePair_energy_graph {H : Hilbert} (S : Sectors H) (c : Constants) (d : History)
    (hd : closing c d) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) {cA cG : Space3 × Space3 → ℝ}
    (hA : Measurable cA) (hG : Measurable cG)
    (hbA : ∀ᵐ z ∂volume, ‖cA z‖ ≤ 1) (hbG : ∀ᵐ z ∂volume, ‖cG z‖ ≤ 1)
    {v : H.E} (hv : S.wave 2 v =ᵐ[volume] filteredRarePairSector c d cA cG)
    (hz : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (a / 2)) v y := by
  have hi := (tensorScalar_weighted_integral c a (filteredRarePair c d cA cG)
    (filtered_pair_slot_integrable c d hd ha hA hG hbA hbG)).1
  exact (single_pair_energy_graph S c a hv hz hi).imp fun _ hy => hy.1

/-- The unfiltered pair vector has a half-order energy graph image. -/
theorem rarePair_energy_graph {H : Hilbert} (S : Sectors H) (c : Constants) (d : History)
    (hd : closing c d) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {v : H.E} (hv : S.wave 2 v =ᵐ[volume] rarePairSector c d)
    (hz : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    ∃ y, Graph ((S.fock c.hbar).energy.power (a / 2)) v y := by
  rw [← filteredRarePairSector_one] at hv
  have hb : ∀ᵐ z ∂volume, ‖(1 : Space3 × Space3 → ℝ) z‖ ≤ 1 := by
    apply ae_of_all
    intro z
    change ‖(1 : ℝ)‖ ≤ 1
    rw [norm_one]
  exact filteredRarePair_energy_graph S c d hd ha measurable_const measurable_const hb hb hv hz

private theorem wave_sub_ae {H : Hilbert} (S : Sectors H) (n : ℕ) (v w : H.E) :
    S.wave n (v - w) =ᵐ[volume] S.wave n v - S.wave n w := by
  have hneg : S.wave n (-w) =ᵐ[volume] -S.wave n w := by
    simpa only [neg_one_smul] using S.wave_smul n (-1 : ℂ) w
  simpa only [sub_eq_add_neg] using (S.wave_add n v (-w)).trans (EventuallyEq.rfl.add hneg)

/-- For separate filters converging almost everywhere to one, the maximal
half-order energy graph of the filtered-pair error has outputs tending to zero. -/
theorem filteredRarePair_energy_graph_tendsto {H : Hilbert} (S : Sectors H)
    (c : Constants) (d : History) (hd : closing c d) {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (cA cG : ℕ → Space3 × Space3 → ℝ)
    (hA : ∀ n, Measurable (cA n)) (hG : ∀ n, Measurable (cG n))
    (hbA : ∀ n, ∀ᵐ z ∂volume, ‖cA n z‖ ≤ 1) (hbG : ∀ n, ∀ᵐ z ∂volume, ‖cG n z‖ ≤ 1)
    (hlA : ∀ᵐ z ∂volume, Tendsto (fun n => cA n z) atTop (𝓝 1))
    (hlG : ∀ᵐ z ∂volume, Tendsto (fun n => cG n z) atTop (𝓝 1))
    (v : ℕ → H.E) (q : H.E)
    (hv : ∀ n, S.wave 2 (v n) =ᵐ[volume] filteredRarePairSector c d (cA n) (cG n))
    (hvz : ∀ n m, m ≠ 2 → S.wave m (v n) =ᵐ[volume] 0)
    (hq : S.wave 2 q =ᵐ[volume] rarePairSector c d) (hqz : ∀ m, m ≠ 2 → S.wave m q =ᵐ[volume] 0) :
    ∃ y : ℕ → H.E, (∀ n, Graph ((S.fock c.hbar).energy.power (a / 2)) (v n - q) (y n)) ∧
      Tendsto y atTop (𝓝 0) := by
  let u (n : ℕ) : PairAmplitude := fun z i j =>
    filteredRarePair c d (cA n) (cG n) z i j - rarePair c d z i j
  have hL (i j : Axis) := filteredRarePair_weighted_tendsto c d hd ha cA cG hA hG hbA hbG hlA hlG i j
  have hslot (n : ℕ) (i j : Axis) : Integrable (weightedPairSlot c a (u n) i j) := (hL i j).1 n
  have he (n : ℕ) : S.wave 2 (v n - q) =ᵐ[volume] tensorScalarSector (u n) := by
    have h := (wave_sub_ae S 2 (v n) q).trans ((hv n).sub hq)
    change S.wave 2 (v n - q) =ᵐ[volume]
      tensorScalarSector (filteredRarePair c d (cA n) (cG n)) -
        tensorScalarSector (rarePair c d) at h
    rw [tensorScalarSector_sub] at h
    exact h
  have hz (n m : ℕ) (hm : m ≠ 2) : S.wave m (v n - q) =ᵐ[volume] 0 := by
    simpa only [sub_zero] using (wave_sub_ae S m (v n) q).trans ((hvz n m hm).sub (hqz m hm))
  have hi (n : ℕ) := tensorScalar_weighted_integral c a (u n) (hslot n)
  choose y hy hnorm using fun n => single_pair_energy_graph S c a (he n) (hz n) (hi n).1
  refine ⟨y, hy, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun n => ∑ i : Axis, ∑ j : Axis, ∫ z, weightedPairSlot c a (u n) i j z)
      atTop (𝓝 0) := by
    have hs (i : Axis) : Tendsto (fun n => ∑ j : Axis, ∫ z, weightedPairSlot c a (u n) i j z)
        atTop (𝓝 0) := by
      simpa only [weightedPairSlot, u, Finset.sum_const_zero] using
        tendsto_finsetSum (s := (Finset.univ : Finset Axis)) (fun j _ => (hL i j).2)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := (Finset.univ : Finset Axis)) (fun i _ => hs i)
  have hsq (n : ℕ) : ‖y n‖ ^ 2 =
      ∑ i : Axis, ∑ j : Axis, ∫ z, weightedPairSlot c a (u n) i j z :=
    (hnorm n).trans (hi n).2
  have hs := ht.congr (fun n => (hsq n).symm)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end QG.Scalar.Fields
