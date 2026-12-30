import QG.ScalarModel.Communication
import QG.Witness.Apparatus
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePriceProfile

/-! Rare readable alphabets for the canonical one-date information test. -/

noncomputable section
open scoped BigOperators Classical InnerProductSpace ENNReal ComplexOrder ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition

private theorem ev_sqrtWeight {H : Hilbert} {p : ℝ} (hp : 0 ≤ p) (v : H.E) (B : Op H) :
    ev ((Real.sqrt p : ℂ) • v) B = (p : ℂ) * ev v B := by
  simp only [ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

/-- Direct sum of weighted trace columns on the original Hilbert space. -/
private theorem finiteNormalMixture {H : Hilbert} {ι : Type} [Fintype ι]
    (ρ : ι → State H) (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) :
    ∃ σ : State H, mixture p ρ σ := by
  let v (z : ι × ℕ) : H.E := (Real.sqrt (p z.1) : ℂ) • (ρ z.1).vec z.2
  have hv (j : ι) (n : ℕ) : ‖v (j,n)‖^2 = p j * ‖(ρ j).vec n‖^2 := by
    rw [show v (j,n) = (Real.sqrt (p j) : ℂ) • (ρ j).vec n from rfl,
      normScaled, Real.sq_sqrt (hp j)]
  have hs (j : ι) : HasSum (fun n => ‖v (j,n)‖^2) (p j) := by
    simpa only [hv, mul_one] using ((ρ j).trace_one.mul_left (p j))
  have hs' : Summable (fun z => ‖v z‖^2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr ⟨fun j => (hs j).summable, .of_finite⟩
  obtain ⟨u, hu, hread⟩ := countSquares (K := H) (v := v) hs'
  have hu₁ : HasSum (fun n => ‖u n‖^2) 1 := by
    rw [hs'.tsum_prod' (fun j => (hs j).summable), tsum_fintype] at hu
    simp_rw [(hs _).tsum_eq] at hu
    rwa [hsum] at hu
  refine ⟨⟨u,hu₁⟩, hp, hsum, fun B => (hread B).tsum_eq.trans ?_⟩
  have hrow (j : ι) : HasSum (fun n => ev (v (j,n)) B) ((p j : ℂ) * (ρ j).read B) := by
    exact ((readSum (ρ j) B).mul_left (p j : ℂ)).congr_fun fun n => ev_sqrtWeight (hp j) _ B
  have hcols : Summable (fun z => ev (v z) B) :=
    Summable.of_norm_bounded (hs'.mul_left ‖B‖) fun z => diagonalBound le_rfl (v z)
  change (∑' z, ev (v z) B) = _
  rw [hcols.tsum_prod' (fun j => (hrow j).summable), tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (hrow j).tsum_eq

/-- Label zero is the vacuum flag, and each high letter has equal conditional prior. -/
def rareAlphabetPrior (n : ℕ) (q : ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (1-q) (fun _ => q / (n : ℝ))

private theorem rarePrior_nonneg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (j : Fin (n+1)) :
    0 ≤ rareAlphabetPrior n q j := by
  refine Fin.cases ?_ (fun _ => ?_) j
  · exact sub_nonneg.mpr hq.2
  · exact div_nonneg hq.1 (Nat.cast_nonneg n)

private theorem rarePrior_sum {n : ℕ} (hn : 0 < n) (q : ℝ) : ∑ j, rareAlphabetPrior n q j = 1 := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [rareAlphabetPrior, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn₀, sub_add_cancel]

theorem rarePrior_entropy {n : ℕ} (hn : 0 < n) (q : ℝ) :
    shannon (rareAlphabetPrior n q) =
      entropyWeight (1-q) + entropyWeight q + q * Real.log (n : ℝ) := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h₁ : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_div_cancel₀ _ hn₀
  have h₂ : (n : ℝ) * entropyWeight (1 / (n : ℝ)) = Real.log (n : ℝ) := by
    rw [entropyWeight, Real.log_div one_ne_zero hn₀, Real.log_one, zero_sub,
      neg_mul_neg, ← mul_assoc, h₁, one_mul]
  have hf : entropyWeight (q / (n : ℝ)) =
      (1 / (n : ℝ)) * entropyWeight q + q * entropyWeight (1 / (n : ℝ)) := by
    rw [show q / (n : ℝ) = q * (1 / (n : ℝ)) by ring]
    exact Real.negMulLog_mul q (1 / (n : ℝ))
  simp only [shannon, rareAlphabetPrior, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hf, mul_add, ← mul_assoc, h₁, one_mul, mul_left_comm (n : ℝ) q, h₂, add_assoc]

private theorem entropyWeight_nonneg_of_mem {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ entropyWeight q :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq.1) (Real.log_nonpos hq.1 hq.2)

private theorem gain_of_exactRead {H : Hilbert} {M : Algebra H} {n : ℕ}
    (p : Fin n → ℝ) (σ : Fin n → State H) (ω : State H) (hω : mixture p σ ω)
    (D : Measurement H M n)
    (hread : ∀ i j, outcome D (σ i) j = if i = j then 1 else 0) :
    gain ⟨n, p, σ, ω, hω⟩ D = shannon p := by
  have hπ (j : Fin n) : outcome D ω j = p j := by
    change (ω.read (D.effect j)).re = p j
    rw [hω.2.2, Complex.re_sum]
    have h (i : Fin n) :
        ((p i : ℂ) * (σ i).read (D.effect j)).re = if i = j then p i else 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change p i * outcome D (σ i) j = _
      rw [hread]
      split <;> simp
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hi (i : Fin n) : shannon (outcome D (σ i)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hread]
    split <;> simp [entropyWeight]
  change shannon (outcome D ω) - (∑ i, p i * shannon (outcome D (σ i))) = _
  simp only [hi, mul_zero, Finset.sum_const_zero, sub_zero, funext hπ]

private theorem energyClip_le {H : Hilbert} {A : Spectrum H} {σ : State H} {E : ℝ}
    (h : MeanBound σ A E) (b : {b : ℝ // 0 < b}) :
    (σ.read (A.bounded fun e => (max 0 (min e b.val) : ℝ))).re ≤ E :=
  (ENNReal.ofReal_le_ofReal_iff h.2).mp ((le_iSup
    (fun b : {r : ℝ // 0 < r} =>
      ENNReal.ofReal ((σ.read (A.bounded fun e => (max 0 (min e b.val) : ℝ))).re)) b).trans h.1)

private theorem rareAverage_mean {H : Hilbert} (A : Spectrum H)
    (vacuum highAverage ω : State H) {q E : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hzero : MeanBound vacuum A 0) (hprice : MeanBound highAverage A E)
    (hω : ∀ B, ω.read B = ((1-q : ℝ) : ℂ) * vacuum.read B + (q : ℂ) * highAverage.read B) :
    MeanBound ω A (q*E) := by
  refine ⟨iSup_le fun b => ENNReal.ofReal_le_ofReal ?_, mul_nonneg hq.1 hprice.2⟩
  rw [hω, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (energyClip_le hzero b) (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left (energyClip_le hprice b) hq.1)).trans_eq (by ring)

set_option maxHeartbeats 500000 in
/-- Exactly readable letters give an actual ensemble witness. The price is
assumed only for the uniform high average, together with the zero-price blank. -/
theorem rareAlphabet_witness {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    (D : Measurement x.H M (n+1))
    (hread : ∀ i j, outcome D (Fin.cases vacuum high i) j = if i = j then 1 else 0)
    {q E m : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hzero : MeanBound vacuum x.D.energy 0) (hprice : MeanBound highAverage x.D.energy E)
    (hbudget : q*E ≤ m*c.mass) :
    let σ : Fin (n+1) → State x.H := Fin.cases vacuum high
    let p := rareAlphabetPrior n q
    ∃ (ω : State x.H) (hω : mixture (H := x.H) p σ ω),
      (∀ B, ω.read B = ((1-q : ℝ) : ℂ) * vacuum.read B + (q : ℂ) * highAverage.read B) ∧
      gain ⟨n+1, p, σ, ω, hω⟩ D =
        entropyWeight (1-q) + entropyWeight q + q * Real.log (n : ℝ) ∧
      MeanBound ω x.D.energy (m*c.mass) := by
  let σ : Fin (n+1) → State x.H := Fin.cases vacuum high
  let p := rareAlphabetPrior n q
  obtain ⟨ω, hω⟩ := finiteNormalMixture σ p (rarePrior_nonneg hq) (rarePrior_sum hn q)
  have hAvg (B : Op x.H) :
      ω.read B = ((1-q : ℝ) : ℂ) * vacuum.read B + (q : ℂ) * highAverage.read B := by
    rw [hω.2.2 B, hHighAvg.2.2 B, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [p, σ, rareAlphabetPrior, Fin.cases_zero, Fin.cases_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, show q * (1 / (n : ℝ)) = q / (n : ℝ) by ring]
  have hMean := rareAverage_mean x.D.energy vacuum highAverage ω hq hzero hprice hAvg
  refine ⟨ω, hω, hAvg, ?_, ⟨?_, hMean.2.trans hbudget⟩⟩
  · rw [gain_of_exactRead p σ ω hω D hread, rarePrior_entropy hn q]
  · exact hMean.1.trans (ENNReal.ofReal_le_ofReal hbudget)

set_option maxHeartbeats 500000 in
/-- The Shannon gain is attained in the original classical information predicate. -/
theorem rareAlphabet_information {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    (D : Measurement x.H M (n+1))
    (hread : ∀ i j, outcome D (Fin.cases vacuum high i) j = if i = j then 1 else 0)
    {q E m : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hzero : MeanBound vacuum x.D.energy 0) (hprice : MeanBound highAverage x.D.energy E)
    (hbudget : q*E ≤ m*c.mass) :
    information x M false m
      (ENNReal.ofReal (entropyWeight (1-q) + entropyWeight q + q * Real.log (n : ℝ))) := by
  obtain ⟨ω, hω, _, hgain, hMean⟩ :=
    rareAlphabet_witness x hn vacuum high highAverage hHighAvg D hread hq hzero hprice hbudget
  let a : Ensemble x.H := ⟨n+1, rareAlphabetPrior n q, Fin.cases vacuum high, ω, hω⟩
  have hgain' : gain a D = entropyWeight (1-q) + entropyWeight q + q * Real.log (n : ℝ) := hgain
  refine ⟨a, n+1, D, hMean, ?_⟩
  rw [hgain']

private theorem normalPull_positive {H K : Hilbert} (M : Operation H K) {B : Op K}
    (hB : 0 ≤ B) : 0 ≤ M.pull B := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← pullAdjoint, hp.isSelfAdjoint.adjoint_eq]
  · intro v
    rw [← inner_conj_symm (M.pull B v) v]
    obtain ⟨z, _, _, h⟩ := vectorNormal M v
    rw [h, Complex.conj_tsum]
    simp only [inner_conj_symm]
    exact tsum_nonneg fun n => hp.inner_nonneg_left (z n)

/-- Pull back the orthogonal register read through the supplied native channel. -/
def nativeLabelMeasurement {H : Hilbert} {M : Algebra H} {n : ℕ} (D : Channel H (Dits n))
    (hD : Accessible M D.pull) : Measurement H M n where
  effect j := D.pull (diag j)
  positive j := by
    apply normalPull_positive D.toOperation
    exact (InnerProductSpace.isStarProjection_rankOne_self
      ((EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one j)).nonneg
  complete := by
    rw [← map_sum, ← D.total]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simpa only [diag, mu, outer, ket, sum_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self]
      using (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr' x
  access j := hD (diag j)

theorem nativeLabelMeasurement_exact {H : Hilbert} {M : Algebra H} {n : ℕ}
    (D : Channel H (Dits n)) (hD : Accessible M D.pull) {σ : State H}
    {i : Fin n} (hi : Reduced D.pull σ (stateAt i)) (j : Fin n) :
    outcome (nativeLabelMeasurement D hD) σ j = if i = j then 1 else 0 := by
  change (σ.read (D.pull (diag j))).re = _
  rw [← hi (diag j)]
  have hi₁ : ‖(ket i : (Dits n).E)‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℂ).norm_eq_one i
  have he := pureRead (H := Dits n) (ket i) hi₁ (diag j)
  change (stateAt i).read (diag j) = _ at he
  rw [he]
  by_cases h : i = j
  · subst j
    simp [diag, mu, outer, ket, InnerProductSpace.rankOne_apply]
  · have horth : ⟪ket i, ket j⟫_ℂ = 0 := (EuclideanSpace.basisFun (Fin n) ℂ).inner_eq_zero h
    simp only [diag, mu, outer, InnerProductSpace.rankOne_apply, inner_smul_right,
      horth, mul_zero, Complex.zero_re, ite_eq_right h]

/-- The crossover supplier with a visible rare flag produces a classical gain
of at least the high alphabet's conditional gain times its prior probability. -/
theorem rareAlphabet_information_atCrossover {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    (D : Channel x.H (Dits (n+1))) (hD : Accessible M D.pull)
    (hNative : ∀ j : Fin (n+1), Reduced D.pull (Fin.cases vacuum high j) (stateAt j))
    {B μ K L : ℝ} (hB : 0 < B) (hμ : 0 ≤ μ) (hK : 0 < K)
    (hprob : μ ≤ K * oneDateCrossover B)
    (hcount : L * B ^ (69/32 : ℝ) ≤ Real.log (n : ℝ))
    (hzero : MeanBound vacuum x.D.energy 0)
    (hprice : MeanBound highAverage x.D.energy (K * oneDateCrossover B * c.mass)) :
    ∃ s, ENNReal.ofReal ((L * (μ/K)) * B ^ (33/32 : ℝ)) ≤ s ∧ information x M false μ s := by
  let q := μ / (K * oneDateCrossover B)
  have hden : 0 < K * oneDateCrossover B := mul_pos hK (Real.rpow_pos_of_pos hB _)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hμ hden.le, (div_le_one hden).mpr hprob⟩
  have hbudget : q * (K * oneDateCrossover B * c.mass) = μ*c.mass := by
    rw [← mul_assoc, show q * (K * oneDateCrossover B) = μ from div_mul_cancel₀ _ hden.ne']
  have hsh : ((L * (μ/K)) * B ^ (33/32 : ℝ)) ≤ q * Real.log (n : ℝ) := by
    calc
      _ = q * (L * B ^ (69/32 : ℝ)) := by
        rw [show q * (L * B ^ (69/32 : ℝ)) = L * (q * B ^ (69/32 : ℝ)) by ring,
          show q * B ^ (69/32 : ℝ) = (μ/K) * B ^ (33/32 : ℝ) from
            oneDateRareAlphabet_scale hB hK]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount hq.1
  have hflag : 0 ≤ entropyWeight (1-q) + entropyWeight q := add_nonneg
    (entropyWeight_nonneg_of_mem ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩)
    (entropyWeight_nonneg_of_mem hq)
  refine ⟨_, ENNReal.ofReal_le_ofReal (hsh.trans (le_add_of_nonneg_left hflag)), ?_⟩
  exact rareAlphabet_information x hn vacuum high highAverage hHighAvg (nativeLabelMeasurement D hD)
    (fun i j => nativeLabelMeasurement_exact D hD (hNative i) j) hq hzero hprice hbudget.le

/-- A radius bounded below by a fixed multiple of the mean gives the original
mass exponent, with the same native channel and the same prior. -/
theorem rareAlphabet_information_mass {c : Constants} (x : Realized c) {M : Algebra x.H}
    {n : ℕ} (hn : 0 < n) (vacuum : State x.H) (high : Fin n → State x.H)
    (highAverage : State x.H) (hHighAvg : mixture (fun _ => 1 / (n : ℝ)) high highAverage)
    (D : Channel x.H (Dits (n+1))) (hD : Accessible M D.pull)
    (hNative : ∀ j : Fin (n+1), Reduced D.pull (Fin.cases vacuum high j) (stateAt j))
    {B m K L β : ℝ} (hm : 0 < m) (hβ : 0 < β) (hBm : β*m ≤ B)
    (hK : 0 < K) (hL : 0 < L) (hprob : m ≤ K * oneDateCrossover B)
    (hcount : L * B ^ (69/32 : ℝ) ≤ Real.log (n : ℝ))
    (hzero : MeanBound vacuum x.D.energy 0)
    (hprice : MeanBound highAverage x.D.energy (K * oneDateCrossover B * c.mass)) :
    ∃ s, ENNReal.ofReal (((L/K) * β ^ (33/32 : ℝ)) * m ^ (65/32 : ℝ)) ≤ s ∧
      information x M false m s := by
  have hB : 0 < B := (mul_pos hβ hm).trans_le hBm
  obtain ⟨s, hs, hw⟩ := rareAlphabet_information_atCrossover x hn vacuum high highAverage
    hHighAvg D hD hNative hB hm.le hK hprob hcount hzero hprice
  refine ⟨s, (ENNReal.ofReal_le_ofReal ?_).trans hs, hw⟩
  calc
    _ = (L * (m/K)) * (β*m) ^ (33/32 : ℝ) := by
      rw [Real.mul_rpow hβ.le hm.le, ← oneDateMassExponent hm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hβ.le hm.le) hBm (by norm_num))
      (mul_nonneg hL.le (div_nonneg hm.le hK.le))

end QG.Scalar.Laboratory
