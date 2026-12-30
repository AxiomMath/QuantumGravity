import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Operators.Lines
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exact free-energy conjugation by the ordinary factor of a cut Weyl. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

variable {H : Hilbert}

def freeEnergyFrequency (h : ℝ) (k : Space3) : ℝ := h * ‖k‖

private theorem freeEnergyFrequency_measurable (h : ℝ) : Measurable (freeEnergyFrequency h) :=
  measurable_const.mul measurable_norm

def ordinaryFreeEnergyLinearLabel (h : ℝ) (g : Amp) : Amp :=
  Complex.I • weightAmp (freeEnergyFrequency h) g

def ordinaryFreeEnergyCenter (h : ℝ) (g : Amp) : ℝ :=
  ∫ k, freeEnergyFrequency h k * ∑ i : Component, ‖g k i‖ ^ 2

private theorem freeEnergy_wave (S : Sectors H) (h t : ℝ) {g : Amp} (hg : Amplitude g) :
    (S.fock h).energy.bounded (wave t) (S.expVec g) =
      S.expVec (sharpMomentumPhase (freeEnergyFrequency h) t g) := by
  rw [← sharpMomentumPhase_wave S (freeEnergyFrequency_measurable h) t hg]
  apply S.ext
  intro n
  have hFlight : (S.fock h).energy.bounded (wave t) =
      (S.fock h).charge.bounded (wave t ∘ Prod.fst) :=
    marginalBounded (S.fock h).charge measurable_fst (waveBB t)
  rw [hFlight]
  filter_upwards [S.charge_bounded (bb_comp (waveBB t) measurable_fst) n (S.expVec g),
    (sharpAdditiveObservable (freeEnergyFrequency h) (freeEnergyFrequency_measurable h)).spectral_bounded
      S (waveBB t) n (S.expVec g)] with k hc ha
  rw [hc, ha, Function.comp_apply, freeTotal_time]
  rfl

private theorem ordinary_displacement_power {h : ℝ} (hh : 0 < h) (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (m : ℕ) (hm : 0 < m)
    (hw : Amplitude (weightAmp (labelWeight (m + 1)) g))
    (t : ℝ) {v y : H.E} (hy : Graph ((S.fock h).energy.power m) v y) :
    (S.displacement (t • g) v) ∈ ((S.fock h).energy.power m).domain := by
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨X, hStone⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  obtain ⟨_, _, hreal⟩ := ordinary_linear_energy_graph S hh m
  obtain ⟨T, _, Q, _, _, _, hT, _, hQ⟩ := hreal hg hw hStone
  obtain ⟨z, hz, _⟩ := Removal.propagate_inverse hE hStone (ordinary_line S hg) m hm T Q hT hQ t y
  rw [(Removal.graphInverse_iff hE m _ _).mp hy]
  exact ((Removal.graphInverse_iff hE m _ _).mpr hz).choose

private theorem free_energy_pair_derivative {h : ℝ} {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp (freeEnergyFrequency h) g)) :
    HasDerivAt (fun t => pairAmp f (sharpMomentumPhase (freeEnergyFrequency h) t g))
      (Complex.I * pairAmp f (weightAmp (freeEnergyFrequency h) g)) 0 := by
  let P (t : ℝ) (k : Space3) (i : Component) :=
    conj (f k i) * (wave t ((freeEnergyFrequency h) k) * g k i)
  let D (t : ℝ) (k : Space3) (i : Component) :=
    Complex.I * wave t ((freeEnergyFrequency h) k) * (conj (f k i) * weightAmp (freeEnergyFrequency h) g k i)
  have hP (t : ℝ) (i : Component) : Integrable (fun k => P t k i) volume :=
    (hf.1 i).star.integrable_mul
      ((sharpMomentumPhase_valid (freeEnergyFrequency_measurable h) t hg).1 i)
  have hD (t : ℝ) (k : Space3) (i : Component) :
      HasDerivAt (fun r => P r k i) (D t k i) t := by
    have h := ((((hasDerivAt_id' t).mul_const ((freeEnergyFrequency h) k)).ofReal_comp).const_mul
      Complex.I).cexp
    convert ((h.mul_const (g k i)).const_mul (conj (f k i))) using 1
    all_goals simp [P, D, weightAmp, wave] <;> ring
  have hDb (t : ℝ) (k : Space3) (i : Component) :
      ‖D t k i‖ = ‖conj (f k i) * weightAmp (freeEnergyFrequency h) g k i‖ := by
    simp [D, waveNorm]
  have hIntegral (i : Component) : HasDerivAt (fun t => ∫ k, P t k i)
      (Complex.I * ∫ k, conj (f k i) * weightAmp (freeEnergyFrequency h) g k i) 0 := by
    have hI := (hf.1 i).star.integrable_mul (hw.1 i)
    have hD0 : AEStronglyMeasurable (fun k => D 0 k i) volume :=
      ((hI.const_mul Complex.I).aestronglyMeasurable).congr
        (ae_of_all _ fun k => by simp [D, wave])
    have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (by simp) (Eventually.of_forall fun t => (hP t i).aestronglyMeasurable)
      (hP 0 i) hD0 (ae_of_all _ fun k t _ => (hDb t k i).le) hI.norm
      (ae_of_all _ fun k t _ => hD t k i)).2
    have hEq : (∫ k, D 0 k i) = Complex.I * ∫ k, conj (f k i) * weightAmp (freeEnergyFrequency h) g k i := by
      simp only [D, waveZero, Pi.one_apply, mul_one, integral_const_mul]
    exact hEq ▸ hint
  have hp (t : ℝ) : pairAmp f (sharpMomentumPhase (freeEnergyFrequency h) t g) = ∑ i, ∫ k, P t k i := by
    exact integral_finsetSum _ fun i _ => hP t i
  have hd : pairAmp f (weightAmp (freeEnergyFrequency h) g) =
      ∑ i, ∫ k, conj (f k i) * weightAmp (freeEnergyFrequency h) g k i :=
    integral_finsetSum _ fun i _ => (hf.1 i).star.integrable_mul (hw.1 i)
  simp_rw [hp, hd, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => hIntegral i

private theorem free_energy_coherent_pair {h : ℝ} (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hw : Amplitude (weightAmp (freeEnergyFrequency h) g))
    {y : H.E} (hy : Graph (((S.fock h).energy)).operator (S.expVec g) y) :
    ⟪S.expVec f, y⟫_ℂ =
      pairAmp f (weightAmp (freeEnergyFrequency h) g) * Complex.exp (pairAmp f g) := by
  let A := ((S.fock h).energy)
  let q (t : ℝ) : Unitary H H := unitaryPhase A (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hs : Stone A q := stoneOfGroup A fun _ _ => rfl
  have h₁ := ((innerSL ℂ (S.expVec f)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hs.2 _ y).mpr hy)
  change HasDerivAt (fun t => ⟪S.expVec f, A.bounded (wave t) (S.expVec g)⟫_ℂ)
    ⟪S.expVec f, Complex.I • y⟫_ℂ 0 at h₁
  change HasDerivAt (fun t => ⟪S.expVec f, (S.fock h).energy.bounded (wave t) (S.expVec g)⟫_ℂ)
    ⟪S.expVec f, Complex.I • y⟫_ℂ 0 at h₁
  simp_rw [freeEnergy_wave S h _ hg,
    S.coherent_pair hf (sharpMomentumPhase_valid (freeEnergyFrequency_measurable h) _ hg),
    inner_smul_right] at h₁
  have h₂ := (free_energy_pair_derivative hf hg hw).cexp
  have hzero : sharpMomentumPhase (freeEnergyFrequency h) 0 g = g := by
    funext k
    simp [sharpMomentumPhase, wave]
  rw [hzero] at h₂
  exact mul_left_cancel₀ Complex.I_ne_zero (by
    rw [h₁.unique h₂]
    ring)

private theorem free_energy_weight_add (h : ℝ) (g f : Amp) :
    weightAmp (freeEnergyFrequency h) (g + f) = weightAmp (freeEnergyFrequency h) g + weightAmp (freeEnergyFrequency h) f := by
  funext k
  exact smul_add _ _ _

private theorem free_energy_weight_pair (h : ℝ) (g f : Amp) :
    pairAmp (weightAmp (freeEnergyFrequency h) g) f = pairAmp g (weightAmp (freeEnergyFrequency h) f) := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem free_energy_center_pair (h : ℝ) (g : Amp) :
    pairAmp g (weightAmp (freeEnergyFrequency h) g) = (ordinaryFreeEnergyCenter h g : ℂ) := by
  rw [ordinaryFreeEnergyCenter, ← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  simp only [weightAmp, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.conj_mul']
  ring

private theorem free_energy_coherent_conjugation {h : ℝ} (S : Sectors H) {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f) (hgw : Amplitude (weightAmp (freeEnergyFrequency h) g))
    (hfw : Amplitude (weightAmp (freeEnergyFrequency h) f))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • ordinaryFreeEnergyLinearLabel h g)))
    {d y : H.E}
    (hd : Graph (((S.fock h).energy)).operator (S.expVec f) d)
    (hy : Graph (((S.fock h).energy)).operator (S.displacement g (S.expVec f)) y) :
    ∃ z, Graph X.operator (S.expVec f) z ∧
      (S.displacement g).symm y = d + z + (ordinaryFreeEnergyCenter h g : ℂ) • S.expVec f := by
  let U := S.displacement g
  let B := ((S.fock h).energy)
  let α := shiftCoeff g f
  have hlabel : Amplitude (ordinaryFreeEnergyLinearLabel h g) := amplitude_smul _ hgw
  obtain ⟨z, hz, hsym⟩ := ordinary_graph S hlabel hf hX
  refine ⟨z, hz, eqByTotal S.total ?_⟩
  rintro ⟨a, ha⟩
  change ⟪S.expVec a, U.symm y⟫_ℂ = _
  have hu : U (S.expVec f) = α • S.expVec (g+f) := S.ordinary hg hf
  have hα : α ≠ 0 := Complex.exp_ne_zero _
  have hy' : Graph B.operator (S.expVec (g+f)) (α⁻¹ • y) := by
    have hh : Graph B.operator (α⁻¹ • U (S.expVec f)) (α⁻¹ • y) :=
      graphMem.mpr (B.operator.graph.smul_mem α⁻¹ (graphMem.mp hy))
    rwa [hu, smul_smul, inv_mul_cancel₀ hα, one_smul] at hh
  have hpair := free_energy_coherent_pair S (amplitude_add hg ha) (amplitude_add hg hf)
    (by rw [free_energy_weight_add]; exact amplitude_add hgw hfw) hy'
  have hUnit := U.inner_map_map (S.expVec a) (S.expVec f)
  have hAct : U (S.expVec a) = shiftCoeff g a • S.expVec (g+a) := S.ordinary hg ha
  rw [hAct, hu, inner_smul_left, inner_smul_right,
    S.coherent_pair (amplitude_add hg ha) (amplitude_add hg hf), S.coherent_pair ha hf] at hUnit
  rw [inner_smul_right] at hpair
  have hval : ⟪S.expVec (g+a), y⟫_ℂ =
      α * (pairAmp (g+a) (weightAmp (freeEnergyFrequency h) (g+f)) * Complex.exp (pairAmp (g+a) (g+f))) := by
    rw [← hpair, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  rw [← U.inner_map_map, U.apply_symm_apply, hAct, inner_smul_left, hval,
    inner_add_right, inner_add_right, inner_smul_right,
    free_energy_coherent_pair S ha hf hfw hd, hsym ha, S.coherent_pair ha hf]
  rw [show conj (shiftCoeff g a) *
      (α * (pairAmp (g+a) (weightAmp (freeEnergyFrequency h) (g+f)) * Complex.exp (pairAmp (g+a) (g+f)))) =
      pairAmp (g+a) (weightAmp (freeEnergyFrequency h) (g+f)) *
        (conj (shiftCoeff g a) * (α * Complex.exp (pairAmp (g+a) (g+f)))) by ring, hUnit]
  rw [free_energy_weight_add, pair_add_left hg ha (amplitude_add hgw hfw),
    pair_add_right hgw hfw hg, pair_add_right hgw hfw ha,
    free_energy_center_pair, ← free_energy_weight_pair h g f]
  simp only [ordinaryFreeEnergyLinearLabel, pair_smul_left, pair_smul_right, Complex.conj_I]
  linear_combination (pairAmp a (weightAmp (freeEnergyFrequency h) g) +
    pairAmp (weightAmp (freeEnergyFrequency h) g) f) * Complex.exp (pairAmp a f) * Complex.I_sq

private theorem free_energy_weight_bounded_label {h : ℝ} (hh : 0 < h) {z : Label}
    (hz : BoundedLabel h z) : Amplitude (weightAmp (freeEnergyFrequency h) (amplitude h z)) := by
  let f := amplitude h z
  have hf := amplitude_valid hh z
  obtain ⟨R, hR⟩ := hz.2
  refine ⟨fun i => ((hf.1 i).norm.const_mul (h * max R 0)).mono' ?_ ?_, ?_⟩
  · exact ((freqMeas.comp (freeEnergyFrequency_measurable h)).aestronglyMeasurable).mul
      (hf.1 i).aestronglyMeasurable
  · apply ae_of_all
    intro k
    by_cases hk : ‖k‖ ≤ max R 0
    · change ‖(((freeEnergyFrequency h) k : ℝ) : ℂ) * f k i‖ ≤ (h * max R 0) * ‖f k i‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [freeEnergyFrequency]; positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hh.le) (norm_nonneg _)
    · have h : f k = 0 := hR k ((le_max_left _ _).trans_lt (lt_of_not_ge hk))
      simp [weightAmp, f] at h ⊢
      rw [h]
      simp
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

/-- Conjugating the actual free-energy graph by ordinary displacement adds
one real linear Stone generator and the coherent free energy. -/
theorem ordinaryFreeEnergy_conjugation {h : ℝ} (hh : 0 < h) (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hgw : Amplitude (weightAmp (freeEnergyFrequency h) g))
    (hhigh : Amplitude (weightAmp (labelWeight 2) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • ordinaryFreeEnergyLinearLabel h g)))
    {v d z : H.E} (hd : Graph (S.fock h).energy.operator v d)
    (hz : Graph X.operator v z) :
    Graph (S.fock h).energy.operator (S.displacement g v)
      (S.displacement g (d + z + (ordinaryFreeEnergyCenter h g : ℂ) • v)) := by
  let U := S.displacement g
  let B := (S.fock h).energy
  have hD {v d : H.E} (hd : Graph B.operator v d) : ∃ y, Graph B.operator (U v) y := by
    have hp : Graph (B.power ((1 : ℕ) : ℝ)) v (d + v) := by
      rw [Nat.cast_one]
      exact (powerOne B v d).mpr hd
    obtain ⟨w, hw⟩ := graphExists.mp (ordinary_displacement_power hh S hg 1 (by decide) hhigh 1 hp)
    rw [one_smul, Nat.cast_one] at hw
    exact ⟨w - U v, (powerOne B _ _).mp (by rwa [sub_add_cancel])⟩
  obtain ⟨y, hy⟩ := hD hd
  have hB := symmetricOfSelfAdjoint (B.real id measurable_id)
  have hXs := symmetricOfSelfAdjoint (X.real id measurable_id)
  have hTotal : Total (fun q : {q : Label // BoundedLabel h q} =>
      S.expVec (amplitude h q.val)) := by
    rw [totalSpan]
    rw [show (Set.range fun q : {q : Label // BoundedLabel h q} =>
      S.expVec (amplitude h q.val)) =
        (fun q => S.expVec (amplitude h q)) '' {q | BoundedLabel h q} by
      ext y
      exact ⟨fun ⟨q, h⟩ => ⟨q.val, q.property, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩⟩]
    exact S.annular_dense hh
  have he : U.symm y = d + z + (ordinaryFreeEnergyCenter h g : ℂ) • v := by
    apply eqByTotal hTotal
    rintro ⟨q, hq⟩
    let f := amplitude h q
    let w := S.expVec f
    change ⟪w, U.symm y⟫_ℂ = ⟪w, _⟫_ℂ
    have hmem : w ∈ (B.power 1).domain :=
      (S.energyScale hh).core zero_le_one |>.1 (Submodule.subset_span ⟨q, hq, rfl⟩)
    rw [powerOneDomain] at hmem
    obtain ⟨d₀, hd₀⟩ := graphExists.mp hmem
    obtain ⟨y₀, hy₀⟩ := hD hd₀
    obtain ⟨z₀, hz₀, he₀⟩ := free_energy_coherent_conjugation S hg (amplitude_valid hh q)
      hgw (free_energy_weight_bounded_label hh hq) hX hd₀ hy₀
    change U.symm y₀ = d₀ + z₀ + (ordinaryFreeEnergyCenter h g : ℂ) • w at he₀
    have hInner := U.inner_map_map (U.symm y₀) v
    rw [U.apply_symm_apply, he₀] at hInner
    rw [← U.inner_map_map, U.apply_symm_apply, ← symmetricPair hB hy₀ hy, hInner,
      inner_add_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      symmetricPair hB hd₀ hd, symmetricPair hXs hz₀ hz, inner_add_right,
      inner_add_right, inner_smul_right]
  have hmap := congrArg U he
  rw [U.apply_symm_apply] at hmap
  exact hmap ▸ hy

end QG.Scalar.Integration
