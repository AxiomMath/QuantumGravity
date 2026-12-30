import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Probes.Moments.ResponseSquareResidual
import QG.Scalar.Fields.Probes.Moments.ResponseCoherentSquare
import QG.Scalar.Fields.Returns.Closing.LargeReturnDomains
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exact centered square graph through the ordinary part of the installed kick. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_square_dilation_phase from QG.Scalar.Fields.Probes.Moments.ResponseSquareResidual
open private unitary_displacement from QG.Boson.WhiteActions
open private sharpMomentumPhase_wave from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

variable {H : Hilbert}

private abbrev squareFreq (k : Space3) : ℝ := ‖k‖ ^ (2 : ℕ)

def responseSquareSpectrum (S : Sectors H) : Spectrum H := responseSquareObservable.spectral S

def responseSquareLinearLabel (g : Amp) : Amp := Complex.I • weightAmp squareFreq g

/-- Realize the ordinary Stone generator on the full first cut-energy graph
    and move each higher integer graph past one linear insertion. -/
theorem response_ordinary_linear_graph {c : Constants} (S : Sectors H)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 1)) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∃ T U Q : Op H, ‖T‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖U‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        ‖Q‖ ≤ C * normAmp (weightAmp (labelWeight (m + 1)) g) ∧
        (∀ v, Graph X.operator (Removal.graphInverse (S.fock c.hbar).energy 1 v) (T v)) ∧
        (∀ v, T (Removal.graphInverse (S.fock c.hbar).energy m v) =
          Removal.graphInverse (S.fock c.hbar).energy m (U v)) ∧
        (∀ v, T (Removal.graphInverse (S.fock c.hbar).energy m v) -
          Removal.graphInverse (S.fock c.hbar).energy m (T v) =
          Removal.graphInverse (S.fock c.hbar).energy m
            (Q (Removal.graphInverse (S.fock c.hbar).energy 1 v))) :=
  ordinary_linear_energy_graph S c.quantum m

private theorem ordinary_displacement_power {c : Constants} (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (m : ℕ) (hm : 0 < m)
    (hw : Amplitude (weightAmp (labelWeight (m + 1)) g))
    (t : ℝ) {v y : H.E} (hy : Graph ((S.fock c.hbar).energy.power m) v y) :
    (S.displacement (t • g) v) ∈ ((S.fock c.hbar).energy.power m).domain := by
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨X, hStone⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  obtain ⟨_, _, hreal⟩ := response_ordinary_linear_graph (c := c) S m
  obtain ⟨T, _, Q, _, _, _, hT, _, hQ⟩ := hreal hg hw hStone
  obtain ⟨z, hz, _⟩ := Removal.propagate_inverse hE hStone (ordinary_line S hg) m hm T Q hT hQ t y
  rw [(Removal.graphInverse_iff hE m _ _).mp hy]
  exact ((Removal.graphInverse_iff hE m _ _).mpr hz).choose

private theorem responseSquareMoment_one {S : Sectors H} (a : ℝ) {v y : H.E} :
    Graph (responseSquareMoment S a 1) v y ↔
      Graph (responseSquareSpectrum S).operator v (y + (a : ℂ) • v) := by
  let A := responseSquareSpectrum S
  have h := shiftGraph A (-a) v (y + (a : ℂ) • v)
  simpa [responseSquareMoment, A, responseSquareSpectrum, sub_eq_add_neg, ← Complex.coe_smul] using h

private theorem response_square_graph {c : Constants} (S : Sectors H) {v u : H.E}
    (hv : Graph ((S.fock c.hbar).energy.power 2) v u) :
    ∃ y, Graph (responseSquareSpectrum S).operator v y ∧
      ‖y‖ ≤ (c.hbar ^ 2)⁻¹ * ‖u‖ := by
  obtain ⟨y, hy, hnorm⟩ := response_square_residual_moment c S 1
    (by simpa only [Nat.cast_one, mul_one] using hv)
  exact ⟨y, by simpa using (responseSquareMoment_one 0).mp hy, by simpa using hnorm⟩

private theorem square_pair_derivative {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp squareFreq g)) :
    HasDerivAt (fun t => pairAmp f (sharpMomentumPhase squareFreq t g))
      (Complex.I * pairAmp f (weightAmp squareFreq g)) 0 := by
  let P (t : ℝ) (k : Space3) (i : Component) :=
    conj (f k i) * (wave t (squareFreq k) * g k i)
  let D (t : ℝ) (k : Space3) (i : Component) :=
    Complex.I * wave t (squareFreq k) * (conj (f k i) * weightAmp squareFreq g k i)
  have hP (t : ℝ) (i : Component) : Integrable (fun k => P t k i) volume :=
    (hf.1 i).star.integrable_mul
      ((sharpMomentumPhase_valid (measurable_norm.pow_const 2) t hg).1 i)
  have hD (t : ℝ) (k : Space3) (i : Component) :
      HasDerivAt (fun r => P r k i) (D t k i) t := by
    have h := ((((hasDerivAt_id' t).mul_const (squareFreq k)).ofReal_comp).const_mul
      Complex.I).cexp
    convert ((h.mul_const (g k i)).const_mul (conj (f k i))) using 1
    all_goals simp [P, D, weightAmp, wave] <;> ring
  have hDb (t : ℝ) (k : Space3) (i : Component) :
      ‖D t k i‖ = ‖conj (f k i) * weightAmp squareFreq g k i‖ := by
    simp [D, waveNorm]
  have h (i : Component) : HasDerivAt (fun t => ∫ k, P t k i)
      (Complex.I * ∫ k, conj (f k i) * weightAmp squareFreq g k i) 0 := by
    have hI := (hf.1 i).star.integrable_mul (hw.1 i)
    have hD0 : AEStronglyMeasurable (fun k => D 0 k i) volume :=
      ((hI.const_mul Complex.I).aestronglyMeasurable).congr
        (ae_of_all _ fun k => by simp [D, wave])
    have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (by simp) (Eventually.of_forall fun t => (hP t i).aestronglyMeasurable)
      (hP 0 i) hD0 (ae_of_all _ fun k t _ => (hDb t k i).le) hI.norm
      (ae_of_all _ fun k t _ => hD t k i)).2
    have hEq : (∫ k, D 0 k i) = Complex.I * ∫ k, conj (f k i) * weightAmp squareFreq g k i := by
      simp only [D, waveZero, Pi.one_apply, mul_one, integral_const_mul]
    exact hEq ▸ hint
  have hp (t : ℝ) : pairAmp f (sharpMomentumPhase squareFreq t g) = ∑ i, ∫ k, P t k i := by
    exact integral_finsetSum _ fun i _ => hP t i
  have hd : pairAmp f (weightAmp squareFreq g) =
      ∑ i, ∫ k, conj (f k i) * weightAmp squareFreq g k i :=
    integral_finsetSum _ fun i _ => (hf.1 i).star.integrable_mul (hw.1 i)
  simp_rw [hp, hd, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => h i

private theorem response_square_coherent_pair (S : Sectors H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hw : Amplitude (weightAmp squareFreq g))
    {y : H.E} (hy : Graph (responseSquareSpectrum S).operator (S.expVec g) y) :
    ⟪S.expVec f, y⟫_ℂ =
      pairAmp f (weightAmp squareFreq g) * Complex.exp (pairAmp f g) := by
  let A := responseSquareSpectrum S
  let q (t : ℝ) : Unitary H H := unitaryPhase A (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hs : Stone A q := stoneOfGroup A fun _ _ => rfl
  have h₁ := ((innerSL ℂ (S.expVec f)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hs.2 _ y).mpr hy)
  change HasDerivAt (fun t => ⟪S.expVec f, A.bounded (wave t) (S.expVec g)⟫_ℂ)
    ⟪S.expVec f, Complex.I • y⟫_ℂ 0 at h₁
  simp_rw [show A = (sharpAdditiveObservable squareFreq
    (measurable_norm.pow_const 2)).spectral S from rfl, sharpMomentumPhase_wave S _ _ hg,
    S.coherent_pair hf (sharpMomentumPhase_valid (measurable_norm.pow_const 2) _ hg),
    inner_smul_right] at h₁
  have h₂ := (square_pair_derivative hf hg hw).cexp
  have hzero : sharpMomentumPhase squareFreq 0 g = g := by
    funext k
    simp [sharpMomentumPhase, wave]
  rw [hzero] at h₂
  exact mul_left_cancel₀ Complex.I_ne_zero (by
    rw [h₁.unique h₂]
    ring)

private theorem square_weight_add (g f : Amp) :
    weightAmp squareFreq (g + f) = weightAmp squareFreq g + weightAmp squareFreq f := by
  funext k
  exact smul_add _ _ _

private theorem square_weight_pair (g f : Amp) :
    pairAmp (weightAmp squareFreq g) f = pairAmp g (weightAmp squareFreq f) := by
  apply integral_congr_ae
  apply ae_of_all
  intro k
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem square_center_pair (g : Amp) :
    pairAmp g (weightAmp squareFreq g) = (responseCoherentSquareCenter g : ℂ) := by
  rw [responseCoherentSquareCenter, ← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  simp only [ScalarModel.sq, weightAmp, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.conj_mul']
  ring

private theorem square_coherent_conjugation (S : Sectors H) {g f : Amp}
    (hg : Amplitude g) (hf : Amplitude f) (hgw : Amplitude (weightAmp squareFreq g))
    (hfw : Amplitude (weightAmp squareFreq f))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • responseSquareLinearLabel g)))
    {d y : H.E}
    (hd : Graph (responseSquareSpectrum S).operator (S.expVec f) d)
    (hy : Graph (responseSquareSpectrum S).operator (S.displacement g (S.expVec f)) y) :
    ∃ z, Graph X.operator (S.expVec f) z ∧
      (S.displacement g).symm y = d + z + (responseCoherentSquareCenter g : ℂ) • S.expVec f := by
  let U := S.displacement g
  let B := responseSquareSpectrum S
  let α := shiftCoeff g f
  have hlabel : Amplitude (responseSquareLinearLabel g) := amplitude_smul _ hgw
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
  have hpair := response_square_coherent_pair S (amplitude_add hg ha) (amplitude_add hg hf)
    (by rw [square_weight_add]; exact amplitude_add hgw hfw) hy'
  have hUnit := U.inner_map_map (S.expVec a) (S.expVec f)
  have hAct : U (S.expVec a) = shiftCoeff g a • S.expVec (g+a) := S.ordinary hg ha
  rw [hAct, hu, inner_smul_left, inner_smul_right,
    S.coherent_pair (amplitude_add hg ha) (amplitude_add hg hf), S.coherent_pair ha hf] at hUnit
  rw [inner_smul_right] at hpair
  have hval : ⟪S.expVec (g+a), y⟫_ℂ =
      α * (pairAmp (g+a) (weightAmp squareFreq (g+f)) * Complex.exp (pairAmp (g+a) (g+f))) := by
    rw [← hpair, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  rw [← U.inner_map_map, U.apply_symm_apply, hAct, inner_smul_left, hval,
    inner_add_right, inner_add_right, inner_smul_right,
    response_square_coherent_pair S ha hf hfw hd, hsym ha, S.coherent_pair ha hf]
  rw [show conj (shiftCoeff g a) *
      (α * (pairAmp (g+a) (weightAmp squareFreq (g+f)) * Complex.exp (pairAmp (g+a) (g+f)))) =
      pairAmp (g+a) (weightAmp squareFreq (g+f)) *
        (conj (shiftCoeff g a) * (α * Complex.exp (pairAmp (g+a) (g+f)))) by ring, hUnit]
  rw [square_weight_add, pair_add_left hg ha (amplitude_add hgw hfw),
    pair_add_right hgw hfw hg, pair_add_right hgw hfw ha,
    square_center_pair, ← square_weight_pair g f]
  simp only [responseSquareLinearLabel, pair_smul_left, pair_smul_right, Complex.conj_I]
  linear_combination (pairAmp a (weightAmp squareFreq g) +
    pairAmp (weightAmp squareFreq g) f) * Complex.exp (pairAmp a f) * Complex.I_sq

private theorem square_weight_bounded_label {c : Constants} {z : Label}
    (hz : BoundedLabel c.hbar z) : Amplitude (weightAmp squareFreq (amplitude c.hbar z)) := by
  let f := amplitude c.hbar z
  have hf := amplitude_valid c.quantum z
  obtain ⟨R, hR⟩ := hz.2
  refine ⟨fun i => ((hf.1 i).norm.const_mul ((max R 0)^2)).mono' ?_ ?_, ?_⟩
  · exact ((freqMeas.comp (measurable_norm.pow_const 2)).aestronglyMeasurable).mul
      (hf.1 i).aestronglyMeasurable
  · apply ae_of_all
    intro k
    by_cases hk : ‖k‖ ≤ max R 0
    · change ‖((squareFreq k : ℝ) : ℂ) * f k i‖ ≤ (max R 0)^2 * ‖f k i‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk _) (norm_nonneg _)
    · have h : f k = 0 := hR k ((le_max_left _ _).trans_lt (lt_of_not_ge hk))
      simp [weightAmp, f] at h ⊢
      rw [h]
      simp
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

/-- The exact centered square on an ordinarily displaced residual equals the
    displacement of the diagonal and the single real linear Stone insertion.
    Both sides refer to the same input vector. -/
theorem response_square_conjugation {c : Constants} (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hgw : Amplitude (weightAmp squareFreq g))
    (hhigh : Amplitude (weightAmp (labelWeight 3) g))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • responseSquareLinearLabel g)))
    {v u d z : H.E} (hv : Graph ((S.fock c.hbar).energy.power 2) v u)
    (hd : Graph (responseSquareSpectrum S).operator v d)
    (hz : Graph X.operator v z) :
    Graph (responseSquareMoment S (responseCoherentSquareCenter g) 1) (S.displacement g v)
      (S.displacement g (d + z)) := by
  let U := S.displacement g
  let B := responseSquareSpectrum S
  have hD {v u : H.E} (hv : Graph ((S.fock c.hbar).energy.power 2) v u) :
      ∃ y, Graph B.operator (U v) y := by
    obtain ⟨w, hw⟩ := graphExists.mp (ordinary_displacement_power S hg 2 (by decide) hhigh 1 hv)
    rw [one_smul] at hw
    obtain ⟨y, hy, _⟩ := response_square_graph S hw
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hD hv
  have hB := symmetricOfSelfAdjoint (B.real id measurable_id)
  have hXs := symmetricOfSelfAdjoint (X.real id measurable_id)
  have hTotal : Total (fun q : {q : Label // BoundedLabel c.hbar q} =>
      S.expVec (amplitude c.hbar q.val)) := by
    rw [totalSpan]
    rw [show (Set.range fun q : {q : Label // BoundedLabel c.hbar q} =>
      S.expVec (amplitude c.hbar q.val)) =
        (fun q => S.expVec (amplitude c.hbar q)) '' {q | BoundedLabel c.hbar q} by
      ext y
      exact ⟨fun ⟨q, h⟩ => ⟨q.val, q.property, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨q, hq⟩, h⟩⟩]
    exact S.annular_dense c.quantum
  have he : U.symm y = d + z + (responseCoherentSquareCenter g : ℂ) • v := by
    apply eqByTotal hTotal
    rintro ⟨q, hq⟩
    let f := amplitude c.hbar q
    let w := S.expVec f
    change ⟪w, U.symm y⟫_ℂ = ⟪w, _⟫_ℂ
    have hmem : w ∈ ((S.fock c.hbar).energy.power 2).domain :=
      (S.energyScale c.quantum).core (by norm_num : (0 : ℝ) ≤ 2) |>.1
        (Submodule.subset_span ⟨q, hq, rfl⟩)
    obtain ⟨p, hp⟩ := graphExists.mp hmem
    obtain ⟨d₀, hd₀, _⟩ := response_square_graph S hp
    obtain ⟨y₀, hy₀⟩ := hD hp
    obtain ⟨z₀, hz₀, he₀⟩ := square_coherent_conjugation S hg (amplitude_valid c.quantum q)
      hgw (square_weight_bounded_label hq) hX hd₀ hy₀
    change U.symm y₀ = d₀ + z₀ + (responseCoherentSquareCenter g : ℂ) • w at he₀
    have hInner := U.inner_map_map (U.symm y₀) v
    rw [U.apply_symm_apply, he₀] at hInner
    rw [← U.inner_map_map, U.apply_symm_apply, ← symmetricPair hB hy₀ hy, hInner,
      inner_add_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      symmetricPair hB hd₀ hd, symmetricPair hXs hz₀ hz, inner_add_right,
      inner_add_right, inner_smul_right]
  apply (responseSquareMoment_one _).mpr
  have hmap := congrArg U he
  rw [U.apply_symm_apply, map_add, map_smul] at hmap
  exact hmap ▸ hy

private theorem response_square_dilate_displacement (S : Sectors H)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.scaling L (S.displacement f v) = S.displacement (dilate L f) (S.scaling L v) :=
  unitary_displacement S _ _ (dilate_valid hL)
    (fun g f => by funext k i; simp [dilate, mul_add])
    (dilate_pair hL) (fun {_} h => S.scalingLaw L hL _ h) hf v

private theorem square_weight_smul (w : Space3 → ℝ) (a : ℂ) (f : Amp) :
    weightAmp w (a • f) = a • weightAmp w f := by
  funext k
  change (w k : ℂ) • (a • f k) = a • ((w k : ℂ) • f k)
  exact smul_comm _ _ _

private theorem responseSquareLinearLabel_smul (a : ℝ) (f : Amp) :
    responseSquareLinearLabel (a • f) = a • responseSquareLinearLabel f := by
  change responseSquareLinearLabel ((a : ℂ) • f) = (a : ℂ) • responseSquareLinearLabel f
  rw [responseSquareLinearLabel, square_weight_smul, smul_comm]
  rfl

private theorem response_square_spectrum_dilation (S : Sectors H)
    {L : ℝ} (hL : 0 < L) {v d : H.E} (hd : Graph (responseSquareSpectrum S).operator v d) :
    Graph (responseSquareSpectrum S).operator (S.scaling L v) ((L^2)⁻¹ • S.scaling L d) := by
  let A := responseSquareSpectrum S
  let q (t : ℝ) : Unitary H H := unitaryPhase A (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hs : Stone A q := stoneOfGroup A fun _ _ => rfl
  have hd₀ := (hs.2 v d).mpr hd
  have hpar : HasDerivAt (fun t : ℝ => t / L^2) (L^2)⁻¹ 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' (0 : ℝ)).mul_const (L^2)⁻¹)
  let hh := (unitaryOp (S.scaling L)).restrictScalars ℝ
  have h := hh.hasFDerivAt.comp_hasDerivAt 0
    ((by simpa only [zero_div] using hd₀ :
      HasDerivAt (fun t => q t v) (Complex.I • d) (0/L^2)).scomp 0 hpar)
  apply (hs.2 _ _).mp
  change HasDerivAt (fun t => A.bounded (wave t) (S.scaling L v))
    (Complex.I • ((L^2)⁻¹ • S.scaling L d)) 0
  simp_rw [show ∀ t, A.bounded (wave t) (S.scaling L v) =
    S.scaling L (A.bounded (wave (t/L^2)) v) from fun t => response_square_dilation_phase S hL t v]
  have h' : HasDerivAt (fun t => S.scaling L (A.bounded (wave (t/L^2)) v))
      (S.scaling L ((L^2)⁻¹ • (Complex.I • d))) 0 := by
    exact h
  rw [smul_comm ((L^2)⁻¹ : ℝ) Complex.I d, map_smul] at h'
  simpa only [← Complex.coe_smul, map_smul] using h'

/-- Conjugation in comoving coordinates, with the exact physical center and
    coefficients (L^{-2}) for the diagonal and (L^{-1}) for the linear term. -/
theorem response_dilated_square_conjugation {c : Constants} (S : Sectors H)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hfw : Amplitude (weightAmp squareFreq f))
    (hhigh : Amplitude (weightAmp (labelWeight 3) f))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • responseSquareLinearLabel f)))
    {v u d z : H.E} (hv : Graph ((S.fock c.hbar).energy.power 2) v u)
    (hd : Graph (responseSquareSpectrum S).operator v d)
    (hz : Graph X.operator v z) :
    let U := (S.displacement (L • f)).trans (S.scaling L)
    Graph (responseSquareMoment S (responseCoherentSquareCenter f) 1) (U v)
      (U ((L^2)⁻¹ • d + L⁻¹ • z)) := by
  let g := L • f
  let U := (S.displacement g).trans (S.scaling L)
  have hg : Amplitude g := amplitude_smul (L : ℂ) hf
  have hgw : Amplitude (weightAmp squareFreq g) := by
    change Amplitude (weightAmp squareFreq ((L : ℂ) • f))
    rw [square_weight_smul]
    exact amplitude_smul _ hfw
  have hgh : Amplitude (weightAmp (labelWeight 3) g) := by
    change Amplitude (weightAmp (labelWeight 3) ((L : ℂ) • f))
    rw [square_weight_smul]
    exact amplitude_smul _ hhigh
  have hlabel : Amplitude (responseSquareLinearLabel g) := amplitude_smul _ hgw
  obtain ⟨Y, hY⟩ := stone_exists _ (ordinary_line S hlabel) (ordinary_continuous S hlabel)
  have hz' : Graph Y.operator v (L • z) := by
    apply (hY.2 _ _).mp
    have hpar : HasDerivAt (fun t : ℝ => t * L) L 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const L
    have h := (by simpa only [zero_mul] using (hX.2 v z).mpr hz :
      HasDerivAt (fun t => S.displacement (t • responseSquareLinearLabel f) v)
        (Complex.I • z) (0*L)).scomp 0 hpar
    change HasDerivAt (fun t => S.displacement ((t * L) • responseSquareLinearLabel f) v)
      (L • (Complex.I • z)) 0 at h
    change HasDerivAt (fun t => S.displacement (t • responseSquareLinearLabel g) v)
      (Complex.I • (L • z)) 0
    rw [show responseSquareLinearLabel g = L • responseSquareLinearLabel f from
      responseSquareLinearLabel_smul L f, smul_comm Complex.I L z]
    simpa only [mul_smul] using h
  have hc : responseCoherentSquareCenter g = L^2 * responseCoherentSquareCenter f := by
    simp only [responseCoherentSquareCenter, ScalarModel.sq, g, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hL.le, mul_pow, ← Finset.mul_sum, ← integral_const_mul]
    congr 1
    funext k
    ring
  have hh := (responseSquareMoment_one _).mp (response_square_conjugation S hg hgw hgh hY hv hd hz')
  rw [hc] at hh
  have hs := response_square_spectrum_dilation S hL hh
  apply (responseSquareMoment_one _).mpr
  change Graph (responseSquareSpectrum S).operator (U v)
    (U ((L^2)⁻¹ • d + L⁻¹ • z) + (responseCoherentSquareCenter f : ℂ) • U v)
  have he : U ((L^2)⁻¹ • d + L⁻¹ • z) + (responseCoherentSquareCenter f : ℂ) • U v =
      (L^2)⁻¹ • (U (d + L • z) + ((L^2 * responseCoherentSquareCenter f : ℝ) : ℂ) • U v) := by
    simp only [← Complex.coe_smul, map_add, map_smul, smul_add, smul_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
    have hne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [show (↑L ^ 2 : ℂ)⁻¹ * ↑L = (↑L : ℂ)⁻¹ by field_simp,
      show (↑L ^ 2 : ℂ)⁻¹ * (↑L ^ 2 * ↑(responseCoherentSquareCenter f)) =
        (responseCoherentSquareCenter f : ℂ) by field_simp]
  rw [he]
  simpa only [U, LinearIsometryEquiv.trans_apply, map_add, map_smul] using hs

/-- Pull the exact installed first kick back to the cut. Its residual is the
    comoving pullback of the twist action on the entering cut vector. -/
theorem response_first_kick_square_conjugation {c : Constants} {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hfw : Amplitude (weightAmp squareFreq f))
    (hhigh : Amplitude (weightAmp (labelWeight 3) f))
    {X : Spectrum x.H} (hX : Stone X (fun t => S.displacement (t • responseSquareLinearLabel f)))
    (v : x.H.E) {u d z : x.H.E} :
    let g := dilate L (L • f)
    let r := (S.scaling L).symm (a.twist S B (shift g) v)
    let U := (S.displacement (L • f)).trans (S.scaling L)
    Graph ((S.fock c.hbar).energy.power 2) r u →
    Graph (responseSquareSpectrum S).operator r d →
    Graph X.operator r z →
    Graph (responseSquareMoment S (responseCoherentSquareCenter f) 1)
      (x.J.symm (w.W g (x.J v))) (U ((L^2)⁻¹ • d + L⁻¹ • z)) := by
  dsimp only
  let g := dilate L (L • f)
  let r := (S.scaling L).symm (a.twist S B (shift g) v)
  have hg₀ : Amplitude (L • f) := amplitude_smul (L : ℂ) hf
  intro hv hd hz
  change Graph _ (x.J.symm (w.W g (x.J v))) _
  rw [field_action x a S B hx w (dilate_valid hL hg₀), x.J.symm_apply_apply, a.W_apply]
  have h := response_dilated_square_conjugation S hL hf hfw hhigh hX hv hd hz
  change Graph _ (S.scaling L (S.displacement (L • f) r)) _ at h
  rw [response_square_dilate_displacement S hL hg₀, LinearIsometryEquiv.apply_symm_apply] at h
  exact h

end QG.Scalar.Fields
