import QG.Scalar.Integration.Calibration.WeightedShellOccupation
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Witness.Frames
import QG.Boson.GraphCore
import QG.Witness.Split
import QG.Spectral.Cuts
import QG.Spectral.Forms
import QG.Spectral.Weights
import QG.Recognition.Amplification

/-! Additive half-order graph bounds for ordinary path loads. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Witness QG.Scalar.Integration
open private PowerCore.mulSector_self_le PowerCore.sector_self_re from QG.Boson.PowerCore.Multipliers
open private weightAmp_of_ae_ball from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private root_columns_of_finite_mean stateMean_eq_column_lintegrals rootMoment_eq_lintegral
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

set_option autoImplicit false

private def BallSupported (f : Amp) : Prop :=
  ∃ R : ℝ, ∀ k : Space3, R < ‖k‖ → f k = 0

private def BallBounded (ω : Space3 → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Space3, ‖k‖ ≤ R → |ω k| ≤ C

private theorem support_add {g f : Amp} (hg : BallSupported g) (hf : BallSupported f) :
    BallSupported (g + f) := by
  obtain ⟨R, hR⟩ := hg
  obtain ⟨T, hT⟩ := hf
  refine ⟨max R T, fun k hk => ?_⟩
  simp [hR _ ((le_max_left _ _).trans_lt hk), hT _ ((le_max_right _ _).trans_lt hk)]

private theorem weighted_valid {f : Amp} (hf : Amplitude f) (hs : BallSupported f)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hb : BallBounded ω) :
    Amplitude (weightAmp ω f) := by
  obtain ⟨R, hR⟩ := hs
  obtain ⟨C, hC, hCR⟩ := hb R
  exact weightAmp_of_ae_ball hf (ae_of_all _ hR) hm hC hCR

private theorem sqrt_bounded {ω : Space3 → ℝ} (hb : BallBounded ω) :
    BallBounded (Real.sqrt ∘ ω) := by
  intro R
  obtain ⟨C, hC, hCR⟩ := hb R
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun k hk => ?_⟩
  rw [Function.comp_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hCR k hk))

private theorem shell_growth {ω : Space3 → ℝ} (hm : Measurable ω)
    (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω) {r : ℝ → ℂ}
    (hr : ∀ e ≥ 0, ‖r e‖ ≤ 1 + e) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n), (∀ j, ‖k j‖ ≤ R) →
      ‖r ((weightedCountShell hm).value n k)‖ ≤ C ^ (n + 1) := by
  obtain ⟨B, hB, hBR⟩ := hb R
  have hC : 1 ≤ 1 + B := le_add_of_nonneg_right hB
  refine ⟨1 + B, hC, fun n k hk => ?_⟩
  have hsum : ∑ j, ω (k j) ≤ (n : ℝ) * B := by
    calc
      ∑ j, ω (k j) ≤ ∑ _j : Fin n, B :=
        Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hBR _ (hk j))
      _ = _ := by simp
  exact (hr _ (Finset.sum_nonneg fun j _ => hn (k j))).trans
    (((add_le_add_right hsum 1).trans (one_add_mul_le_pow (by linarith : -2 ≤ B) n)).trans
      (pow_le_pow_right₀ hC (Nat.le_succ n)))

private theorem coherent_operator {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {f : Amp} (hf : Amplitude f) (hs : BallSupported f) :
    ∃ y, Graph (Spectrum.operator ((weightedCountShell hm).spectral S)) (S.expVec f) y := by
  obtain ⟨R, hR⟩ := hs
  let P := weightedCountShell hm
  let r (n : ℕ) (k : Shell n) := freq (P.value n k)
  have hfreq (e : ℝ) (he : 0 ≤ e) : ‖freq e‖ ≤ 1 + e := by
    rw [freq, Complex.norm_real, Real.norm_of_nonneg he]
    linarith
  obtain ⟨C, hC, hCR⟩ := shell_growth hm hn hb hfreq R
  let u n := exponentialSector f n
  let g n := PowerCore.mulSector (r n) (u n)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hbound (n : ℕ) (k : Shell n) (hk : C ^ (n + 1) < ‖r n k‖) : u n k = 0 :=
    PowerCore.exponential_outside_box hR (fun h => (not_le_of_gt hk) (hCR n k h))
  have hvalid (n : ℕ) : SymmetricSector (g n) :=
    PowerCore.mulSector_valid (exponential_valid hf n) (freqMeas.comp (P.measurable n))
      (fun σ k => congrArg freq (P.perm n σ k)) (pow_nonneg hC0 _) (hbound n)
  have hsum : Summable (fun n => (sectorInner (g n) (g n)).re) := by
    have hmajor := (Real.summable_pow_div_factorial (C ^ 2 * (pairAmp f f).re)).mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmajor
    · rw [PowerCore.sector_self_re]
      exact integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hpair : pairAmp f f = ((∫ k, ∑ i, ‖f k i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
          integral_complex_ofReal]
      have hdiag : (sectorInner (u n) (u n)).re = (pairAmp f f).re ^ n / n.factorial := by
        simp only [u, exponential_inner, hpair, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
          ← Complex.ofReal_div, Complex.ofReal_re]
      have hc : (C ^ (n + 1)) ^ 2 = C ^ 2 * (C ^ 2) ^ n := by
        rw [pow_succ' C n, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      calc
        _ ≤ (C ^ (n + 1)) ^ 2 * (sectorInner (u n) (u n)).re :=
          PowerCore.mulSector_self_le (exponential_valid hf n) (hvalid n)
            (pow_nonneg hC0 _) (hbound n)
        _ = _ := by rw [hc, hdiag, mul_pow]; ring
  obtain ⟨y, hy⟩ := S.full g hvalid hsum
  refine ⟨y, (P.spectral_graph S freqMeas _ _).mpr fun n => ?_⟩
  filter_upwards [hy n, S.exponential hf n] with k hyk huk
  exact hyk.trans (congrArg (r n k • ·) huk.symm)

private theorem weighted_nonnegative {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) :
    Spectrum.nonnegative ((weightedCountShell hm).spectral S) := by
  apply (nonnegative_iff _).mpr
  intro v y hy
  rw [operatorPair hy]
  exact integral_nonneg_of_ae (weightedCount_ae_nonnegative S hm hn v)

private theorem weighted_pair {ω : Space3 → ℝ} (hn : ∀ k, 0 ≤ ω k) {f g : Amp} :
    pairAmp (weightAmp (Real.sqrt ∘ ω) f) (weightAmp (Real.sqrt ∘ ω) g) =
      pairAmp f (weightAmp ω g) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
  simp only [weightAmp, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hsq : (Real.sqrt (ω k) : ℂ) * (Real.sqrt (ω k) : ℂ) = (ω k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hn k)]
  calc
    _ = ((Real.sqrt (ω k) : ℂ) * (Real.sqrt (ω k) : ℂ)) *
        (conj (f k a) * g k a) := by ring
    _ = _ := by rw [hsq]; ring

private theorem weight_add (ω : Space3 → ℝ) (g f : Amp) :
    weightAmp ω (g + f) = weightAmp ω g + weightAmp ω f := by
  funext k
  exact smul_add _ _ _

private theorem root_coherent {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {f : Amp} (hf : Amplitude f) (hs : BallSupported f) :
    S.expVec f ∈ (Spectrum.root ((weightedCountShell hm).spectral S)).domain := by
  obtain ⟨y, hy⟩ := coherent_operator S hm hn hb hf hs
  exact operatorToRoot (weighted_nonnegative S hm hn) hy.choose

private theorem root_gram {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hsf : BallSupported f) (hsg : BallSupported g) :
    let A := (weightedCountShell hm).spectral S
    ⟪(Spectrum.root A) ⟨S.expVec f, root_coherent S hm hn hb hf hsf⟩,
      (Spectrum.root A) ⟨S.expVec g, root_coherent S hm hn hb hg hsg⟩⟫_ℂ =
      ⟪S.expVec f, S.expVec g⟫_ℂ *
        ⟪ampLp (weightAmp (Real.sqrt ∘ ω) f), ampLp (weightAmp (Real.sqrt ∘ ω) g)⟫_ℂ := by
  dsimp only
  obtain ⟨y, hy⟩ := coherent_operator S hm hn hb hg hsg
  have hpair := weightedCount_coherent_pair S hm hf hg (weighted_valid hg hsg hm hb) hy
  have hform := (formOperatorPair (weighted_nonnegative S hm hn)
    (root_coherent S hm hn hb hf hsf) hy).mpr hpair
  obtain ⟨u, z, hu, hz, h⟩ := hform
  rw [hu.choose_spec, hz.choose_spec]
  rw [h, S.coherent_pair hf hg,
    ampLp_inner (weighted_valid hf hsf (Real.continuous_sqrt.measurable.comp hm) (sqrt_bounded hb))
      (weighted_valid hg hsg (Real.continuous_sqrt.measurable.comp hm) (sqrt_bounded hb)),
    weighted_pair hn, mul_comm]

private instance : SecondCountableTopology RealFrameAmbient := by
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact Lp.SecondCountableTopology

private abbrev amplitudeHilbert : Hilbert where
  E := RealFrameAmbient

private def tensorLeft {H : Hilbert} {ι : Type} (b : HilbertBasis ι ℂ amplitudeHilbert.E)
    (z : amplitudeHilbert.E) : H.E →ₗ[ℂ] Idle H ι where
  toFun x := tensorVector b x z
  map_add' x y := lp.ext (funext fun i => smul_add ⟪b i,z⟫_ℂ x y)
  map_smul' a x := lp.ext (funext fun i => smul_comm ⟪b i,z⟫_ℂ a x)

private theorem tensor_label_add {H : Hilbert} {ι : Type}
    (b : HilbertBasis ι ℂ amplitudeHilbert.E) (x : H.E) (u z : amplitudeHilbert.E) :
    tensorVector b x (u + z) = tensorVector b x u + tensorVector b x z := by
  apply lp.ext
  funext i
  change ⟪b i, u + z⟫_ℂ • x = ⟪b i,u⟫_ℂ • x + ⟪b i,z⟫_ℂ • x
  rw [inner_add_right, add_smul]

private theorem tensor_norm {H : Hilbert} {ι : Type}
    (b : HilbertBasis ι ℂ amplitudeHilbert.E) (x : H.E) (z : amplitudeHilbert.E) :
    ‖tensorVector b x z‖ = ‖x‖ * ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), tensorInner, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ) ^ 2 * ((‖z‖ : ℝ) : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_pow]

private theorem root_sum {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {ι I : Type} (b : HilbertBasis ι ℂ amplitudeHilbert.E) (t : Finset I)
    (f : I → Amp) (hf : ∀ i, Amplitude (f i)) (hs : ∀ i, BallSupported (f i)) (a : I → ℂ) :
    let A := (weightedCountShell hm).spectral S
    ∃ y, Graph (Spectrum.root A) (∑ i ∈ t, a i • S.expVec (f i)) y ∧
      ‖y‖ = ‖∑ i ∈ t, a i • tensorVector b (S.expVec (f i))
        (ampLp (weightAmp (Real.sqrt ∘ ω) (f i)))‖ := by
  dsimp only
  let A := (weightedCountShell hm).spectral S
  let R := Spectrum.root A
  let p (i : I) := R ⟨S.expVec (f i), root_coherent S hm hn hb (hf i) (hs i)⟩
  refine ⟨∑ i ∈ t, a i • p i, graphSum t a (fun i => ⟨_, rfl⟩), ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, tensorInner, p, R, A]
  simp_rw [root_gram S hm hn hb (hf _) (hf _) (hs _) (hs _)]

private theorem finite_displacement {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {g : Amp} (hg : Amplitude g) (hgs : BallSupported g)
    {I : Type} (t : Finset I) (f : I → Amp) (hf : ∀ i, Amplitude (f i))
    (hs : ∀ i, BallSupported (f i)) (a : I → ℂ) :
    let A := (weightedCountShell hm).spectral S
    let v := ∑ i ∈ t, a i • S.expVec (f i)
    ∀ y, Graph (Spectrum.root A) v y → ∃ z, Graph (Spectrum.root A) (S.displacement g v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp (weightAmp (Real.sqrt ∘ ω) g) * ‖v‖ := by
  dsimp only
  intro y hy
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ amplitudeHilbert.E
  let v := ∑ i ∈ t, a i • S.expVec (f i)
  let w := weightAmp (Real.sqrt ∘ ω)
  let U := S.displacement g
  let T := amplify ι U.toLinearIsometry.toContinuousLinearMap
  let V := ∑ i ∈ t, a i • tensorVector b (S.expVec (f i)) (ampLp (w (f i)))
  have hwm := Real.continuous_sqrt.measurable.comp hm
  have hwb := sqrt_bounded hb
  have hwg := weighted_valid hg hgs hwm hwb
  obtain ⟨y', hy', hNy⟩ := root_sum S hm hn hb b t f hf hs a
  obtain ⟨z, hz, hNz⟩ := root_sum S hm hn hb b t (fun i => g + f i)
    (fun i => amplitude_add hg (hf i)) (fun i => support_add hgs (hs i))
    (fun i => a i * shiftCoeff g (f i))
  have hU (i : I) : U (S.expVec (f i)) = shiftCoeff g (f i) • S.expVec (g + f i) :=
    S.ordinary hg (hf i)
  have hv : U v = ∑ i ∈ t, (a i * shiftCoeff g (f i)) • S.expVec (g + f i) := by
    simp only [v, map_sum, map_smul, hU, smul_smul]
  refine ⟨z, ?_, ?_⟩
  · rw [hv]
    exact hz
  have hTensor (x : H.E) (p : amplitudeHilbert.E) :
      T (tensorVector b x p) = tensorVector b (U x) p :=
    lp.ext (funext fun i => map_smul U ⟪b i,p⟫_ℂ x)
  have hTerm (i : I) :
      (a i * shiftCoeff g (f i)) • tensorVector b (S.expVec (g + f i)) (ampLp (w (g + f i))) =
      a i • T (tensorVector b (S.expVec (f i)) (ampLp (w (f i)))) +
        a i • tensorVector b (U (S.expVec (f i))) (ampLp (w g)) := by
    have hwf := weighted_valid (hf i) (hs i) hwm hwb
    rw [show w (g + f i) = w g + w (f i) from weight_add _ _ _, ampLp_add hwg hwf,
      add_comm (ampLp (w g)), tensor_label_add, smul_add, hTensor, hU]
    change _ = a i • tensorLeft b _ (_ • _) + a i • tensorLeft b _ (_ • _)
    simp only [map_smul, smul_smul, tensorLeft, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hsum :
      (∑ i ∈ t, (a i * shiftCoeff g (f i)) • tensorVector b (S.expVec (g + f i))
        (ampLp (w (g + f i)))) = T V + tensorVector b (U v) (ampLp (w g)) := by
    simp only [hTerm, Finset.sum_add_distrib]
    congr 1
    · simp only [V, map_sum, map_smul]
    · change _ = tensorLeft b _ (U v)
      simp only [v, map_sum, map_smul]
      rfl
  rw [hNz, hsum, graphUnique hy hy', hNy]
  calc
    _ ≤ ‖T V‖ + ‖tensorVector b (U v) (ampLp (w g))‖ := norm_add_le _ _
    _ = _ := by rw [tensor_norm, amplifyUnit, U.norm_map, ampLp_norm hwg, mul_comm ‖v‖]


private theorem weighted_annular_approx {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    (v : (Spectrum.root ((weightedCountShell hm).spectral S)).domain)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : (Spectrum.root ((weightedCountShell hm).spectral S)).domain,
      (u : H.E) ∈ S.annularSpan h ∧
      ‖(v : H.E) - u‖ ^ 2 +
        ‖(Spectrum.root ((weightedCountShell hm).spectral S)) v -
          (Spectrum.root ((weightedCountShell hm).spectral S)) u‖ ^ 2 < ε ^ 2 := by
  let P := weightedCountShell hm
  have hrad (e : ℝ) (he : 0 ≤ e) : ‖rad e‖ ≤ 1 + e := by
    rw [rad, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  exact PowerCore.graph_approx S hh _ (fun n => rad ∘ P.value n)
    (fun n => radMeas.comp (P.measurable n))
    (fun n σ k => congrArg rad (P.perm n σ k))
    (shell_growth hm hn hb hrad) (P.spectral_graph S radMeas) v ε hε

private theorem bounded_label_displacement {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {g : Amp} (hg : Amplitude g) (hs : BallSupported g) {v y : H.E}
    (hy : Graph (Spectrum.root ((weightedCountShell hm).spectral S)) v y) :
    ∃ z, Graph (Spectrum.root ((weightedCountShell hm).spectral S)) (S.displacement g v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp (weightAmp (Real.sqrt ∘ ω) g) * ‖v‖ := by
  classical
  let A := (weightedCountShell hm).spectral S
  let R := Spectrum.root A
  let v₀ : R.domain := ⟨v, hy.choose⟩
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose u hCore hNear using fun n => weighted_annular_approx S hh hm hn hb v₀ (ε n) (hε n)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm₁ (n : ℕ) : ‖(u n : H.E) - v‖ ≤ ε n := by
    rw [norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) (hε n).le).mp
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans (hNear n).le)
  have hnorm₂ (n : ℕ) : ‖R (u n) - y‖ ≤ ε n := by
    rw [← hy.choose_spec, norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) (hε n).le).mp
    exact ((le_add_of_nonneg_left (sq_nonneg _)).trans (hNear n).le)
  have hu : Tendsto (fun n => (u n : H.E)) atTop (𝓝 v) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hnorm₁ hεlim)
  have huy : Tendsto (fun n => R (u n)) atTop (𝓝 y) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hnorm₂ hεlim)
  have hFinite (n : ℕ) :
      ∃ z, Graph R (S.displacement g (u n)) z ∧
        ‖z‖ ≤ ‖R (u n)‖ + normAmp (weightAmp (Real.sqrt ∘ ω) g) * ‖(u n : H.E)‖ := by
    let f (a : {a : Label // BoundedLabel h a}) := amplitude h a.1
    have hf : Set.range (fun a => S.expVec (f a)) =
        (fun a => S.expVec (amplitude h a)) '' {a | BoundedLabel h a} := by
      ext z
      exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha⟩, fun ⟨a, ha, he⟩ => ⟨⟨a, ha⟩, he⟩⟩
    have hu' : (u n : H.E) ∈ Submodule.span ℂ (Set.range (fun a => S.expVec (f a))) := by
      rw [hf]
      exact hCore n
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu'
    change (∑ i ∈ c.support, c i • S.expVec (f i)) = (u n : H.E) at hc
    have he := finite_displacement S hm hn hb hg hs c.support f
      (fun i => amplitude_valid hh i.1) (fun i => i.2.2) c
    rw [hc] at he
    exact he _ ⟨(u n).property, rfl⟩
  apply (sharpCutBound A radMeas _ _).mpr
  intro m
  have hL := ((A.bounded (cut rad m)).continuous.tendsto _).comp
    (((S.displacement g).continuous.tendsto _).comp hu)
  have hR := huy.norm.add (hu.norm.const_mul (normAmp (weightAmp (Real.sqrt ∘ ω) g)))
  apply le_of_tendsto_of_tendsto' hL.norm hR
  intro n
  exact ((sharpCutBound A radMeas _ _).mp (hFinite n)) m

private def loadBall (n : ℕ) : Set Space3 := {k | ‖k‖ ≤ (n : ℝ)}

private theorem loadBall_measurable (n : ℕ) : MeasurableSet (loadBall n) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem loadBall_tendsto {g : Amp} (hg : Amplitude g) :
    Tendsto (fun n => ampLp ((loadBall n).indicator g)) atTop (𝓝 (ampLp g)) := by
  let error (n : ℕ) : Amp := (loadBall n).indicator g - g
  let energy (z : Amp) (k : Space3) : ℂ := ∑ a, conj (z k a) * z k a
  have hError (n : ℕ) : Amplitude (error n) :=
    amplitude_sub (amplitude_indicator hg (loadBall_measurable n)) hg
  have hIntegral : Tendsto (fun n => ∫ k, energy (error n) k) atTop (𝓝 (0 : ℂ)) := by
    have hBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ k : Space3 ∂volume,
        ‖energy (error n) k‖ ≤ ‖energy g k‖ :=
      Eventually.of_forall fun n => Eventually.of_forall fun k => by
        by_cases hk : k ∈ loadBall n <;> simp [energy, error, hk]
    have hPointwise : ∀ᵐ k : Space3 ∂volume,
        Tendsto (fun n => energy (error n) k) atTop (𝓝 (0 : ℂ)) := by
      refine ae_of_all _ fun k => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖k‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hk : k ∈ loadBall n := hN.trans (by exact_mod_cast hn)
      simp [energy, error, hk]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n k => energy (error n) k) (f := fun _ => 0) (fun k => ‖energy g k‖)
      (Eventually.of_forall fun n => (amplitude_integrable (hError n) (hError n)).aestronglyMeasurable)
      hBound (amplitude_integrable hg hg).norm hPointwise
  have hNorm : Tendsto (fun n => normAmp (error n)) atTop (𝓝 0) := by
    have hRe := Complex.continuous_re.continuousAt.tendsto.comp hIntegral
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hRe
    simpa [Function.comp_def, normAmp, pairAmp, energy] using hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hNorm.congr' (Eventually.of_forall fun n => ?_)
  change normAmp (error n) = ‖ampLp ((loadBall n).indicator g) - ampLp g‖
  rw [← ampLp_sub (amplitude_indicator hg (loadBall_measurable n)) hg, ampLp_norm (hError n)]

private theorem full_displacement {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hn : ∀ k, 0 ≤ ω k) (hb : BallBounded ω)
    {g : Amp} (hg : Amplitude g) (hgw : Amplitude (weightAmp (Real.sqrt ∘ ω) g))
    {v y : H.E} (hy : Graph (Spectrum.root ((weightedCountShell hm).spectral S)) v y) :
    ∃ z, Graph (Spectrum.root ((weightedCountShell hm).spectral S)) (S.displacement g v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp (weightAmp (Real.sqrt ∘ ω) g) * ‖v‖ := by
  let A := (weightedCountShell hm).spectral S
  let d (n : ℕ) := (loadBall n).indicator g
  let w := weightAmp (Real.sqrt ∘ ω)
  have hd (n : ℕ) : Amplitude (d n) := amplitude_indicator hg (loadBall_measurable n)
  have hds (n : ℕ) : BallSupported (d n) :=
    ⟨n, fun k hk => Set.indicator_of_notMem (show k ∉ loadBall n from not_le.mpr hk) _⟩
  have hw (n : ℕ) : w (d n) = (loadBall n).indicator (w g) := by
    funext k
    by_cases hk : k ∈ loadBall n <;> simp [w, d, weightAmp, hk]
  have hNorm (n : ℕ) : normAmp (w (d n)) ≤ normAmp (w g) := by
    rw [hw]
    apply normAmp_le_of_component_le (amplitude_indicator hgw (loadBall_measurable n)) hgw
    intro k i
    by_cases hk : k ∈ loadBall n <;> simp [hk]
  apply (sharpCutBound A radMeas _ _).mpr
  intro m
  have hlim := ((A.bounded (cut rad m)).continuous.tendsto _).comp
    (S.displacement_tendsto hd hg (loadBall_tendsto hg) v)
  apply le_of_tendsto hlim.norm
  exact Eventually.of_forall fun n => by
    obtain ⟨z, hz, hNz⟩ := bounded_label_displacement S hh hm hn hb (hd n) (hds n) hy
    exact (sharpCutBound A radMeas _ _).mp ⟨z, hz, hNz.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg _)) _)⟩ m

private theorem energy_ball_bounded {h : ℝ} (hh : 0 < h) :
    BallBounded (fun k : Space3 => h * ‖k‖) := by
  intro R
  refine ⟨h * |R|, by positivity, fun k hk => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hk.trans (le_abs_self R)) hh.le

/-- An ordinary displacement preserves the full free half-energy domain with
an additive cost equal to the half-energy norm of its one-particle label. -/
theorem ordinary_displacement_halfEnergy {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g)
    (hw : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g))
    {v y : H.E} (hy : Graph (S.fock h).energy.root v y) :
    ∃ z, Graph (S.fock h).energy.root (S.displacement g v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g) * ‖v‖ := by
  let ω (k : Space3) := h * ‖k‖
  have hm : Measurable ω := by dsimp [ω]; fun_prop
  let A := (weightedCountShell hm).spectral S
  have hGraph (u z : H.E) : Graph (Spectrum.root A) u z ↔ Graph (S.fock h).energy.root u z := by
    change Graph (((weightedCountShell hm).spectral S).mult rad) u z ↔
      Graph ((S.fock h).energy.mult rad) u z
    rw [(weightedCountShell hm).spectral_graph S radMeas, S.energy_graph radMeas]
    simp only [freeTotal_time]
    rfl
  obtain ⟨z, hz, hNz⟩ := full_displacement S hh hm (fun k => mul_nonneg hh.le (norm_nonneg k))
    (energy_ball_bounded hh) hg hw ((hGraph _ _).mpr hy)
  exact ⟨z, (hGraph _ _).mp hz, hNz⟩

/-- The same additive bound on the full half-number domain, with unweighted
one-particle label norm. -/
theorem ordinary_displacement_halfNumber {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) {v y : H.E} (hy : Graph (S.fock h).number.root v y) :
    ∃ z, Graph (S.fock h).number.root (S.displacement g v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp g * ‖v‖ := by
  let ω : Space3 → ℝ := fun _ => 1
  have hm : Measurable ω := measurable_const
  let A := (weightedCountShell hm).spectral S
  have hGraph (u z : H.E) : Graph (Spectrum.root A) u z ↔ Graph (S.fock h).number.root u z := by
    change Graph (((weightedCountShell hm).spectral S).mult rad) u z ↔
      Graph ((S.fock h).number.mult rad) u z
    rw [(weightedCountShell hm).spectral_graph S radMeas, S.number_graph radMeas]
    simp [weightedCountShell, ω]
  have hWeight : weightAmp (Real.sqrt ∘ ω) g = g := by
    funext k
    simp [weightAmp, ω]
  obtain ⟨z, hz, hNz⟩ := full_displacement S hh hm (fun _ => zero_le_one)
    (fun _ => ⟨1, zero_le_one, fun _ _ => by simp [ω]⟩) hg (hWeight.symm ▸ hg)
    ((hGraph _ _).mpr hy)
  rw [hWeight] at hNz
  exact ⟨z, (hGraph _ _).mp hz, hNz⟩

private theorem amplitude_norm_neg {f : Amp} (hf : Amplitude f) :
    normAmp (-f) = normAmp f := by
  rw [← ampLp_norm (amplitude_neg hf), ampLp_neg hf, norm_neg, ampLp_norm hf]

/-- The inverse ordinary load obeys the same half-energy bound with the
original label norm. -/
theorem ordinary_displacement_inverse_halfEnergy {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) {g : Amp} (hg : Amplitude g)
    (hw : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g))
    {v y : H.E} (hy : Graph (S.fock h).energy.root v y) :
    ∃ z, Graph (S.fock h).energy.root ((S.displacement g).symm v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g) * ‖v‖ := by
  let w := weightAmp (fun k => Real.sqrt (h * ‖k‖))
  have he : w (-g) = -w g := by
    funext k
    exact smul_neg _ _
  have hv : Amplitude (w (-g)) := he.symm ▸ amplitude_neg hw
  rw [S.displacement_symm hg]
  obtain ⟨z, hz, hNz⟩ := ordinary_displacement_halfEnergy S hh (amplitude_neg hg) hv hy
  change ‖z‖ ≤ ‖y‖ + normAmp (w (-g)) * ‖v‖ at hNz
  rw [he, amplitude_norm_neg hw] at hNz
  exact ⟨z, hz, hNz⟩

/-- The inverse ordinary load also preserves the full half-number domain. -/
theorem ordinary_displacement_inverse_halfNumber {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) {g : Amp} (hg : Amplitude g)
    {v y : H.E} (hy : Graph (S.fock h).number.root v y) :
    ∃ z, Graph (S.fock h).number.root ((S.displacement g).symm v) z ∧
      ‖z‖ ≤ ‖y‖ + normAmp g * ‖v‖ := by
  rw [S.displacement_symm hg]
  simpa only [amplitude_norm_neg hg] using
    (ordinary_displacement_halfNumber S hh (amplitude_neg hg) hy)

private theorem displacement_mean_of_graph {H : Hilbert} {A : Spectrum H} (hA : A.nonnegative)
    (U : Unitary H H) {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ {v y : H.E}, Graph A.root v y → ∃ z, Graph A.root (U v) z ∧
      ‖z‖ ≤ ‖y‖ + c * ‖v‖)
    (ρ : State H) {b : ℝ} (hb : 0 ≤ b) (hρ : ρ.mean A ≤ ENNReal.ofReal (b ^ 2)) :
    (inFrame U ρ).mean A ≤ ENNReal.ofReal ((b + c) ^ 2) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ
  obtain ⟨p, hp, hpsum⟩ := root_columns_of_finite_mean hA hfin
  let asLp (s : ℕ → H.E) (hs : Summable (fun n => ‖s n‖ ^ 2)) : Idle H ℕ :=
    ⟨s, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs)⟩
  let P := asLp p hpsum.summable
  let V := asLp (fun n => ρ.vec n) ρ.trace_one.summable
  have hPsq : ‖P‖ ^ 2 = stateMean ρ A := (idleSquare P).unique hpsum
  have hVsq : ‖V‖ ^ 2 = 1 := (idleSquare V).unique ρ.trace_one
  have hP : ‖P‖ ≤ b := by
    apply (sq_le_sq₀ (norm_nonneg _) hb).mp
    rw [hPsq, stateMean, ← ENNReal.toReal_ofReal (sq_nonneg b)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ
  have hV : ‖V‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hVsq)
  let M := lp.toNorm P + c • lp.toNorm V
  have hM (n : ℕ) : M n = ‖p n‖ + c * ‖ρ.vec n‖ := rfl
  have hMn (n : ℕ) : 0 ≤ M n := by rw [hM]; positivity
  have hMnorm : ‖M‖ ≤ b + c := by
    calc
      ‖M‖ ≤ ‖lp.toNorm P‖ + ‖c • lp.toNorm V‖ := norm_add_le _ _
      _ = ‖P‖ + c := by rw [norm_smul, lp.norm_toNorm, lp.norm_toNorm, hV,
        Real.norm_of_nonneg hc, mul_one]
      _ ≤ _ := add_le_add_left hP c
  have hSum : HasSum (fun n => M n ^ 2) (‖M‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hMn _)] using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) M)
  refine (show (inFrame U ρ).mean A ≤ ENNReal.ofReal (‖M‖ ^ 2) from ?_).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hMnorm 2))
  rw [stateMean_eq_column_lintegrals, ← hSum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg (M n)) hSum.summable]
  apply ENNReal.tsum_le_tsum
  intro n
  obtain ⟨z, hz, hNz⟩ := hU (hp n)
  change (∫⁻ e, ENNReal.ofReal e ∂A.law (U (ρ.vec n))) ≤ _
  rw [rootMoment_eq_lintegral hA hz]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hM n).symm ▸ hNz) 2)

/-- The mean free energy of the displaced density is bounded by the square of
the sum of its initial root-mean bound and the label's half-energy norm. -/
theorem ordinary_displacement_energy_mean {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g))
    (ρ : State H) {b : ℝ} (hb : 0 ≤ b)
    (hρ : ρ.mean (S.fock h).energy ≤ ENNReal.ofReal (b ^ 2)) :
    (inFrame (S.displacement g) ρ).mean (S.fock h).energy ≤
      ENNReal.ofReal ((b + normAmp (weightAmp (fun k => Real.sqrt (h * ‖k‖)) g)) ^ 2) :=
  displacement_mean_of_graph (positiveMarginal _ (charge_future (S.fock h) hh.le))
    (S.displacement g) (Real.sqrt_nonneg _) (ordinary_displacement_halfEnergy S hh hg hw) ρ hb hρ

/-- The mean number bound on the displaced density uses the unweighted norm
of the same ordinary displacement label. -/
theorem ordinary_displacement_number_mean {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {g : Amp} (hg : Amplitude g) (ρ : State H) {b : ℝ} (hb : 0 ≤ b)
    (hρ : ρ.mean (S.fock h).number ≤ ENNReal.ofReal (b ^ 2)) :
    (inFrame (S.displacement g) ρ).mean (S.fock h).number ≤
      ENNReal.ofReal ((b + normAmp g) ^ 2) := by
  have hN : (S.fock h).number.nonnegative := by
    apply (nonnegative_iff _).mpr
    intro v y hy
    have hOne : Measurable (fun _ : Space3 => (1 : ℝ)) := measurable_const
    have hGraph : Graph (Spectrum.operator ((weightedCountShell hOne).spectral S)) v y := by
      change Graph (((weightedCountShell hOne).spectral S).mult freq) v y
      rw [(weightedCountShell hOne).spectral_graph S freqMeas]
      simpa [weightedCountShell] using (S.number_graph freqMeas v y).mp hy
    exact (nonnegative_iff _).mp (weighted_nonnegative S hOne (fun _ => zero_le_one)) v y hGraph
  exact displacement_mean_of_graph hN (S.displacement g) (Real.sqrt_nonneg _)
    (ordinary_displacement_halfNumber S hh hg) ρ hb hρ

end QG.Scalar.Laboratory
