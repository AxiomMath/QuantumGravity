import QG.Scalar.Measurements.Area.Enclosures.Column
import QG.Scalar.Laboratory.Paths.ComovingPhysicalMean
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Scalar.Geometry.Normalization.RawOperatingRows

/-! Inverse-length energy on the physical density, for every realization of its reads. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Spectral QG.Witness
open scoped ENNReal Topology

namespace QG.Scalar.Measurements.Area.Physical

open private rootMoment_eq_lintegral from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
open private stateLaw_pure from QG.Scalar.Geometry.Normalization.RawOperatingRows

theorem shellGraph_of_domination {H : Hilbert} (S : Sectors H) (A B : ShellObservable ℝ)
    {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ n (k : Shell n), ‖f (A.value n k)‖ ≤ C * ‖g (B.value n k)‖)
    {v y : H.E} (hy : Graph ((B.spectral S).mult g) v y) :
    ∃ z, Graph ((A.spectral S).mult f) v z ∧ ‖z‖ ≤ C * ‖y‖ := by
  let P : ShellObservable (ℝ × ℝ) :=
    ⟨fun n k => (A.value n k, B.value n k),
      fun n => (A.measurable n).prodMk (B.measurable n),
      fun n σ k => Prod.ext (A.perm n σ k) (B.perm n σ k)⟩
  have hfg : Measurable (f ∘ Prod.fst : ℝ × ℝ → ℂ) := hf.comp measurable_fst
  have hgg : Measurable (g ∘ Prod.snd : ℝ × ℝ → ℂ) := hg.comp measurable_snd
  have hGraph : Graph ((P.spectral S).mult (g ∘ Prod.snd)) v y :=
    (P.spectral_graph S hgg v y).mpr ((B.spectral_graph S hg v y).mp hy)
  have hDom : ∀ᵐ t ∂(P.spectral S).law v, ‖(f ∘ Prod.fst) t‖ ≤ C * ‖(g ∘ Prod.snd) t‖ := by
    rw [P.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (P.label_measurable i).aemeasurable
      (measurableSet_le hfg.norm (hgg.norm.const_mul C))]
    exact ae_of_all _ (hBound i.1)
  obtain ⟨z, hz, hNz⟩ := graphOfDomination hfg hgg hGraph hC hDom
  exact ⟨z, (A.spectral_graph S hf v z).mpr ((P.spectral_graph S hfg v z).mp hz), hNz⟩

theorem freeRoot_of_jointHalf {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {v y : H.E} (hy : Graph ((S.jointEnergy 1 1).power (1/2)) v y) :
    ∃ z, Graph (S.fock h).energy.root v z ∧ ‖z‖ ≤ Real.sqrt h * ‖y‖ := by
  obtain ⟨z, hz, hNz⟩ := shellGraph_of_domination S (shellEnergy h 0) (shellEnergy 1 1)
    radMeas (powerMeas (1/2)) (Real.sqrt_nonneg h) (by
    intro n k
    rw [rad, powerSymbol, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul hh.le]
    apply Real.sqrt_le_sqrt
    simp only [shellEnergy, add_zero, one_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right zero_le_one).trans
        (le_add_of_nonneg_left zero_le_one)) hh.le) hy
  refine ⟨z, (S.energy_graph radMeas v z).mpr ?_, hNz⟩
  simpa only [shellEnergy_value, mul_zero, add_zero] using
    ((shellEnergy h 0).spectral_graph S radMeas v z).mp hz

private theorem log_rate_eventually_le_one :
    ∀ᶠ L : ℝ in atTop, Real.sqrt ((1 + Real.log L)^5) / L ≤ 1 := by
  have hLim : Tendsto (fun L : ℝ => Real.log L ^ 5 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 5 one_ne_zero
  filter_upwards [(tendsto_order.1 hLim).2 (1/32) (by norm_num),
    eventually_ge_atTop (Real.exp 1)] with L hLog hL
  have hL1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans hL
  have hLog1 : 1 ≤ Real.log L := Real.le_log_iff_exp_le (zero_lt_one.trans_le hL1) |>.2 hL
  rw [div_le_iff₀ (zero_lt_one.trans_le hL1), one_mul]
  apply (Real.sqrt_le_iff).2
  refine ⟨zero_le_one.trans hL1, ?_⟩
  calc
    (1 + Real.log L) ^ 5 ≤ (2 * Real.log L) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    _ = 32 * Real.log L ^ 5 := by ring
    _ ≤ L := by
      have h := (div_lt_iff₀ (zero_lt_one.trans_le hL1)).mp hLog
      linarith
    _ ≤ L ^ 2 := by nlinarith

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

theorem displacedMeanBound (w : Field x) (B : FlatInverse e H I)
    {Y : Profile} (hY : B.Admitted Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary S b)
    (upper : ∃ K ≥ (0 : ℝ), ∀ v : x.H.E, (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ e, ENNReal.ofReal e ∂x.F.energy.law v)) :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ σ, displaced w B L Y σ → MeanBound σ x.D.energy (C/L) := by
  have hF := fock_eq a S b hBoundary
  have hNonneg : (S.fock c.hbar).energy.nonnegative := (S.energyScale c.quantum).nonnegative
  have hf : Amplitude (B.test Y) := (B.finite Y hY.1).1
  have hE : Amplitude (toEnergy c (B.test Y)) := (B.finite Y hY.1).2
  have hVac : Graph (S.fock c.hbar).energy.root S.vac 0 := by
    apply (graphZero _ radMeas).mpr
    have hZero := (graphZero _ freqMeas).mp (vacuum_energy (S.fock c.hbar))
    filter_upwards [hZero] with t ht
    have htz : t = 0 := Complex.ofReal_eq_zero.mp ht
    simp [rad, htz]
  obtain ⟨zOrd, hzOrd, _⟩ := QG.Scalar.Laboratory.ordinary_displacement_halfEnergy S c.quantum hf hE hVac
  obtain ⟨K₀, _, hUpper₀⟩ := upper
  let K := max K₀ 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hUpper (v : x.H.E) : (∫⁻ t, ENNReal.ofReal t ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal K * (∫⁻ t, ENNReal.ofReal t ∂x.F.energy.law v) :=
    (hUpper₀ v).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)
  obtain ⟨C, hC, hDefect⟩ := column_defect_jointHalf w B hY hAssigned a S b hBoundary
  let A := (S.fock c.hbar).energy
  let M := Real.sqrt c.hbar * C + ‖zOrd‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨K * M^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), log_rate_eventually_le_one] with L hL hRate
  intro σ hσ
  have hLpos := zero_lt_one.trans_le hL
  obtain ⟨y, hy, hNy⟩ := hDefect L hL
  obtain ⟨z, hz, hNz⟩ := freeRoot_of_jointHalf S c.quantum hy
  have hzBoth : Graph A.root (column w B L Y) (z + zOrd) := by
    have hGraph := graphMem.mpr (A.root.graph.add_mem (graphMem.mp hz) (graphMem.mp hzOrd))
    simpa only [sub_add_cancel] using hGraph
  have hNorm : ‖z + zOrd‖ ≤ M := by
    calc
      ‖z + zOrd‖ ≤ ‖z‖ + ‖zOrd‖ := norm_add_le _ _
      _ ≤ Real.sqrt c.hbar * ‖y‖ + ‖zOrd‖ := add_le_add_left hNz _
      _ ≤ Real.sqrt c.hbar * C + ‖zOrd‖ := by
        gcongr
        exact hNy.trans ((mul_le_mul_of_nonneg_left hRate hC.le).trans_eq (mul_one C))
      _ ≤ M := by dsimp [M]; linarith
  let T := x.J.symm.trans (x.F.scaling L).symm
  let v := intervalRead w B L Y x.o
  have hv : ‖v‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map x.o).trans
    (QG.Cutoffs.vacuumNorm x.D)
  have hTv : ‖T v‖ = 1 := (T.norm_map v).trans hv
  have hRead : SameState (inFrame T σ) (Density.pure (T v) hTv) := by
    intro D
    calc
      (inFrame T σ).read D = σ.read (pullOp T D) := pushed T σ D
      _ = ev v (pullOp T D) := hσ _
      _ = (Density.pure (T v) hTv).read D := by
        rw [pureRead]
        simpa only [ev, rotationPull] using rotationInner T D v v
  apply QG.Scalar.Laboratory.physicalMeanBound_of_cut S hF hLpos (sq_nonneg M) hK.le hUpper
  rw [trueMean, sameLaw _ hRead, stateLaw_pure, hF]
  change (∫⁻ e, ENNReal.ofReal e ∂A.law (column w B L Y)) ≤ _
  rw [rootMoment_eq_lintegral hNonneg hzBoth]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)

end QG.Scalar.Measurements.Area.Physical
