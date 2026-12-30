import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtWickComparison
import QG.Scalar.BlackHoles.Records.Release.TrainOrderedGradient

/-! The projected lowering row in a normalized Schrödinger chart is
a multiplier for the corresponding finite caught cylinder. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace NNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Boson
open QG.Scalar.Laboratory QG.Oscillator

namespace QG.Scalar.Records

set_option maxHeartbeats 900000

open QG.Scalar.Binding
open ReceiptCaughtWickReadings (caughtCylinder ordinaryCoordinates square_reading_le_of_clipped)
open SpectralBlockSum (blockSpectrum_graph blockSpectrum_law)
open private stdRead from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private phaseAt from QG.Scalar.Laboratory.Resets.CubicPhaseNumber
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics} {n : ℕ}

/-- The complex quadratic of the weighted projected row in the variance-one coordinates. -/
def receiptProjectedWickSymbol (D : CoordinateCubic n) (t : ℝ) (C : Fin n → ℂ)
    (y : Fin n → ℝ) : ℂ :=
  ∑ i, (3 * Complex.I * (t : ℂ)) * C i * (wickQuad (D i) y : ℂ)

private theorem receiptProjectedWickSymbol_measurable (D : CoordinateCubic n) (t : ℝ)
    (C : Fin n → ℂ) : Measurable (receiptProjectedWickSymbol D t C) := by
  unfold receiptProjectedWickSymbol wickQuad
  fun_prop

/-- Full finite chart law for a Schwartz column, including its mass. -/
def receiptSchwartzChartLaw (g : SchwartzMap (Coord n) ℂ) :
    Measure (Fin n → ℝ) :=
  ((volume : Measure (Coord n)).withDensity (fun q => (‖g q‖₊ ^ 2 : ℝ≥0))).map (stdRead n)

private theorem receiptProjectedWick_rowMass (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ) :
    (fun q : Coord n => ‖cubicLowerRow D t C g q‖ ^ 2) =ᵐ[volume]
    fun q => ‖g q‖ ^ 2 * ‖receiptProjectedWickSymbol D t C (stdRead n q)‖ ^ 2 := by
  filter_upwards [cubicLowerRow_ae D hD t C g] with q hq
  rw [hq, norm_mul, norm_mul, phaseAt, waveNorm, one_mul, mul_pow, mul_comm,
    cubicDerivativeKernel_symbol, receiptProjectedWickSymbol]

private theorem receiptProjectedWick_second_integrable (D : CoordinateCubic n)
    (hD : CubicSymmetric D) (t : ℝ) (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ) :
    Integrable (fun y => ‖receiptProjectedWickSymbol D t C y‖ ^ 2) (receiptSchwartzChartLaw g) := by
  have hg : Integrable (fun q : Coord n => ‖cubicLowerRow D t C g q‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  let density : Coord n → ℝ≥0 := fun q => ‖g q‖₊ ^ 2
  have hDen : Measurable density := by dsimp only [density]; fun_prop
  have hSymbol := (receiptProjectedWickSymbol_measurable D t C).norm.pow_const 2
  have hRead := (stdRead n).continuous.measurable
  unfold receiptSchwartzChartLaw
  apply (integrable_map_measure hSymbol.aestronglyMeasurable hRead.aemeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul hDen).mpr
  exact hg.congr (receiptProjectedWick_rowMass D hD t C g)

private theorem receiptRow_norm_sq_integral (v : Osc n) :
    ‖v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂volume := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change RCLike.re ⟪v q, v q⟫_ℂ = ‖v q‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖v q‖ : ℝ) : ℂ) ^ 2).re = ‖v q‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem receiptProjectedWick_norm_sq (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ) :
    ‖cubicLowerRow D t C g‖ ^ 2 =
      ∫ y, ‖receiptProjectedWickSymbol D t C y‖ ^ 2 ∂receiptSchwartzChartLaw g := by
  let density : Coord n → ℝ≥0 := fun q => ‖g q‖₊ ^ 2
  have hDen : Measurable density := by dsimp only [density]; fun_prop
  have hSymbol := (receiptProjectedWickSymbol_measurable D t C).norm.pow_const 2
  have hRead := (stdRead n).continuous.measurable
  rw [receiptSchwartzChartLaw, integral_map hRead.aemeasurable hSymbol.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hDen, receiptRow_norm_sq_integral]
  exact integral_congr_ae (receiptProjectedWick_rowMass D hD t C g)

/-- An exact realization of the finite caught law by the ordinary
Schrödinger chart gives the quadratic graph on every caught occupation
fibre. Its full graph norm equals the projected lowering error norm. -/
theorem caughtProjectedWick_graph_of_chart_law (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ)
    (hLaw : (caughtCylinder W S b n).law v = receiptSchwartzChartLaw g) :
    ∃ z : W.kit.H.E, Graph ((caughtCylinder W S b n).mult (receiptProjectedWickSymbol D t C)) v z ∧
      (∀ i : Fin l.count → ℕ, Graph ((S.joint b n).mult (receiptProjectedWickSymbol D t C))
        (ordinaryCoordinates W v i) (ordinaryCoordinates W z i)) ∧
      ‖z‖ ^ 2 = ‖cubicLowerRow D t C g‖ ^ 2 := by
  let B := caughtCylinder W S b n
  let p := receiptProjectedWickSymbol D t C
  have hp := receiptProjectedWickSymbol_measurable D t C
  have hi := receiptProjectedWick_second_integrable D hD t C g
  have hv : v ∈ (B.mult p).domain := (B.domain _ hp _).mpr (hLaw.symm ▸ hi)
  obtain ⟨z, hz⟩ := QG.Spectral.graphExists.mp hv
  refine ⟨z, hz, ?_, ?_⟩
  · exact (blockSpectrum_graph (ordinaryCoordinates W) (fun _ => S.joint b n) hp v z).mp hz
  · rw [graphNorm B hp hz, hLaw, receiptProjectedWick_norm_sq D hD t C g]

/-- The law of the retained occupation split is the sum of the chart
laws when each ordinary fibre is realized separately. -/
theorem caughtCylinder_law_eq_sum_chart_laws (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (g : (Fin l.count → ℕ) → SchwartzMap (Coord n) ℂ)
    (hLaw : ∀ i, (S.joint b n).law (ordinaryCoordinates W v i) = receiptSchwartzChartLaw (g i)) :
    (caughtCylinder W S b n).law v = Measure.sum (fun i => receiptSchwartzChartLaw (g i)) := by
  rw [caughtCylinder, blockSpectrum_law]
  simp_rw [hLaw]

/-- The full caught graph has the sum of the squared chart row norms.
The comparison may use a different ordinary column in every equipment
fibre. No common vector or product-state assumption is needed. -/
theorem caughtProjectedWick_graph_of_fibre_chart_laws (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : (Fin l.count → ℕ) → SchwartzMap (Coord n) ℂ)
    (hLaw : ∀ i, (S.joint b n).law (ordinaryCoordinates W v i) = receiptSchwartzChartLaw (g i))
    (hSum : Summable fun i => ‖cubicLowerRow D t C (g i)‖ ^ 2) :
    ∃ z : W.kit.H.E, Graph ((caughtCylinder W S b n).mult (receiptProjectedWickSymbol D t C)) v z ∧
      ‖z‖ ^ 2 = ∑' i, ‖cubicLowerRow D t C (g i)‖ ^ 2 := by
  let p := receiptProjectedWickSymbol D t C
  have hp := receiptProjectedWickSymbol_measurable D t C
  have hGraph (i : Fin l.count → ℕ) : ∃ z : x.H.E,
      Graph ((S.joint b n).mult p) (ordinaryCoordinates W v i) z ∧
      ‖z‖ ^ 2 = ‖cubicLowerRow D t C (g i)‖ ^ 2 := by
    have hi := receiptProjectedWick_second_integrable D hD t C (g i)
    have hv := ((S.joint b n).domain p hp _).mpr ((hLaw i).symm ▸ hi)
    obtain ⟨z, hz⟩ := QG.Spectral.graphExists.mp hv
    refine ⟨z, hz, ?_⟩
    rw [graphNorm (S.joint b n) hp hz, hLaw i, receiptProjectedWick_norm_sq D hD t C (g i)]
  choose z hz hNorm using hGraph
  have hzSum : Summable fun i => ‖z i‖ ^ 2 := by
    rwa [show (fun i => ‖z i‖ ^ 2) = (fun i => ‖cubicLowerRow D t C (g i)‖ ^ 2)
      from funext hNorm]
  let zFibre : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨z, memℓp_gen (by simpa using hzSum)⟩
  refine ⟨(ordinaryCoordinates W).symm zFibre, ?_, ?_⟩
  · apply (blockSpectrum_graph (ordinaryCoordinates W) (fun _ => S.joint b n) hp _ _).mpr
    intro i
    rw [(ordinaryCoordinates W).apply_symm_apply]
    exact hz i
  · rw [(ordinaryCoordinates W).symm.norm_map, norm_lp_sq]
    exact tsum_congr hNorm

/-- Apply the clipped comparison to the entire complex contraction of the projected row.
The fourth moment and clipped test are supplied on the exact finite physical cylinder. -/
theorem caughtProjectedWick_sq_le_clipped (W : Swap x H l) (S : Sectors x.H)
    (b : WhiteBasis) (v : W.kit.H.E) (D : CoordinateCubic n) (hD : CubicSymmetric D)
    (t : ℝ) (C : Fin n → ℂ) (g : SchwartzMap (Coord n) ℂ)
    (hLaw : (caughtCylinder W S b n).law v = receiptSchwartzChartLaw g)
    (reference : Measure (Fin n → ℝ)) [IsFiniteMeasure reference]
    {cap fourth error : ℝ} (hcap : 0 < cap) :
    let p := fun y => ‖receiptProjectedWickSymbol D t C y‖
    let actual := (caughtCylinder W S b n).law v
    Integrable (fun y => p y ^ (4 : ℕ)) actual →
    (∫ y, p y ^ (4 : ℕ) ∂actual) ≤ fourth →
    Integrable (fun y => p y ^ (2 : ℕ)) reference →
    (∫ y, min (p y ^ (2 : ℕ)) cap ∂actual) ≤
      (∫ y, min (p y ^ (2 : ℕ)) cap ∂reference) + error →
    ‖cubicLowerRow D t C g‖ ^ 2 ≤ (∫ y, p y ^ (2 : ℕ) ∂reference) + error + fourth / cap := by
  intro p actual hInt hFourth hReference hClipped
  let : IsFiniteMeasure actual := (caughtCylinder W S b n).finite v
  have h := square_reading_le_of_clipped actual reference
    (receiptProjectedWickSymbol_measurable D t C).norm hcap hInt hFourth hReference hClipped
  rw [receiptProjectedWick_norm_sq D hD t C g, ← hLaw]
  exact h

end QG.Scalar.Records
