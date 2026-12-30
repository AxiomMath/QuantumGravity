import QG.Scalar.Fields.Peierls.WaitGaugeMixed
import QG.Scalar.Fields.Peierls.WaitGaugeGeneratorJets

/-! Critical cutoff norms for the spatial Legendre gauge pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private connectionJets matrixProdLeft matrixProdRight dotJets
  from QG.Scalar.Geometry.Dirichlet.HamiltonianRateJets

private theorem memLp_six_of_two_top {f : Function3} (h₂ : MemLp f 2 volume)
    (hb : MemLp f ⊤ volume) : MemLp f 6 volume := by
  have ht : eLpNormEssSup f volume < ⊤ := by
    rw [← eLpNorm_exponent_top hb.aestronglyMeasurable]
    exact hb
  let C := (eLpNormEssSup f volume).toReal
  have hC : ∀ᵐ x ∂volume, ‖f x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    exact ENNReal.toReal_mono ht.ne hx
  apply (integrable_norm_rpow_iff (p := 6) h₂.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have hd := (h₂.integrable_norm_pow (p := 2) (by decide)).const_mul (C ^ 4)
  rw [show (6 : ℝ≥0∞).toReal = 6 by norm_num]
  have he (x : Space3) : ‖f x‖ ^ (6 : ℝ) = ‖f x‖ ^ (6 : ℕ) := Real.rpow_natCast _ 6
  simp_rw [he]
  apply hd.mono' ((continuous_pow 6).measurable.comp_aemeasurable h₂.aemeasurable.norm).aestronglyMeasurable
  filter_upwards [hC] with x hx
  change ‖‖f x‖ ^ (6 : ℕ)‖ ≤ C ^ 4 * ‖f x‖ ^ 2
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (f x)) 6)]
  calc
    ‖f x‖ ^ 6 = ‖f x‖ ^ 4 * ‖f x‖ ^ 2 := by ring
    _ ≤ C ^ 4 * ‖f x‖ ^ 2 := by gcongr

/-- The bounded ADM coefficients and the square-integrable spatial jets at
the selected date give the critical dual norms for the differentiated
cutoff, for any canonical test with the stated configuration and momentum
norms. -/
theorem gaugeCutoffCoefficients_of_rateJets
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3}
    {Y : Vector3} {U : Space3 → Direction}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) m Y z.pi (partialD z.phi))
    (hm₆ : MemLp m 6 volume) (hmd : ∀ i, MemLp (partialD m i) 2 volume)
    (hY₆ : ∀ i, MemLp (Y i) 6 volume)
    (hUh : ∀ i j, MemLp (fun x => (U x).metric i j) 6 volume)
    (hUP : ∀ i j, MemLp (fun x => (U x).momentum i j) 2 volume)
    (hUφ : MemLp (fun x => (U x).phi) 6 volume) :
    (∀ i, MemLp (gaugeCutoffFirstCoeff c z p m Y U i) (3/2) volume) ∧
      ∀ i j, MemLp (gaugeCutoffSecondCoeff c z p m Y U i j) 3 volume := by
  obtain ⟨ε,hε,hdet⟩ := H.determinant
  obtain ⟨hInv,hVol,_⟩ := metricCoefficientJets H.metric hε hdet
  have hΓ := connectionJets hInv H.metricGradient
  have hFlow (i : Axis) := ((gaugeGenerator_spatialJets H).2.2.2.2 i).value
  exact gaugeCutoffCoefficients_memLp (fun i j => (H.metric i j).value) (fun i j => (hInv i j).value)
    hVol.value (fun k i j => (hΓ k i j).value) (fun i j => (H.momentum i j).value) hFlow
    H.lapse.value hm₆ hmd (fun i => (H.shift i).value) hY₆ hUh hUP hUφ

/-- The gauge generator's configuration slots belong to L⁶. This uses the
L² velocity estimate together with bounded multipliers and bounded
background jets. -/
theorem gaugeGenerator_config_memLp_six
    {c : Constants} {z : QG.Geometry.Fields} {p : Potentials} {m : Function3} {Y : Vector3}
    (H : HamiltonianRateJetBounds (z.metric c p) (z.momentum c p) m Y z.pi (partialD z.phi)) :
    (∀ i j, MemLp (fun x => (generator c z p m Y x).metric i j) 6 volume) ∧
      MemLp (fun x => (generator c z p m Y x).phi) 6 volume := by
  obtain ⟨ε,hε,hdet⟩ := H.determinant
  obtain ⟨_,_,hV⟩ := metricCoefficientJets H.metric hε hdet
  have h₂ := (hamiltonianRateJets c z p m Y H).1
  constructor
  · intro i j
    apply memLp_six_of_two_top (h₂ i j).value
    let h := z.metric c p
    have hh (i j : Axis) := (H.metric i j).lower (t := 2) (by decide)
    have hT := dotJets hh H.momentumBound
    have hNormal := ((matrixProdRight (matrixProdLeft hh H.momentumBound) hh i j).sub
      ((hT.divConst 2).mulRight (hh i j)))
    have hLie : SpatialLpJets ⊤ 2 (lieMetric h Y i j) := by
      unfold lieMetric
      exact SpatialLpJets.sum _ fun k _ =>
        (((H.shift k).lower (by decide)).mulLeft ((H.metric i j).diff k)).add
          (((H.metric k j).lower (by decide)).mulLeft ((H.shift k).diff i)) |>.add
          (((H.metric i k).lower (by decide)).mulLeft ((H.shift k).diff j))
    simp only [generator, speed, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, metricLie, Matrix.of_apply, div_eq_mul_inv (2 * c.gamma)]
    exact (((H.lapse.lower (t := 2) (by decide)).mulLeft
      (((hV.lower (t := 2) (by decide)).scale (2 * c.gamma)).mulLeft hNormal)).add hLie).value
  · apply memLp_six_of_two_top (gaugeGenerator_spatialJets H).2.2.1.value
    simp only [generator, div_eq_mul_inv]
    exact (((H.lapse.lower (t := 2) (by decide)).mulLeft
      (H.scalarMomentumBound.mulRight (hV.lower (t := 2) (by decide)))).add
      (SpatialLpJets.sum _ fun j _ => ((H.shift j).lower (t := 2) (by decide)).mulLeft
        (H.scalarGradientBound j))).value

end QG.Scalar.Fields
