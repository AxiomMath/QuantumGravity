import QG.Scalar.Geometry.Radial.Evolution.RadialScalarVelocityInfrared
import QG.Scalar.Geometry.MassVariation.MassRayCentreValues
import QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

/-! The scalar configuration rate and momentum current of the actual ADM
generator after subtracting the flat scalar Hamiltonian. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Geometry QG.Geometry.Hamiltonian QG.Canonical
open private continuation_decay_integrable from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private exists_norm_bound_of_cobounded_end from QG.Scalar.Geometry.MassVariation.MassRayCentreValues
open private conformal_sqrt_det conformal_densInv from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

/-- Subtract the free configuration rate from the actual ADM configuration rate. -/
def scalarConfigurationCorrection (c : Constants) (y : Amp) (a : Aux) : Function3 :=
  fun x => (generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 x).phi -
    velocity y sc x

/-- Subtract the free momentum current before taking its divergence. -/
def scalarMomentumCurrentCorrection (c : Constants) (y : Amp) (a : Aux) : Vector3 :=
  fun i x => scalarFlow ((Energy.data y).metric c (Energy.potentials a)) (Energy.data y)
    (1 + a.2.1) a.2.2 i x - partialD (position y sc) i x

private theorem scalarConfigurationCorrection_conformal {c : Constants} {y : Amp} {a : Aux}
    {ψ : Function3} (hm : spatialMetric c y a = Energy.conformalMetric ψ)
    (hp : ∀ x, 0 < ψ x) (x : Space3) :
    scalarConfigurationCorrection c y a x =
      ((1 + a.2.1 x) / ψ x ^ 6 - 1) * velocity y sc x +
        ∑ i, a.2.2 i x * partialD (position y sc) i x := by
  have hMetric := (Energy.metric_data c y a).trans hm
  rw [scalarConfigurationCorrection, generator, hMetric, conformal_sqrt_det ψ x (hp x)]
  simp only [Energy.data, Pi.add_apply, Pi.one_apply]
  ring

private theorem scalarMomentumCurrentCorrection_conformal {c : Constants} {y : Amp}
    {a : Aux} {ψ : Function3} (hm : spatialMetric c y a = Energy.conformalMetric ψ)
    (hp : ∀ x, 0 < ψ x) (i : Axis) (x : Space3) :
    scalarMomentumCurrentCorrection c y a i x =
      ((1 + a.2.1 x) * ψ x ^ 2 - 1) * partialD (position y sc) i x +
        a.2.2 i x * velocity y sc x := by
  have hMetric := (Energy.metric_data c y a).trans hm
  rw [scalarMomentumCurrentCorrection, scalarFlow, hMetric, conformal_densInv ψ x (hp x)]
  simp only [Energy.data, Pi.add_apply, Pi.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have hSum : (∑ l : Axis, if i = l then ψ x ^ 2 * partialD (position y sc) l x else 0) =
      ψ x ^ 2 * partialD (position y sc) i x := by
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
  rw [hSum]
  ring

private theorem integrable_mul_of_continuous_end {f g : Function3} (hf : Continuous f)
    {L : ℝ} (hEnd : Tendsto f (Bornology.cobounded Space3) (𝓝 L))
    (hg : Integrable g) : Integrable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := exists_norm_bound_of_cobounded_end hf hEnd
  exact hg.bdd_mul hf.aestronglyMeasurable (.of_forall hC)

/-- Both physical products in the flat-subtracted scalar generator are
integrable at every actual reference slice. Decay of the scalar momentum
and configuration gradient supplies L¹, while the stationary geometry
bounds the corresponding conformal lapse factors and shift. -/
theorem continuation_scalarVelocityCorrection_integrable
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    Integrable (scalarConfigurationCorrection units (A.y t) (A.a t)) ∧
      ∀ i, Integrable (scalarMomentumCurrentCorrection units (A.y t) (A.a t) i) := by
  let a := A.a t
  let y := A.y t
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  obtain ⟨hy, hs, _, hField, _, hStat, _⟩ := A.lift t
  obtain ⟨hMetric, hPos, hψ, hψEnd⟩ := conformal_stationary_geometry hStat hy
    (u := ψ) (fun x => (hField x).1) (fun _ => Real.sqrt_nonneg _)
  have hN := hStat.regular a.2.1 (by simp [a, auxFields])
  have hβ (i : Axis) := hStat.regular (a.2.2 i) (by
    change a.2.2 i ∈ auxFields a
    exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  let N : Function3 := 1 + a.2.1
  have hcN : Continuous N := continuous_const.add ((hN.1 1).continuous)
  have heN : Tendsto N (Bornology.cobounded Space3) (𝓝 1) := by
    change Tendsto (fun x => (1 : ℝ) + a.2.1 x) _ _
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hN.2.1
  have hcψ : Continuous ψ := (hψ 1).continuous
  have hcα : Continuous (fun x => N x / ψ x ^ 6 - 1) :=
    (hcN.div (hcψ.pow 6) fun x => pow_ne_zero _ (hPos x).ne').sub continuous_const
  have hcγ : Continuous (fun x => N x * ψ x ^ 2 - 1) :=
    (hcN.mul (hcψ.pow 2)).sub continuous_const
  have heα : Tendsto (fun x => N x / ψ x ^ 6 - 1) (Bornology.cobounded Space3) (𝓝 0) := by
    have he := (heN.div (hψEnd.pow 6) (by norm_num)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [Pi.div_apply, one_pow, div_one, sub_self] using he
  have heγ : Tendsto (fun x => N x * ψ x ^ 2 - 1) (Bornology.cobounded Space3) (𝓝 0) := by
    have he := (heN.mul (hψEnd.pow 2)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [one_pow, mul_one, sub_self] using he
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨hP, hd⟩ := continuation_decay_integrable hs (h₀ t (by simp)).1 (h₁ t (by simp)).1
  have hG (i : Axis) : Integrable (partialD (position y sc) i) := by
    simpa only [spatialDerivative, List.foldr_cons, List.foldr_nil] using hd i
  constructor
  · have he : scalarConfigurationCorrection units y a = fun x =>
        (N x / ψ x ^ 6 - 1) * velocity y sc x +
          ∑ i, a.2.2 i x * partialD (position y sc) i x :=
      funext (scalarConfigurationCorrection_conformal hMetric hPos)
    change Integrable (scalarConfigurationCorrection units y a)
    rw [he]
    exact (integrable_mul_of_continuous_end hcα heα hP).add
      (integrable_finsetSum _ fun i _ =>
        integrable_mul_of_continuous_end ((hβ i).1 1).continuous (hβ i).2.1 (hG i))
  · intro i
    have he : scalarMomentumCurrentCorrection units y a i = fun x =>
        (N x * ψ x ^ 2 - 1) * partialD (position y sc) i x +
          a.2.2 i x * velocity y sc x :=
      funext (scalarMomentumCurrentCorrection_conformal hMetric hPos i)
    change Integrable (scalarMomentumCurrentCorrection units y a i)
    rw [he]
    exact (integrable_mul_of_continuous_end hcγ heγ (hG i)).add
      (integrable_mul_of_continuous_end ((hβ i).1 1).continuous (hβ i).2.1 hP)

/-- The low-frequency amplitude of the actual reference's scalar nonlinear
correction decays quadratically in the low cutoff. The constant uses the
spatial L¹ price of the actual configuration rate and current at this slice. -/
theorem continuation_scalarVelocityCorrection_low
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t ρ : ℝ) (hρ : 0 ≤ ρ) :
    let U := scalarConfigurationCorrection units (A.y t) (A.a t)
    let V := scalarMomentumCurrentCorrection units (A.y t) (A.a t)
    lpNorm ((closedBall (0 : Space3) ρ).indicator (scalarVelocitySpectrum units.hbar U V)) 2 volume ≤
      (Real.sqrt (4 * Real.pi / 3) * scalarVelocityFourierFactor / Real.sqrt (2 * units.hbar)) *
        scalarVelocityL1 U V * ρ ^ 2 := by
  obtain ⟨hU, hV⟩ := continuation_scalarVelocityCorrection_integrable A t
  exact (scalarVelocitySpectrum_low units.quantum hU hV hρ).2

end QG.Scalar.Geometry
