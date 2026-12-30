import QG.Geometry.Constraints.Weights
import QG.Geometry.Constraints.Symplectic
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Fields.Operators.Infrared
import QG.Scalar.Fields.Operators.Restart
import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! Short singleton histories in the Newton calibration. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet Boson
open private label_toAmp_amplitude from QG.Scalar.Fields.Probes.Moments.ResponseClassical

variable {c : Constants} {C : Chart c}

/-- The singleton starts with the prescribed kick, independently of the
orientation of the stored wait. -/
theorem singletonRestart (e : Canonical.Evolution C) (z : Label) (s : ℝ) :
    Canonical.restart e [(z,s)] 0 = energyData c z := by
  simp [Canonical.restart, Canonical.follow]

private theorem singletonWaitValid (e : Canonical.Evolution C) (z : Label)
    {s δ η : ℝ} (hδ : 0 < δ) (hsize : xNorm 6 (energyData c z) ≤ δ)
    (hsmall : δ + η ≤ e.small) (htime : |s| * δ + η ≤ e.time) :
    Canonical.validStarts e [(z,s)] η := by
  intro i
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  have hre : Canonical.restart e [(z,s)] i = energyData c z := by
    rw [hi, singletonRestart]
  refine ⟨hre ▸ CarrierLabels.smoothLabels c z, δ, hδ, ?_, hsmall, ?_⟩
  · rwa [hre]
  · simpa [hi] using htime

/-- One entrance on the original solved flow. The entire closed interval has
a strict size and duration margin for the singleton histories it contains.
The history variation uses the supplied tangent, with variations taken
before the same physical kick. -/
structure ShortSignedEntrance (e : Canonical.Evolution C) (S : History → Tangent)
    (z : Label) (δ T : ℝ) : Prop where
  size : δ ∈ Ioc 0 e.small
  entrance : xNorm 6 (energyData c z) ≤ δ
  horizon : 0 ≤ T ∧ T < e.time / δ
  valid : ∃ η > (0 : ℝ), ∀ s, |s| ≤ T → Canonical.validStarts e [(z,s)] η
  singleton : ∀ s, |s| ≤ T → Canonical.GoodFamily e {[(z,s)]}
  solves : ScalarModel.solves e.radius e.grad (energyData c z) (e.flow (energyData c z)) (e.time / δ)
  reconstruction : RegularSlices.Reconstructs c e.lift (e.flow (energyData c z)) (e.time / δ)
  opening : CommonDevelopment.cauchyData c (e.lift (e.flow (energyData c z) 0))
      (e.flow (energyData c z) 0) =
    CommonDevelopment.cauchyData c (e.lift (energyData c z)) (energyData c z)
  chartEnergy : e.E (energyData c z) = C.energy z
  variation : ∀ s, |s| ≤ T → ∀ v : Label,
    Canonical.TangentRestarts e [(z,s)] v ∧
      L2Limit (𝓝[≠] (0 : ℝ))
        (fun u => toAmp c (u⁻¹ •
          (e.flow (u • energyData c v + energyData c z) s - e.flow (energyData c z) s)))
        ((S [(z,s)]).direct (amplitude c.hbar v))
  charges : ∀ s, |s| ≤ T →
    xNorm 6 (e.flow (energyData c z) s) ≤ e.bound * δ ∧
    e.E (e.flow (energyData c z) s) = C.energy z ∧
    flux (e.flow (energyData c z) s) = flux (energyData c z)
  fieldEquation : ∀ s, |s| ≤ T → ∀ r,
    fieldEq c (metricPath c e.lift (e.flow (energyData c z)))
      (scalarPath (e.flow (energyData c z))) (s,r) = 0
  branch : ∀ s, |s| ≤ T →
    TangentBuffer.OnBranch e.stationaryBranch (e.flow (energyData c z) s)
  gradient : ∀ s, |s| ≤ T →
    X 2 (e.grad (e.flow (energyData c z) s)) ∧
    xNorm 2 (e.grad (e.flow (energyData c z) s)) ≤ e.bound * (e.bound * δ)
  phase : ∀ s, |s| ≤ T → ∀ v : Label,
    |ell c (amplitude c.hbar v) (e.flow (energyData c z) s)| ≤
      2 * (e.bound * δ * normAmp (toAmp c (amplitude c.hbar v)))

/-- A strict order-six entrance and one short positive bound on the absolute
duration supply both signed waits, all shortened waits and the zero mark. -/
theorem shortSignedEntrance (e : Canonical.Evolution C) {S : History → Tangent}
    (hS : Canonical.Linearizes e S) {z : Label} {δ T : ℝ}
    (hchart : smallData C.radius z) (hδ : 0 < δ) (hsize : xNorm 6 (energyData c z) ≤ δ)
    (hsmall : δ < e.small) (hT : 0 ≤ T) (htime : T * δ < e.time) :
    ShortSignedEntrance e S z δ T := by
  let y := energyData c z
  have hy := CarrierLabels.smoothLabels c z
  have hδ' : δ ∈ Ioc 0 e.small := ⟨hδ, hsmall.le⟩
  have hT' : T < e.time / δ := (lt_div_iff₀ hδ).mpr htime
  have hdate (s : ℝ) (hs : |s| ≤ T) : |s| ≤ e.time / δ := hs.trans hT'.le
  let η := min (e.small - δ) (e.time - T * δ)
  have hη : 0 < η := lt_min (sub_pos.mpr hsmall) (sub_pos.mpr htime)
  have hvalid (s : ℝ) (hs : |s| ≤ T) : Canonical.validStarts e [(z,s)] η :=
    singletonWaitValid e z hδ hsize (by linarith [min_le_left (e.small - δ) (e.time - T * δ)])
      (by linarith [mul_le_mul_of_nonneg_right hs hδ.le,
        min_le_right (e.small - δ) (e.time - T * δ)])
  have hreg (s : ℝ) (hs : |s| ≤ T) : Canonical.Regular e [(z,s)] :=
    singletonWaitValid e z hδ hsize (by simpa only [add_zero] using hsmall.le)
      (by simpa only [add_zero] using (mul_le_mul_of_nonneg_right hs hδ.le).trans htime.le)
  have hev := e.evolution y δ hy hsize hδ'
  have hstart := e.actualCauchyAtStart hy hsize hδ'
  have hb : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  have he : e.E y = C.energy z := by
    apply e.agrees z hchart
    have hle := (lower_X (show (2 : ℕ) ≤ 6 by decide) (hy 6)).2.trans hsize
    refine ⟨hy 2, ?_⟩
    have hSmall : e.small ≤ e.bound * e.small := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right e.positive.2.2.2.1 e.positive.2.1.le
    exact (hle.trans hsmall.le).trans_lt (hSmall.trans_lt e.positive.2.2.2.2)
  refine ⟨hδ', hsize, ⟨hT, hT'⟩, ⟨η, hη, hvalid⟩,
    fun s hs => Or.inr ⟨_, hreg s hs, rfl⟩,
    hev.1, e.regularSlices y δ hy hsize hδ', hstart, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs v
    obtain ⟨hRestarts, hDiff⟩ := hS _ (hreg s hs) v
    exact ⟨hRestarts, by simpa [Canonical.follow] using hDiff⟩
  · intro s hs
    obtain ⟨h₆, hE, hFlux, _⟩ := hev.2.2 s (hdate s hs)
    exact ⟨h₆, hE.trans he, hFlux⟩
  · exact fun s hs => (hev.2.2 s (hdate s hs)).2.2.2
  · intro s hs
    obtain ⟨hBall, hSmooth, _⟩ := hev.1.2 s (abs_le.mp (hdate s hs))
    exact e.onBranch hBall hSmooth
  · intro s hs
    obtain ⟨hBall, hSmooth, _⟩ := hev.1.2 s (abs_le.mp (hdate s hs))
    have hGrad := e.analytic (e.flow y s) hBall
    have hX := (lower_X (show (2 : ℕ) ≤ 6 by decide) (hSmooth 6)).2.trans
      (hev.2.2 s (hdate s hs)).1
    exact ⟨hGrad.1, (le_add_of_nonneg_left (abs_nonneg _)).trans
      (hGrad.2.1.trans (mul_le_mul_of_nonneg_left hX hb))⟩
  · intro s hs v
    have hSmooth := (hev.1.2 s (abs_le.mp (hdate s hs))).2.1
    obtain ⟨hAmp, hNorm₂⟩ := amplitude_norm_of_X (hSmooth 2)
    have hNorm := hNorm₂.trans
      ((lower_X (show (2 : ℕ) ≤ 6 by decide) (hSmooth 6)).2.trans
        (hev.2.2 s (hdate s hs)).1)
    rw [ell, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      ((pair_bound hAmp (label_toAmp_amplitude c v)).trans
        (mul_le_mul_of_nonneg_right hNorm (Real.sqrt_nonneg _)))) (by norm_num)

/-- A single closed strength and time box works for a finite set of rays
using the supplied weighted entrance radius and one positive restart margin.
This includes both signs and all intermediate times. -/
theorem shortSignedEntrance_finiteRays {ι : Type*} [Finite ι]
    (e : Canonical.Evolution C) {S : History → Tangent} (hS : Canonical.Linearizes e S)
    {r δ : ℝ} (hr : 0 < r) (hrC : r ≤ C.radius) (hδ : δ ∈ Ioo 0 e.small)
    (hsize : ∀ v, smallData r v → xNorm 6 (energyData c v) ≤ δ) (z : ι → Label) :
    ∃ a₀ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ i a, |a| ≤ a₀ →
        smallData r (a • z i) ∧ ShortSignedEntrance e S (a • z i) δ T ∧
        ∀ s, |s| ≤ T → Canonical.validStarts e [(a • z i,s)] η := by
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, smallData r (a • z i) := by
    apply Filter.eventually_all.mpr
    intro i
    have hCont : Continuous (fun a : ℝ => a • z i) := continuous_id.smul continuous_const
    exact (hCont.tendsto' 0 0 (zero_smul ℝ (z i))).eventually (QG.Geometry.smallData_nhds hr)
  obtain ⟨a₁, ha₁, ha⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let T := e.time / (2 * δ)
  have hT : 0 < T := div_pos e.positive.2.2.1 (by positivity [hδ.1])
  have htime : T * δ < e.time := by
    have hEq : T * δ = e.time / 2 := by
      dsimp only [T]
      field_simp [hδ.1.ne']
    rw [hEq]
    exact half_lt_self e.positive.2.2.1
  let η := min (e.small - δ) (e.time - T * δ)
  have hη : 0 < η := lt_min (sub_pos.mpr hδ.2) (sub_pos.mpr htime)
  refine ⟨a₁ / 2, half_pos ha₁, T, hT, η, hη, fun i a hai => ?_⟩
  have hmem : a ∈ Metric.ball 0 a₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hai.trans_lt (half_lt_self ha₁)
  have hz := ha a hmem i
  have hnorm := hsize _ hz
  refine ⟨hz, shortSignedEntrance e hS (QG.Geometry.smallData_mono hrC hz)
    hδ.1 hnorm hδ.2 hT.le htime, fun s hs => ?_⟩
  exact singletonWaitValid e _ hδ.1 hnorm
    (by linarith [min_le_left (e.small - δ) (e.time - T * δ)])
    (by linarith [mul_le_mul_of_nonneg_right hs hδ.1.le,
      min_le_right (e.small - δ) (e.time - T * δ)])

/-- The affine opening labels of the displacements stay in the same weighted ball for a
closed interval chosen before the measurement error and scale. -/
theorem shortSignedEntrance_affineLabels (e : Canonical.Evolution C)
    {S : History → Tangent} (hS : Canonical.Linearizes e S)
    {r δ T : ℝ} (hrC : r ≤ C.radius) (hδ : δ ∈ Ioo 0 e.small)
    (hsize : ∀ v, smallData r v → xNorm 6 (energyData c v) ≤ δ)
    (hT : 0 ≤ T) (htime : T * δ < e.time) {z : Label} (hz : smallData r z) (a : Label) :
    ∃ d > (0 : ℝ), ∀ u ∈ Icc (-d) d,
      smallData r (z + u • a) ∧ ShortSignedEntrance e S (z + u • a) δ T := by
  have hCont : Continuous (fun u : ℝ => z + u • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hTendsto : Tendsto (fun u : ℝ => z + u • a) (𝓝 0) (𝓝 z) :=
    hCont.tendsto' 0 z (by simp)
  have hNear : ∀ᶠ u in 𝓝 (0 : ℝ), smallData r (z + u • a) :=
    hTendsto.eventually ((QG.Geometry.smallData_open r).eventually_mem hz)
  obtain ⟨d, hd, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨d / 2, half_pos hd, fun u hu => ?_⟩
  have hu' : u ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hu).trans_lt (half_lt_self hd)
  have h := hBall u hu'
  exact ⟨h, shortSignedEntrance e hS (QG.Geometry.smallData_mono hrC h)
    hδ.1 (hsize _ h) hδ.2 hT htime⟩

/-- The stored orientation only changes the interval of observation. Both
histories read the identical flow and the chart's original lift. -/
theorem shortSignedEntrance_oriented (e : Canonical.Evolution C) (z : Label) (s : ℝ) :
    Canonical.segment e [(z,s)] 0 = e.flow (energyData c z) ∧
    Canonical.waitMetric e [(z,s)] 0 = metricPath c e.lift (e.flow (energyData c z)) ∧
    Canonical.waitScalar e [(z,s)] 0 = scalarPath (e.flow (energyData c z)) ∧
    (∀ t ∈ uIcc 0 s, Canonical.follow e (atDate [(z,s)] 0 t) = e.flow (energyData c z) t) := by
  have hseg : Canonical.segment e [(z,s)] 0 = e.flow (energyData c z) := by
    rw [Canonical.segment, singletonRestart]
  refine ⟨hseg, by rw [Canonical.waitMetric, hseg], by rw [Canonical.waitScalar, hseg], ?_⟩
  intro t ht
  have hwait : waitTime [(z,s)] 0 = s := rfl
  rw [← hwait] at ht
  rw [followAtDate e (by simp) ht, hseg]

/-- The canonical time derivative in each energy graph, and the physical
ADM spatial metric and scalar derivatives on the same solved fields. -/
theorem ShortSignedEntrance.derivatives {e : Canonical.Evolution C} {S : History → Tangent}
    {z : Label} {δ T : ℝ} (h : ShortSignedEntrance e S z δ T) {s : ℝ} (hs : |s| ≤ T) :
    (∀ m, HasDerivAt (fun t => coordinates m (e.flow (energyData c z) t))
      (coordinates m (vectorField (e.grad (e.flow (energyData c z) s)))) s) ∧
    (∀ r, RegularSlices.Velocities c e.lift (e.flow (energyData c z)) s r) := by
  have hmem := abs_le.mp (hs.trans h.horizon.2.le)
  exact ⟨fun m => solves_coordinates_hasDerivAt h.solves m s hmem,
    h.reconstruction.velocity s hmem⟩

/-- The unweighted physical amplitude stays in its actual Lebesgue L²
carrier on the entire short signed interval, with the infrared bound. -/
theorem ShortSignedEntrance.physicalAmplitude {e : Canonical.Evolution C}
    {S : History → Tangent} {z : Label} {δ T : ℝ} (h : ShortSignedEntrance e S z δ T)
    {s : ℝ} (hs : |s| ≤ T) :
    Amplitude (toAmp c (e.flow (energyData c z) s)) ∧
      normAmp (toAmp c (e.flow (energyData c z) s)) ≤
        normAmp (toAmp c (energyData c z)) +
          ((Real.sqrt c.hbar)⁻¹ * (e.bound * e.radius)) * |s| :=
  Fields.flow_toAmp_bound e (CarrierLabels.smoothLabels c z) h.entrance h.size
    (Fields.energy_toAmp c z) (hs.trans h.horizon.2.le)

/-- The observed phase has the true Hamiltonian time derivative. The
open buffer makes this a two-sided derivative at both signed endpoints. -/
theorem ShortSignedEntrance.phaseDerivative {e : Canonical.Evolution C} {S : History → Tangent}
    {z : Label} {δ T : ℝ} (h : ShortSignedEntrance e S z δ T) {s : ℝ} (hs : |s| ≤ T)
    (v : Label) :
    HasDerivAt (fun t => ell c (amplitude c.hbar v) (e.flow (energyData c z) t))
      (ell c (amplitude c.hbar v) (vectorField (e.grad (e.flow (energyData c z) s)))) s := by
  have hd := (Fields.ellPhase c v).hasFDerivAt.comp_hasDerivAt s ((h.derivatives hs).1 0)
  rw [Fields.ellPhase_coordinates c v (vectorField_X0 (h.gradient s hs).1)] at hd
  apply hd.congr_of_eventuallyEq
  have ho := abs_lt.mp (hs.trans_lt h.horizon.2)
  filter_upwards [Ioo_mem_nhds ho.1 ho.2] with t ht
  exact (Fields.ellPhase_coordinates c v ((h.solves.2 t (Ioo_subset_Icc_self ht)).2.1 0)).symm

end QG.Scalar.Geometry
