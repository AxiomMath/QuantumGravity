import QG.Scalar.Measurements.Stations.Waves.StationWaveTriangle
import QG.Scalar.Measurements.Stations.Waves.StationWaveAxis
import QG.Scalar.Measurements.Stations.Waves.StationWavePoint
import QG.Scalar.Measurements.Stations.Waves.StationWavePotential
import QG.Scalar.Measurements.Stations.Waves.StationWaveTraceCost

/-! Propagate a common list of physical wave jets back from the null face. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A classical solution on a closed cone. At the axis only the first
derivatives of each time jet and the regular boundary condition enter. -/
structure StationWaveField (b t : ℝ) (d : ℕ) (V Y : ℝ × ℝ → ℝ)
    (f : ℕ → ℝ → ℝ) : Prop where
  regular : ∀ p : ℝ × ℝ, t ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
    ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y p
  equation : ∀ p : ℝ × ℝ, t ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
    ∀ i ≤ d, stationWaveTime (stationWaveResidual V Y) i p = 0
  axis : ∀ s ∈ Icc t b, ∀ i ≤ d,
    ContDiffAt ℝ 1 (stationWaveTime Y i) (s,0) ∧ stationWaveTime Y i (s,0) = 0
  trace : ∀ x ∈ Ioc 0 (b-t), ∀ i ≤ d, stationWaveTime Y i (b-x,x) = f i x

/-- Uniform bounds on the regular parts of the centrifugal factor and
the mass term over the cone. -/
structure StationWaveControl (b t B : ℝ) (d : ℕ) (u v : ℝ × ℝ → ℝ) : Prop where
  regular : ∀ p : ℝ × ℝ, t ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
    ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) u p ∧ ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) v p
  bounds : ∀ p : ℝ × ℝ, t ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
    p.2 ≤ B ∧ B⁻¹ ≤ 1+p.2^2*u p ∧ 1+p.2^2*u p ≤ B ∧
    ∀ i ≤ d+1, |stationWaveTime u i p| ≤ B ∧ |stationWaveTime v i p| ≤ B

def stationWaveCut (b t : ℝ) (u : ℝ × ℝ → ℝ) (m : ModeIndex)
    (Y : ℝ × ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ r in (0:ℝ)..(b-t), stationWaveDensity (stationWaveMass id u m) (stationWaveTime Y j) (t,r)

private theorem stationWaveBall_mem {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ seedMasterGraphTriangle 1 R) : 0 ≤ p.1 ∧ p.1+p.2 ≤ R :=
  ⟨hp.2.1,le_sub_iff_add_le.mp (hp.2.2.trans_eq (one_mul _))⟩

private theorem stationWaveBall_face {R r : ℝ} (hr : r ∈ Ioc 0 R) :
    (R-r,r) ∈ seedMasterGraphTriangle 1 R :=
  ⟨⟨hr.1.le,hr.2⟩, sub_nonneg.mpr hr.2, (one_mul _).symm.le⟩

/-- The same energy constant works for every radius, harmonic, and jet.
The two powers in the cumulative weight are the full cost of one missing
time derivative. The trace can extend beyond the cut radius. -/
theorem stationWaveBall {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    ∃ L > (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl R 0 B d u v → ∀ (m : ModeIndex) (Y : ℝ × ℝ → ℝ) (f : ℕ → Profile),
      StationWaveField R 0 d (stationWavePotential id u v m) Y (fun i => f i m) →
      (∀ i ≤ d, ContDiff ℝ ∞ (f i m) ∧ HasCompactSupport (f i m) ∧
        tsupport (f i m) ⊆ Ici B⁻¹) →
      ∀ j ≤ d,
        IntegrableOn (fun r => stationWaveDensity (stationWaveMass id u m) (stationWaveTime Y j)
          (0,r)) (Ioc 0 R) ∧
        0 ≤ stationWaveCut R 0 u m Y j ∧
        stationWaveCut R 0 u m Y j ≤ L * stationWaveWeight (1+(m.degree:ℝ)) j
          (fun i => stationCellTraceEnergy (f i) m) := by
  obtain ⟨A,hA,hCoeff⟩ := stationWavePotential_bounds hB d
  obtain ⟨C,hC,hPoint⟩ := stationWavePoint hA d
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨Real.exp (C*((d:ℝ)+1)*B) * A, by positivity, ?_⟩
  intro R hR u v hBox m Y f hY hf j hj
  let S := seedMasterGraphTriangle 1 R
  let D := 1+(m.degree:ℝ)
  let W := stationWaveMass id u m
  let V := stationWavePotential id u v m
  let Z := stationWaveTime Y
  let E := fun i => stationWaveDensity W (Z i)
  let F := fun i => stationWaveFlux (Z i)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hR' : R ≤ B := (hBox.bounds (0,R) le_rfl (by simp) hR.le).1
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) := by
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    obtain ⟨hu,hv⟩ := hBox.regular p ht htx hr.le
    obtain ⟨hx,hl,hh,hj⟩ := hBox.bounds p ht htx hr.le
    exact hCoeff m id u v p contDiffAt_id hu hv hr hx hl hh hj
  have hZ (p : ℝ × ℝ) (hp : p ∈ S) (i : ℕ) (hi : i ≤ j) : ContDiffAt ℝ 1 (Z i) p := by
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    rcases hp.1.1.eq_or_lt with he|hr
    · have heq : p = (p.1,0) := Prod.ext rfl he.symm
      rw [heq]
      exact (hY.axis p.1 ⟨ht, by linarith only [htx,he]⟩ i (hi.trans hj)).1
    · exact stationWaveTime_regular i 1
        ((hY.regular p ht htx hr).of_le (by exact_mod_cast (show 1+i ≤ d+2 by omega)))
  have hDiv (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) (i : ℕ) (hi : i ≤ j) := by
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    obtain ⟨hw,hv,hw₀,hScale,hd,hGap,hJet,_⟩ := hW p hp hr
    exact hPoint hD W V Y p hw hv (hY.regular p ht htx hr) hw₀ hScale hd hGap hJet
      i (hi.trans hj) (hY.equation p ht htx hr i (hi.trans hj))
  have hW₀ (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) : 0 ≤ W p :=
    zero_le_one.trans (hW p hp hr).2.2.1
  have hE (p : ℝ × ℝ) (hp : p ∈ S) (hr : 0 < p.2) (i : ℕ) : 0 ≤ E i p := by
    have := hW₀ p hp hr
    dsimp only [E,stationWaveDensity]
    positivity
  have hExt (i : ℕ) (hi : i ≤ j) := by
    let k (p : ℝ × ℝ) := p.2^2 + angular m * (1+p.2^2*u p)
    have hu : ContinuousOn u S := fun p hp =>
      (hBox.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2
        hp.1.1).1.continuousAt.continuousWithinAt
    have hk : ContinuousOn k S := (continuous_snd.continuousOn.pow 2).add
      (continuousOn_const.mul (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
    have hw (p : ℝ × ℝ) (_ : p ∈ S) (hr : 0 < p.2) : k p = p.2^2 * W p := by
      dsimp only [k,W,stationWaveMass,id]
      field_simp
    exact stationWaveAxis hR W (Z i) k hk hw (fun p hp => hZ p hp i hi)
      (fun s hs => (hY.axis s hs i (hi.trans hj)).2)
  have hGraph (r) (hr : r ∈ Ioc 0 R) (i : ℕ) (hi : i ≤ j) : 0 ≤ E i (R-r,r) + F i (R-r,r) := by
    have hp := stationWaveBall_face hr
    have hw := hW₀ _ hp hr.1
    unfold E F
    rw [stationWaveCurrent_trace W R r (hZ _ hp i hi).differentiableAt_one]
    positivity
  have hTrace (i : ℕ) (hi : i ≤ j) := by
    obtain ⟨hs,hc,hr⟩ := hf i (hi.trans hj)
    have hCont (x) (hx : x ∈ Ioc 0 R) : ContinuousAt (fun y : ℝ => W (R-y,y)) x :=
      (hW _ (stationWaveBall_face hx) hx.1).1.continuousAt.comp
        (f := fun y => (R-y,y)) ((continuous_const.sub continuous_id).prodMk continuous_id).continuousAt
    refine stationWaveTraceCost W (Z i) (f i) m hA hR hCont
      (fun x hx => (hZ _ (stationWaveBall_face hx) i hi).differentiableAt_one)
      (fun x hx => hY.trace x (by simpa using hx) i (hi.trans hj))
      hs hc (fun _ hx => (inv_pos.mpr hB₀).trans_le (hr hx)) ?_
    intro x hx hxR
    have hx₀ := (inv_pos.mpr hB₀).trans_le (show B⁻¹ ≤ x from hr hx)
    exact (hW _ (stationWaveBall_face ⟨hx₀,hxR⟩) hx₀).2.2.2.2.2.2.2 (hr hx)
  constructor
  · obtain ⟨E₀,_,h₀,_,_,hmatch⟩ := hExt j le_rfl
    have hCut : MapsTo (fun r : ℝ => ((0:ℝ),r)) (Icc 0 R) S :=
      fun _ hr => ⟨hr,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
    have hc : ContinuousOn (fun r => E₀ (0,r)) (Icc 0 R) :=
      h₀.comp (continuous_const.prodMk continuous_id).continuousOn hCut
    exact ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun _ hr => (hmatch _ (hCut ⟨hr.1.le,hr.2⟩) hr.1).1) measurableSet_Ioc
  rw [stationWaveCut,sub_zero]
  constructor
  · rw [intervalIntegral.integral_of_le hR.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun r hr =>
      hE (0,r) ⟨⟨hr.1.le,hr.2⟩,le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩ hr.1 j)
  refine (stationWaveWeight_triangle hD hC.le hR j E F hExt
    (fun p hp hr i hi => ⟨(hDiv p hp hr i hi).1,(hDiv p hp hr i hi).2.1⟩)
    (fun p hp hr i _ => hE p hp hr i)
    (fun p hp hr i hi => (hDiv p hp hr i hi).2.2) hGraph (fun i hi => (hTrace i hi).1)).trans ?_
  let T (i : ℕ) := stationCellTraceEnergy (f i) m
  have hT : 0 ≤ stationWaveWeight D j T := by
    apply Finset.sum_nonneg
    intro i _
    have h₀ : 0 ≤ T i := integral_nonneg fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hD) _) h₀
  rw [mul_assoc (Real.exp _) A]
  refine le_trans (b := Real.exp (C*((j:ℝ)+1)*R) * (A * stationWaveWeight D j T)) ?_
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mul_nonneg hA₀.le hT))
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    unfold stationWaveWeight
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (hTrace i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2
      (pow_nonneg (zero_le_one.trans hD) _)
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr hj) _) hC.le)
      hR' hR.le (by positivity)

end QG.Scalar.Measurements.Stations
