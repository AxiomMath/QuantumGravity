import QG.Scalar.Measurements.Stations.Ward.StationWardTransport
import QG.Scalar.Measurements.Stations.Rays.StationCapComparison
import QG.Scalar.Measurements.Stations.Rays.StationCapResidual

/-! Wave energies on the master cone and a nested observation rectangle. -/

noncomputable section

open MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {R s l a b d C : ℝ}
  {W : ℝ × ℝ → ℝ} {Y : ι → ℝ × ℝ → ℝ}

/-- These are the coefficient and residual estimates used for the null cap,
with one mass for the two components of a polar pair. -/
structure StationWardWave (R C : ℝ) (W : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ) : Prop where
  radius : 0 < R
  constant : 1 ≤ C
  scale : ∃ k : ℝ × ℝ → ℝ, ContinuousOn k (seedMasterGraphTriangle 1 R) ∧
    ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → k p = p.2^2 * W p
  mass : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
    ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C * W p
  wave : ∀ i, ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → ContDiffAt ℝ 2 (Y i) p
  axis : ∀ i, ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0
  residual : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
    (∑ i, (stationWaveResidual W (Y i) p)^2) ≤ C * ∑ i, stationWaveDensity W (Y i) p

def stationWardInitial (W : ℝ × ℝ → ℝ) (Y : ι → ℝ × ℝ → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∫ r in (0:ℝ)..a, stationWaveDensity W (Y i) (0,r)

def stationWardTimeNormSq (Y : ι → ℝ × ℝ → ℝ) (s l d : ℝ) : ℝ :=
  ∫ t in s..l, ∫ r in (0:ℝ)..d, ∑ i, ((Y i (t,r))^2 + (angularSliceDeriv (Y i) (t,r))^2)

def stationWardValueNormSq (Y : ι → ℝ × ℝ → ℝ) (s l b : ℝ) : ℝ :=
  ∫ t in s..l, ∫ r in (0:ℝ)..b, ∑ i, (Y i (t,r))^2

theorem stationWardSubset (h : l + d ≤ R) :
    Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d ⊆ seedMasterGraphTriangle 1 R := by
  intro p hp
  have total := (add_le_add hp.1.2 hp.2.2).trans h
  exact ⟨⟨hp.2.1, (le_add_of_nonneg_left hp.1.1).trans total⟩,hp.1.1,
    by rw [one_mul]; exact le_sub_iff_add_le.mpr total⟩

namespace StationWardWave

theorem ofMass {N : ℝ} {n : ℕ} {u v : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hC : 1 ≤ C) (control : StationWaveControl R 0 N 0 u v)
    (reg : ∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 → ContDiffAt ℝ 2 (Y i) p)
    (axis : ∀ i, ∀ t ∈ Icc 0 R, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0)
    (point : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
      let W := stationCapMass u n
      (ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p) ∧
      (∑ i, (stationWaveResidual W (Y i) p)^2) ≤ C * ∑ i, stationWaveDensity W (Y i) p) :
    StationWardWave R C (stationCapMass u n) Y := by
  have h p (hp : p ∈ seedMasterGraphTriangle 1 R) :=
    point p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2
  refine ⟨hR,hC,?_,fun p hp hx => (h p hp hx).1,
    fun i p hp => reg i p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2,
    axis,fun p hp hx => (h p hp hx).2⟩
  have hu : ContinuousOn u (seedMasterGraphTriangle 1 R) := by
    intro p hp
    obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    exact (control.regular p ht htx hp.1.1).1.continuousAt.continuousWithinAt
  refine ⟨fun p => p.2^2 + (n:ℝ)*(n+1)*(1 + p.2^2*u p),
    (continuous_snd.continuousOn.pow 2).add (continuousOn_const.mul
      (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu))),?_⟩
  intro p _ hx
  unfold stationCapMass
  field_simp [hx.ne']

theorem regular (H : StationWardWave R C W Y) (i : ι) {p : ℝ × ℝ}
    (hp : p ∈ seedMasterGraphTriangle 1 R) : ContDiffAt ℝ 1 (Y i) p := by
  rcases hp.1.1.eq_or_lt with he | hx
  · obtain ⟨ht,htx⟩ := stationWaveBall_mem hp
    have eq : p = (p.1,0) := Prod.ext rfl he.symm
    rw [eq]
    exact (H.axis i p.1 ⟨ht,by linarith only [htx,he]⟩).1
  · exact (H.wave i p hp hx).of_le (by norm_num)

theorem initial (H : StationWardWave R C W Y) (ha : 0 < a) (haR : a ≤ R) :
    (∀ i, IntervalIntegrable (fun x => stationWaveDensity W (Y i) (0,x)) volume 0 a) ∧
      0 ≤ stationWardInitial W Y a := by
  obtain ⟨k,hk,eq⟩ := H.scale
  have h := (stationCapComparison H.radius (zero_le_one.trans H.constant) W k Y hk
    (fun p hp hx => ⟨eq p hp hx,H.mass p hp hx⟩) H.wave H.axis H.residual).1
  refine ⟨fun i => (h i).1.mono_set (by
    rw [uIcc_of_le ha.le,uIcc_of_le H.radius.le]
    exact Icc_subset_Icc_right haR), Finset.sum_nonneg fun i _ => ?_⟩
  rw [intervalIntegral.integral_of_le ha.le]
  refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
  have hR := hx.2.trans haR
  have hm := zero_le_one.trans (H.mass (0,x)
    ⟨⟨hx.1.le,hR⟩,le_rfl,mul_nonneg zero_le_one (sub_nonneg.mpr hR)⟩ hx.1).2.1
  unfold stationWaveDensity
  positivity

theorem current (H : StationWardWave R C W Y) (hd : 0 < d) (h : l+d ≤ R) :
    let E := fun p => ∑ i, stationWaveDensity W (Y i) p
    let F := fun p => ∑ i, stationWaveFlux (Y i) p
    ∃ E₀ F₀, StationWardCurrent l d (2*C+1) E F E₀ F₀ := by
  intro E F
  obtain ⟨k,hk,hk'⟩ := H.scale
  obtain ⟨E₀,F₀,he,hf,haxis,hrep,hreg,hbound,_⟩ :=
    stationCapCurrent H.radius (zero_le_one.trans H.constant) W k Y hk
      (fun p hp hx => ⟨hk' p hp hx,H.mass p hp hx⟩) H.wave H.axis H.residual
  have sub := stationWardSubset h
  refine ⟨E₀,F₀,he.mono sub,hf.mono sub,
    fun t ht => haxis t ⟨ht.1,ht.2.trans ((le_add_of_nonneg_right hd.le).trans h)⟩,
    fun p hp => hrep p (sub hp),fun p hp => hreg p (sub hp),?_,
    fun p hp => hbound p (sub hp)⟩
  intro p hp hx
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have mass := mul_nonneg (zero_le_one.trans (H.mass p (sub hp) hx).2.1) (sq_nonneg (Y i p))
  unfold stationWaveDensity stationWaveFlux
  rw [abs_le]
  constructor <;> nlinarith only [mass,
    sq_nonneg (angularSliceDeriv (Y i) p + radialSliceDeriv (Y i) p),
    sq_nonneg (angularSliceDeriv (Y i) p - radialSliceDeriv (Y i) p)]

theorem initial_eq (H : StationWardWave R C W Y) (ha : 0 < a) (haR : a ≤ R)
    {E : ℝ × ℝ → ℝ}
    (h : ∀ r ∈ Ioo 0 a, E (0,r) = ∑ i, stationWaveDensity W (Y i) (0,r)) :
    stationWardInitial W Y a = ∫ r in (0:ℝ)..a, E (0,r) := by
  have hi := (H.initial ha haR).1
  unfold stationWardInitial
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  exact intervalIntegral.integral_congr_Ioo_of_le ha.le fun x hx => (h x hx).symm

end StationWardWave

end QG.Scalar.Measurements.Stations
