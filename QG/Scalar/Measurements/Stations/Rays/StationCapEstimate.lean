import QG.Scalar.Measurements.Stations.Rays.StationCapResidual
import QG.Scalar.Measurements.Stations.Rays.StationCapComparison
import QG.Scalar.Measurements.Stations.Rays.StationCapChange

/-! Comparison of the cut energy and the affine cap energy. -/

noncomputable section

open MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

theorem stationCapEstimate {B : ℝ} (hB : 1 ≤ B) :
    ∃ K ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {b d C : ℝ} {n : ℕ}
      {u v : ℝ × ℝ → ℝ} {X : ℝ → ℝ},
    0 < b → b ≤ B → 0 < d → 1 ≤ C → 1 ≤ n →
    StationWaveControl b 0 B 0 u v →
    StrictMonoOn X (Icc 0 d) → (∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 X s) → X 0 = 0 → X d = b →
    (∀ s ∈ Ioo 0 d, B⁻¹ ≤ deriv X s ∧ deriv X s ≤ B) →
    ∀ (Y : ι → ℝ × ℝ → ℝ) (G : ι → ℝ → ℝ),
    let W := stationCapMass u n
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
        ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p) →
    (∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 → ContDiffAt ℝ 2 (Y i) p) →
    (∀ i, ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 (Y i) (t,0) ∧ Y i (t,0) = 0) →
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      ∑ i, (stationWaveResidual W (Y i) p)^2 ≤ C * ∑ i, stationWaveDensity W (Y i) p) →
    (∀ i, ∀ s ∈ Ioo 0 d, Y i (b-X s,X s) = G i s) →
    let E := fun i x => stationWaveDensity W (Y i) (0,x)
    let I := ∑ i, ∫ x in (0:ℝ)..b, E i x
    let J := ∑ i, ∫ s in (0:ℝ)..d, (deriv (G i) s)^2 + (n:ℝ)*(n+1)*(G i s / s)^2
    (∀ i, IntervalIntegrable (E i) volume 0 b ∧ 0 ≤ (∫ x in (0:ℝ)..b, E i x)) ∧
    I ≤ (K * Real.exp ((2*C+1)*b)) * J ∧ J ≤ (K * Real.exp ((2*C+1)*b)) * I := by
  obtain ⟨K, hK, hChange⟩ := stationCapChange hB
  refine ⟨K, hK, ?_⟩
  intro ι _ b d C n u v X hb hbB hd hC hn hControl hX hXSmooth hX₀ hXd hXRate
    Y G W hW hY hAxis hResidual hMatch E I J
  let a : ℝ := (n:ℝ)*(n+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hn'
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let S := seedMasterGraphTriangle 1 b
  let k (p : ℝ × ℝ) := p.2^2 + a * (1 + p.2^2 * u p)
  have hu : ContinuousOn u S := by
    intro p hp
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    exact (hControl.regular p ht htx hp.1.1).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn k S :=
    (continuous_snd.continuousOn.pow 2).add (continuousOn_const.mul
      (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hw (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧
        |angularSliceDeriv W p| ≤ C*W p := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    refine ⟨?_, hW p ht htx hx⟩
    change p.2^2 + a * (1 + p.2^2 * u p) =
      p.2^2 * (1 + a * (1 + p.2^2 * u p) / p.2^2)
    field_simp [hx.ne']
  obtain ⟨hIntegrable, hCutToCap, hCapToCut⟩ :=
    stationCapComparison hb (zero_le_one.trans hC) W k Y hk hw
      (fun i p hp hx => hY i p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hx)
      hAxis (fun p hp hx => hResidual p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2 hx)
  let g (i : ι) (x : ℝ) := Y i (b-x,x)
  let w (x : ℝ) := W (b-x,x)
  let F (i : ι) (x : ℝ) := (deriv (g i) x)^2 + w x * (g i x)^2
  let H (i : ι) (s : ℝ) := (deriv (G i) s)^2 + a * (G i s / s)^2
  let Jcap := ∑ i, ∫ x in (0:ℝ)..b, F i x
  have hg (i : ι) (x : ℝ) (hx : x ∈ Ioo 0 b) : DifferentiableAt ℝ (g i) x := by
    have hLocal : DifferentiableAt ℝ (Y i) (b-x,x) :=
      (hY i (b-x,x) (sub_nonneg.mpr hx.2.le) (by dsimp; linarith) hx.1).differentiableAt (by norm_num)
    have hCurve : DifferentiableAt ℝ (fun r : ℝ => (b-r,r)) x :=
      ((differentiableAt_const b).sub differentiableAt_id).prodMk differentiableAt_id
    exact hLocal.comp (f := fun r : ℝ => (b-r,r)) x hCurve
  have hWeight (x : ℝ) (hx : x ∈ Ioo 0 b) :
      1 + a * B⁻¹ / x^2 ≤ w x ∧ w x ≤ 1 + a * B / x^2 := by
    obtain ⟨_, hLow, hHigh, _⟩ :=
      hControl.bounds (b-x,x) (sub_nonneg.mpr hx.2.le) (by dsimp; linarith) hx.1.le
    change B⁻¹ ≤ 1 + x^2*u (b-x,x) at hLow
    change 1 + x^2*u (b-x,x) ≤ B at hHigh
    change 1 + a * B⁻¹ / x^2 ≤ 1 + a * (1 + x^2*u (b-x,x)) / x^2 ∧
      1 + a * (1 + x^2*u (b-x,x)) / x^2 ≤ 1 + a * B / x^2
    have hBound {r t : ℝ} (hrt : r ≤ t) : 1 + a*r/x^2 ≤ 1 + a*t/x^2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrt (zero_le_one.trans ha)) (sq_nonneg _))
    exact ⟨hBound hLow, hBound hHigh⟩
  have hMode (i : ι) :
      (∫ x in (0:ℝ)..b, F i x) ≤ K * (∫ s in (0:ℝ)..d, H i s) ∧
      (∫ s in (0:ℝ)..d, H i s) ≤ K * (∫ x in (0:ℝ)..b, F i x) :=
    (hChange ha hb hbB hd X (g i) (G i) w hX hXSmooth hX₀ hXd hXRate (hg i) (hMatch i)
      hWeight (hIntegrable i).2.1).2
  have hCapToAffine : Jcap ≤ K * J := calc
    Jcap ≤ ∑ i, K * (∫ s in (0:ℝ)..d, H i s) :=
      Finset.sum_le_sum fun i _ => (hMode i).1
    _ = K * J := (Finset.mul_sum ..).symm
  have hAffineToCap : J ≤ K * Jcap := calc
    J ≤ ∑ i, K * (∫ x in (0:ℝ)..b, F i x) :=
      Finset.sum_le_sum fun i _ => (hMode i).2
    _ = K * Jcap := (Finset.mul_sum ..).symm
  have hExp : 0 ≤ Real.exp ((2*C+1)*b) := (Real.exp_pos _).le
  refine ⟨fun i => ⟨(hIntegrable i).1, (hIntegrable i).2.2.1⟩, ?_, ?_⟩
  · calc
      I ≤ Real.exp ((2*C+1)*b) * Jcap := hCutToCap
      _ ≤ Real.exp ((2*C+1)*b) * (K * J) :=
        mul_le_mul_of_nonneg_left hCapToAffine hExp
      _ = (K * Real.exp ((2*C+1)*b)) * J := by ring
  · calc
      J ≤ K * Jcap := hAffineToCap
      _ ≤ K * (Real.exp ((2*C+1)*b) * I) :=
        mul_le_mul_of_nonneg_left hCapToCut (zero_le_one.trans hK)
      _ = (K * Real.exp ((2*C+1)*b)) * I := by ring

end QG.Scalar.Measurements.Stations
