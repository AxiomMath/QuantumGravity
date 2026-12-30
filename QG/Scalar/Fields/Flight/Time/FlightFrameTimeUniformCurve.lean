import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCurve
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Normalization.Vacuum

/-! A homogeneous observation bounded on every smooth label curve
has a uniform price at a single finite energy order. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Canonical Canonical.TangentBuffer QG.Scalar.Geometry Set

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem flight_frame_time_uniform_curve (c : Constants) {ι : Type}
    (F : Label → Label → ι → ℝ)
    (scale : ∀ r > (0:ℝ), ∀ w u i, F (r • w) (r • u) i = r * F w u i)
    (bound : ∀ w u : ℝ → Label, SmoothFamily (fun t => energyData c (w t)) univ →
      SmoothFamily (fun t => energyData c (u t)) univ →
      ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 4, ∀ s ∈ Icc (0:ℝ) 4, ∀ i, F (w t) (u s) i ≤ C) :
    ∃ m : ℕ, ∃ C ≥ (0:ℝ), ∀ w u i, F w u i ≤
      C * (1 + xNorm m (energyData c w) + xNorm m (energyData c u)) := by
  obtain ⟨ε,hε,curve⟩ := flight_frame_time_curve c
  by_contra! bad
  have step (n : ℕ) : ∃ w u : Label, (∀ m ≤ n, xNorm m (energyData c w) ≤ ε n) ∧
      (∀ m ≤ n, xNorm m (energyData c u) ≤ ε n) ∧ ∃ i, (n:ℝ) < F w u i := by
    obtain ⟨w,u,i,hi⟩ := bad n (n/ε n) (div_nonneg (Nat.cast_nonneg _) (hε n).le)
    let a := 1 + xNorm n (energyData c w) + xNorm n (energyData c u)
    let r := ε n / a
    have hw := xNorm_nonneg n (energyData c w)
    have hu := xNorm_nonneg n (energyData c u)
    have ha : 0 < a := by unfold a; positivity
    have hr : 0 < r := div_pos (hε n) ha
    have price : r * a = ε n := div_mul_cancel₀ _ ha.ne'
    have size (v : Label) (h : xNorm n (energyData c v) ≤ a) (m : ℕ) (hm : m ≤ n) :
        xNorm m (energyData c (r • v)) ≤ ε n := by
      have hv := CarrierLabels.smoothLabels c v
      rw [energyData_smul,xNorm_smul r (hv m),abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left
        ((lower_X hm (hv n)).2.trans h) hr.le).trans_eq price
    refine ⟨r • w,r • u,size w (by unfold a; linarith only [hu]),
      size u (by unfold a; linarith only [hw]),i,?_⟩
    rw [scale r hr]
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hi hr)
    calc
      (n:ℝ) = (n/ε n) * (r*a) := by rw [price,div_mul_cancel₀ _ (hε n).ne']
      _ = _ := mul_left_comm ..
  choose w u hw hu i hi using step
  obtain ⟨v,hv,cover⟩ := curve w hw
  obtain ⟨y,hy,cover'⟩ := curve u hu
  obtain ⟨C,hC⟩ := bound v y hv hy
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨t,ht,hv'⟩ := cover n
  obtain ⟨s,hs,hy'⟩ := cover' n
  exact (not_lt.mpr (hC t ht s hs (i n))) (by rw [hv',hy']; exact hn.trans (hi n))

end QG.Scalar.Fields
