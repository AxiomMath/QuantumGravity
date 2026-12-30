import QG.Scalar.Measurements.Survey.Apparatus.NativePilotStrong
import QG.Scalar.Measurements.Survey.Estimation.ApparatusLocal
import QG.Scalar.Measurements.Survey.Apparatus.PilotMeshConvergence

/-! Uniform autonomous products converge on the original apparatus carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.Stations
open QG.Scalar.Integration (apparatus_free_zero)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {P : Apparatus x}

def apparatusMeshColumn {K : Hilbert} (hbar : ℝ) (B : ℕ → ℕ → Spectrum K) (s t : ℝ) (n : ℕ) (v : K.E) :
    ℕ → K.E
  | 0 => v
  | k+1 => QG.Oscillator.waitUnitary hbar (B n k) (pilotMeshWidth s t n)
      (apparatusMeshColumn hbar B s t n v k)

theorem apparatusMeshColumn_norm {K : Hilbert} (hbar : ℝ) (B : ℕ → ℕ → Spectrum K) (s t : ℝ) (n : ℕ)
    (v : K.E) (k : ℕ) : ‖apparatusMeshColumn hbar B s t n v k‖ = ‖v‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [apparatusMeshColumn, LinearIsometryEquiv.norm_map, ih]

/-- Telescope single-step comparison errors using the actual unitary of
each frozen perturbation. This compares the original flight at every mesh date. -/
private theorem apparatus_mesh_error {A : Spectrum P.H} {F : ℝ → Op P.H} {Φ : ℝ → Unitary P.H P.H}
    {a b t M ε : ℝ} (evolved : Evolved P F a b Φ)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    (ht : t ∈ Icc a b) (hM : 0 ≤ M)
    (n : ℕ) (B : ℕ → ℕ → Spectrum P.H) (v : P.H.E)
    (hFreeze : ∀ k < n+1, ApparatusFrozenDuhamel P (F (pilotMeshDate a t n k)) (B n k))
    (hBound : ∀ r ∈ Icc a t, ‖F r‖ ≤ M)
    (hOsc : ∀ k < n+1, ∀ r ∈ Icc (pilotMeshDate a t n k)
      (pilotMeshDate a t n (k+1)), ‖F r - F (pilotMeshDate a t n k)‖ ≤ ε) :
    ∀ k ≤ n+1,
      ‖Φ (pilotMeshDate a t n k) v - apparatusMeshColumn c.hbar B a t n v k‖ ≤
        (‖v‖ * (ε + 2*M^2*pilotMeshWidth a t n/c.hbar) / c.hbar) *
          (pilotMeshDate a t n k - a) := by
  let s := a
  let d := pilotMeshDate s t n
  let δ := pilotMeshWidth s t n
  let C := ‖v‖ * (ε+2*M^2*δ/c.hbar)/c.hbar
  have hd (k : ℕ) (hk : k ≤ n+1) : d k ∈ Icc s t := pilotMeshDate_mem ht.1 n k hk
  change ∀ k ≤ n+1, ‖Φ (d k) v - apparatusMeshColumn c.hbar B s t n v k‖ ≤ C * (d k-s)
  intro k
  induction k with
  | zero =>
      intro _
      have hStart : s ∈ Icc s b := ⟨le_rfl, ht.1.trans ht.2⟩
      have hA := (evolved.2.2 s hStart v).2
      change P.free (s-s) (Φ s v) = v + _ • (∫ r in s..s, _) at hA
      rw [sub_self, apparatus_free_zero, intervalIntegral.integral_same, smul_zero, add_zero] at hA
      change ‖Φ (pilotMeshDate s t n 0) v - v‖ ≤ C * (pilotMeshDate s t n 0-s)
      rw [pilotMeshDate_zero, hA, sub_self, norm_zero, sub_self, mul_zero]
  | succ k ih =>
      intro hk
      let W := QG.Oscillator.waitUnitary c.hbar (B n k) δ
      have hk' : k < n+1 := hk
      have hds : d k ∈ Icc s b := ⟨(hd k hk'.le).1, (hd k hk'.le).2.trans ht.2⟩
      have hdt : d (k+1) ∈ Icc s b := ⟨(hd (k+1) hk).1, (hd (k+1) hk).2.trans ht.2⟩
      have hOrder : d k ≤ d (k+1) := pilotMeshDate_mono ht.1 n (Nat.le_succ k)
      have heq : d (k+1)-d k = δ := pilotMeshDate_step s t n k
      have hErr := apparatus_frozen_error evolved hFree hds hdt hOrder heq.le hM
        (fun r hr => hBound r ⟨(hd k hk'.le).1.trans hr.1, hr.2.trans (hd (k+1) hk).2⟩)
        (hOsc k hk') (hFreeze k hk') v
      dsimp only at hErr
      rw [heq] at hErr
      change ‖Φ (d (k+1)) v - W (Φ (d k) v)‖ ≤ C * δ at hErr
      change ‖Φ (d (k+1)) v - W (apparatusMeshColumn c.hbar B s t n v k)‖ ≤ C * (d (k+1)-s)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (W (Φ (d k) v)) _).trans ?_
      rw [← map_sub, W.norm_map]
      exact (add_le_add hErr (ih hk'.le)).trans_eq (by rw [← heq]; ring)

/-- Convergence of the honest frozen spectra on the original input,
with no form-domain hypothesis on that input. -/
theorem apparatus_mesh_convergence {A : Spectrum P.H} {F : ℝ → Op P.H} {Φ : ℝ → Unitary P.H P.H}
    {a b t : ℝ} (evolved : Evolved P F a b Φ)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t)) (trace : SwitchTrace F a b)
    (ht : t ∈ Icc a b) (B : ℕ → ℕ → Spectrum P.H)
    (hFreeze : ∀ n k, k < n+1 → ApparatusFrozenDuhamel P (F (pilotMeshDate a t n k)) (B n k))
    (v : P.H.E) :
    Tendsto (fun n : ℕ => apparatusMeshColumn c.hbar B a t n v (n+1)) atTop (𝓝 (Φ t v)) := by
  let s := a
  let d (n k : ℕ) := pilotMeshDate s t n k
  let δ (n : ℕ) := pilotMeshWidth s t n
  have hContinuous := QG.Scalar.Laboratory.NativePilotStrong.switchTrace_continuousOn trace
  have hCont := hContinuous.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hCont.norm
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hBound (r : ℝ) (hr : r ∈ Icc s t) : ‖F r‖ ≤ M :=
    (hM₀ ⟨r, hr, rfl⟩).trans (le_max_right _ _)
  have hWidth : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let K := (‖v‖ * (1 + 2*M^2/c.hbar) / c.hbar) * (t-s)
  have hQuantum : 0 ≤ c.hbar := c.quantum.le
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)
  let ε := η/(K+1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨r, hr, hu⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hCont)) ε hε
  filter_upwards [(hWidth.eventually_lt_const hr).and (hWidth.eventually_lt_const hε)] with n hn
  have hOsc (k : ℕ) (hk : k < n+1) (u : ℝ) (h : u ∈ Icc (d n k) (d n (k+1))) :
      ‖F u - F (d n k)‖ ≤ ε := by
    have hD := pilotMeshDate_mem ht.1 n k hk.le
    have hE := pilotMeshDate_mem ht.1 n (k+1) hk
    have hNear : dist u (d n k) < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
      exact (sub_le_sub_right h.2 _).trans_lt ((pilotMeshDate_step s t n k).trans_lt hn.1)
    exact (by simpa only [dist_eq_norm] using hu u ⟨hD.1.trans h.1, h.2.trans hE.2⟩ (d n k) hD hNear :
      ‖F u - F (d n k)‖ < ε).le
  have hEst := apparatus_mesh_error evolved hFree ht hM n B v (hFreeze n) hBound hOsc (n+1) le_rfl
  rw [pilotMeshDate_last] at hEst
  rw [dist_comm, dist_eq_norm]
  refine hEst.trans_lt ?_
  calc
    _ ≤ (‖v‖ * (ε + 2*M^2*ε/c.hbar)/c.hbar) * (t-s) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht.1)
      apply (div_le_div_iff_of_pos_right c.quantum).2
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply add_le_add_right
      apply (div_le_div_iff_of_pos_right c.quantum).2
      exact mul_le_mul_of_nonneg_left hn.2.le (by positivity)
    _ = K * ε := by dsimp only [K]; ring
    _ < η := by
      dsimp only [ε]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < K+1)).2
      nlinarith

end QG.Scalar.Measurements.Stations
