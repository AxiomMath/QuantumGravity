import QG.Scalar.Measurements.Survey.Apparatus.PilotMeshLocal
import QG.Canonical.StationPower

/-! Uniform meshes converge to the same physical arm and preserve its stops. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Canonical.Stations

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

def pilotMeshWidth (s t : ℝ) (n : ℕ) : ℝ := (t-s) / ((n : ℝ) + 1)

def pilotMeshDate (s t : ℝ) (n k : ℕ) : ℝ := s + (k : ℝ) * pilotMeshWidth s t n

@[simp] theorem pilotMeshDate_zero (s t : ℝ) (n : ℕ) : pilotMeshDate s t n 0 = s := by
  simp [pilotMeshDate]

@[simp] theorem pilotMeshDate_last (s t : ℝ) (n : ℕ) : pilotMeshDate s t n (n+1) = t := by
  unfold pilotMeshDate pilotMeshWidth
  push_cast
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

theorem pilotMeshDate_step (s t : ℝ) (n k : ℕ) :
    pilotMeshDate s t n (k+1) - pilotMeshDate s t n k = pilotMeshWidth s t n := by
  simp only [pilotMeshDate, Nat.cast_add, Nat.cast_one]
  ring

theorem pilotMeshDate_mono {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    Monotone (pilotMeshDate s t n) := by
  intro k l hkl
  unfold pilotMeshDate
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl)
    (div_nonneg (sub_nonneg.mpr hst) (show 0 ≤ (n : ℝ) + 1 by positivity))) _

theorem pilotMeshDate_mem {s t : ℝ} (hst : s ≤ t) (n k : ℕ) (hk : k ≤ n+1) :
    pilotMeshDate s t n k ∈ Icc s t := by
  refine ⟨?_, ?_⟩
  · simpa only [pilotMeshDate_zero] using pilotMeshDate_mono hst n (Nat.zero_le k)
  · simpa only [pilotMeshDate_last] using pilotMeshDate_mono hst n hk

def pilotMeshColumn (B : ℕ → ℕ → Spectrum x.H) (s t : ℝ) (n : ℕ) (v : x.H.E) :
    ℕ → x.H.E
  | 0 => v
  | k+1 => QG.Oscillator.waitUnitary c.hbar (B n k) (pilotMeshWidth s t n)
      (pilotMeshColumn B s t n v k)

theorem pilotMeshColumn_norm (B : ℕ → ℕ → Spectrum x.H) (s t : ℝ) (n : ℕ)
    (v : x.H.E) (k : ℕ) : ‖pilotMeshColumn B s t n v k‖ = ‖v‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pilotMeshColumn, LinearIsometryEquiv.norm_map, ih]

/-- Telescope single-step comparison errors using the actual unitary of
each frozen perturbation. This compares the original flight at every mesh date. -/
theorem pilotArm_mesh_error (a : Arm w L) (j : Fin a.P) {t M ε : ℝ}
    (ht : t ∈ Icc (L*a.start) (L*a.stop)) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (n : ℕ) (B : ℕ → ℕ → Spectrum x.H) (v : x.H.E)
    (hFreeze : ∀ k < n+1, PilotFrozenDuhamel (a.H j (pilotMeshDate (L*a.start) t n k)) (B n k))
    (hBound : ∀ r ∈ Icc (L*a.start) t, ‖a.H j r‖ ≤ M)
    (hOsc : ∀ k < n+1, ∀ r ∈ Icc (pilotMeshDate (L*a.start) t n k)
      (pilotMeshDate (L*a.start) t n (k+1)), ‖a.H j r - a.H j (pilotMeshDate (L*a.start) t n k)‖ ≤ ε) :
    ∀ k ≤ n+1,
      ‖a.U j (pilotMeshDate (L*a.start) t n k) v - pilotMeshColumn B (L*a.start) t n v k‖ ≤
        (‖v‖ * (ε + 2*M^2*pilotMeshWidth (L*a.start) t n/c.hbar) / c.hbar) *
          (pilotMeshDate (L*a.start) t n k - L*a.start) := by
  let s := L*a.start
  let d := pilotMeshDate s t n
  let δ := pilotMeshWidth s t n
  let C := ‖v‖ * (ε+2*M^2*δ/c.hbar)/c.hbar
  have hd (k : ℕ) (hk : k ≤ n+1) : d k ∈ Icc s t := pilotMeshDate_mem ht.1 n k hk
  change ∀ k ≤ n+1, ‖a.U j (d k) v - pilotMeshColumn B s t n v k‖ ≤ C * (d k-s)
  intro k
  induction k with
  | zero =>
      intro _
      have hStart : s ∈ Icc s (L*a.stop) := ⟨le_rfl, ht.1.trans ht.2⟩
      have hA := (a.flight j s hStart v).2
      change x.wait (s-s) (a.U j s v) = v + _ • (∫ r in s..s, _) at hA
      rw [sub_self, pilotWait_zero, intervalIntegral.integral_same, smul_zero, add_zero] at hA
      change ‖a.U j (pilotMeshDate s t n 0) v - v‖ ≤ C * (pilotMeshDate s t n 0-s)
      rw [pilotMeshDate_zero, hA, sub_self, norm_zero, sub_self, mul_zero]
  | succ k ih =>
      intro hk
      let W := QG.Oscillator.waitUnitary c.hbar (B n k) δ
      have hk' : k < n+1 := hk
      have hds : d k ∈ Icc s (L*a.stop) := ⟨(hd k hk'.le).1, (hd k hk'.le).2.trans ht.2⟩
      have hdt : d (k+1) ∈ Icc s (L*a.stop) := ⟨(hd (k+1) hk).1, (hd (k+1) hk).2.trans ht.2⟩
      have hOrder : d k ≤ d (k+1) := pilotMeshDate_mono ht.1 n (Nat.le_succ k)
      have heq : d (k+1)-d k = δ := pilotMeshDate_step s t n k
      have hErr := pilotArm_frozen_error a j hds hdt hOrder heq.le hM hε
        (fun r hr => hBound r ⟨(hd k hk'.le).1.trans hr.1, hr.2.trans (hd (k+1) hk).2⟩)
        (hOsc k hk') (hFreeze k hk') v
      dsimp only at hErr
      rw [heq] at hErr
      change ‖a.U j (d (k+1)) v - W (a.U j (d k) v)‖ ≤ C * δ at hErr
      change ‖a.U j (d (k+1)) v - W (pilotMeshColumn B s t n v k)‖ ≤ C * (d (k+1)-s)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (W (a.U j (d k) v)) _).trans ?_
      rw [← map_sub, W.norm_map]
      exact (add_le_add hErr (ih hk'.le)).trans_eq (by rw [← heq]; ring)

/-- Convergence of the honest frozen spectra on the original input,
with no form-domain hypothesis on that input. -/
theorem pilotArm_mesh_convergence (a : Arm w L) (j : Fin a.P) {t : ℝ}
    (trace : SwitchTrace (a.H j) (L*a.start) (L*a.stop))
    (ht : t ∈ Icc (L*a.start) (L*a.stop)) (B : ℕ → ℕ → Spectrum x.H)
    (hFreeze : ∀ n k, k < n+1 → PilotFrozenDuhamel (a.H j (pilotMeshDate (L*a.start) t n k)) (B n k))
    (v : x.H.E) :
    Tendsto (fun n : ℕ => pilotMeshColumn B (L*a.start) t n v (n+1)) atTop (𝓝 (a.U j t v)) := by
  let s := L*a.start
  let d (n k : ℕ) := pilotMeshDate s t n k
  let δ (n : ℕ) := pilotMeshWidth s t n
  have hContinuous : ContinuousOn (a.H j) (Icc s (L*a.stop)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' trace.finite Set.left_mem_uIcc
    rw [uIcc_of_le trace.ordered] at hc
    exact (hc.add (continuousOn_const (c := a.H j s))).congr fun r hr => by
      change a.H j r = (∫ u in s..r, deriv (a.H j) u) + a.H j s
      rw [← trace.primitive r hr, sub_add_cancel]
  have hCont := hContinuous.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hCont.norm
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hBound (r : ℝ) (hr : r ∈ Icc s t) : ‖a.H j r‖ ≤ M :=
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
      ‖a.H j u - a.H j (d n k)‖ ≤ ε := by
    have hD := pilotMeshDate_mem ht.1 n k hk.le
    have hE := pilotMeshDate_mem ht.1 n (k+1) hk
    have hNear : dist u (d n k) < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
      exact (sub_le_sub_right h.2 _).trans_lt ((pilotMeshDate_step s t n k).trans_lt hn.1)
    exact (by simpa only [dist_eq_norm] using hu u ⟨hD.1.trans h.1, h.2.trans hE.2⟩ (d n k) hD hNear :
      ‖a.H j u - a.H j (d n k)‖ < ε).le
  have hEst := pilotArm_mesh_error a j ht hM hε.le n B v (hFreeze n) hBound hOsc (n+1) le_rfl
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

end QG.Scalar.Laboratory.NativePilotAdmission
