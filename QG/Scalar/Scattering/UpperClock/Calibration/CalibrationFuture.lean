import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationWindowBounds
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Shell projections excluding the windows in the future of a colour stage. -/

noncomputable section
open Set Filter MeasureTheory QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical CellRegion
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion

def windowCut {c : Constants} (x : Realized c) (d : ℕ) : Op x.H :=
  shellSetProjection x _ (window_measurable c d) (window_perm c d)

theorem windowCut_projection {c : Constants} (x : Realized c) (d : ℕ) :
    CellFrame.IsProjection (windowCut x d) :=
  shellSetProjection_projection x _ _ _

theorem windowCut_wave {c : Constants} (x : Realized c) (d n : ℕ) (v : x.H.E) :
    x.F.wave n (windowCut x d v) =ᵐ[volume]
      fun k => if k ∈ window c d n then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

private def pastSet (c : Constants) (i m n : ℕ) : Set (Shell n) :=
  {k | ∀ d, Nat.sqrt d % 2 = i → m ≤ Nat.sqrt d → k ∉ window c d n}

private theorem pastSet_measurable (c : Constants) (i m n : ℕ) :
    MeasurableSet (pastSet c i m n) := by
  have he : pastSet c i m n =
      ⋂ d : ℕ, ⋂ (_ : d.sqrt % 2 = i), ⋂ (_ : m ≤ d.sqrt), (window c d n)ᶜ := by
    ext k
    simp only [pastSet, mem_ofPred_eq, mem_iInter, mem_compl_iff]
  rw [he]
  exact MeasurableSet.iInter fun d =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (window_measurable c d n).compl

private theorem pastSet_perm (c : Constants) (i m n : ℕ) (σ : Equiv.Perm (Fin n))
    (k : Shell n) : k ∘ σ ∈ pastSet c i m n ↔ k ∈ pastSet c i m n := by
  simp only [pastSet, mem_ofPred_eq, window_perm]

def past {c : Constants} (x : Realized c) (i m : ℕ) : Op x.H :=
  shellSetProjection x _ (pastSet_measurable c i m) (pastSet_perm c i m)

theorem past_projection {c : Constants} (x : Realized c) (i m : ℕ) :
    CellFrame.IsProjection (past x i m) :=
  shellSetProjection_projection x _ _ _

private theorem past_wave {c : Constants} (x : Realized c) (i m n : ℕ) (v : x.H.E) :
    x.F.wave n (past x i m v) =ᵐ[volume]
      fun k => if k ∈ pastSet c i m n then x.F.wave n v k else 0 :=
  shellSetProjection_wave x _ _ _ n v

theorem past_free {c : Constants} (x : Realized c) (i m : ℕ) (t : ℝ) :
    Commute (past x i m) (x.F.free t : Op x.H) := by
  apply QG.Scalar.Fields.bounded_commutes_of_events x.F.energy
  · intro E hE
    rw [x.F.totalEnergy _ hE]
    exact shellSetProjection_charge x _ _ _ (measurable_fst hE)
  · exact forwardBB c.hbar t

private theorem pastSet_of_earlier {c : Constants} {i m d n : ℕ} {k : Shell n}
    (h : Nat.sqrt d % 2 = i) (hm : Nat.sqrt d < m) (hk : k ∈ window c d n) :
    k ∈ pastSet c i m n := by
  intro e he hme hke
  exact Set.disjoint_left.mp (window_disjoint c (by omega) (h.trans he.symm) n) hk hke

theorem past_windowCut {c : Constants} (x : Realized c) (i m d : ℕ)
    (h : Nat.sqrt d % 2 = i) :
    past x i m * windowCut x d = if Nat.sqrt d < m then windowCut x d else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  by_cases hm : Nat.sqrt d < m
  · rw [ite_eq_left hm]
    change past x i m (windowCut x d v) = windowCut x d v
    apply wave_extensionality x.F
    intro n
    filter_upwards [past_wave x i m n (windowCut x d v), windowCut_wave x d n v] with k hp hw
    by_cases hk : k ∈ window c d n
    · simpa only [ite_eq_left (pastSet_of_earlier h hm hk)] using hp
    · simpa only [hw, ite_eq_right hk, ite_self] using hp
  · rw [ite_eq_right hm]
    change past x i m (windowCut x d v) = 0
    apply wave_extensionality x.F
    intro n
    have hzero : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa only [realizedSectors, zero_smul] using (realizedSectors x).wave_smul n 0 0
    filter_upwards [past_wave x i m n (windowCut x d v), windowCut_wave x d n v, hzero]
      with k hp hw hz
    by_cases hk : k ∈ pastSet c i m n
    · simpa only [ite_eq_left hk, hw, ite_eq_right (hk d h (le_of_not_gt hm)), hz, Pi.zero_apply]
        using hp
    · simpa only [ite_eq_right hk, hz, Pi.zero_apply] using hp

private theorem exists_past_threshold (b : ℝ) : ∃ m : ℕ, 2 ≤ m ∧ b < (2:ℝ)^(m*m-m) := by
  obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop b)).exists
  have hm := Nat.mul_le_mul_right (r+2) (show 2 ≤ r+2 by omega)
  exact ⟨r+2, by omega, hr.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩

private theorem past_eq_of_energy_threshold {c : Constants} (x : Realized c) (i : ℕ)
    {b : ℝ} {m n : ℕ} (hm : b < (2:ℝ)^(m*m-m)) (hn : m ≤ n)
    {v : x.H.E} (hv : boundedEnergy x b v) : past x i n v = v := by
  have hs (d : ℕ) (hd : n ≤ Nat.sqrt d) : m*m-m + Nat.sqrt d ≤ d := by
    have hmono : m*m-m ≤ d.sqrt*d.sqrt-d.sqrt := by
      simpa only [Nat.mul_sub_left_distrib, Nat.mul_one] using
        Nat.mul_le_mul (hn.trans hd) (Nat.sub_le_sub_right (hn.trans hd) 1)
    exact (Nat.add_le_add_right hmono _).trans (by
      rw [Nat.sub_add_cancel (Nat.le_mul_self d.sqrt)]
      exact Nat.sqrt_le d)
  apply wave_extensionality x.F
  intro s
  filter_upwards [past_wave x i n s v, (boundedEnergy_iff b v).mp hv s] with k hp hvk
  by_cases hk : k ∈ pastSet c i n s
  · simpa only [ite_eq_left hk] using hp
  · have hz : x.F.wave s v k = 0 := by
      by_contra hne
      apply hk
      intro d _ hd hw
      apply hne
      apply hvk (hm.trans_le ?_)
      have hpow : (2:ℝ)^(d.sqrt) * (2:ℝ)^(m*m-m) ≤ (2:ℝ)^d := by
        rw [← pow_add, Nat.add_comm]
        exact pow_le_pow_right₀ (by norm_num) (hs d hd)
      exact le_of_mul_le_mul_left (hpow.trans (window_entrance c hw)) (by positivity)
    simpa only [ite_eq_right hk, hz] using hp

theorem past_of_boundedEnergy {c : Constants} (x : Realized c) (i : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ m : ℕ, 2 ≤ m ∧ (2:ℝ)^(m*m-1) ≤ 8*(1+b)^4 ∧
      ∀ n ≥ m, ∀ v, boundedEnergy x b v → past x i n v = v := by
  have hex := exists_past_threshold b
  let m := Nat.find hex
  have hm : 2 ≤ m ∧ b < (2:ℝ)^(m*m-m) := Nat.find_spec hex
  refine ⟨m, hm.1, ?_, fun _ hn _ hv => past_eq_of_energy_threshold x i hm.2 hn hv⟩
  by_cases h₂ : m = 2
  · rw [h₂]
    norm_num
    exact one_le_pow₀ (by linarith)
  · let a := m-1
    have ha : 2 ≤ a := by dsimp [a]; omega
    have ha' : a < m := by dsimp [a]; omega
    have ham : m = a+1 := by dsimp [a]; omega
    have hsmall : (2:ℝ)^(a*a-a) ≤ b := le_of_not_gt fun h =>
      Nat.find_min hex ha' ⟨ha, h⟩
    have hexp : m*m-1 ≤ 4*(a*a-a) := by
      apply Nat.sub_le_iff_le_add.mpr
      have hmul := Nat.mul_le_mul_right a ha
      have hsub := Nat.sub_add_cancel (Nat.le_mul_self a)
      rw [ham]
      nlinarith
    calc
      _ ≤ (2:ℝ)^(4*(a*a-a)) := pow_le_pow_right₀ (by norm_num) hexp
      _ = ((2:ℝ)^(a*a-a))^4 := by rw [Nat.mul_comm 4, pow_mul]
      _ ≤ (1+b)^4 := pow_le_pow_left₀ (by positivity) (hsmall.trans (by linarith)) _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem past_tendsto {c : Constants} (x : Realized c) (i : ℕ) (v : x.H.E) :
    Tendsto (fun m => past x i m v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp (dense_collisionCore x v) (ε/2) (half_pos hε)
  obtain ⟨_, b, hwE, _⟩ := hw
  obtain ⟨m, _, hm⟩ := exists_past_threshold b
  filter_upwards [eventually_ge_atTop m] with n hn
  have hfix := past_eq_of_energy_threshold x i hm hn hwE
  have hdist : dist (past x i n v) (past x i n w) ≤ dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using
      (past x i n).le_of_opNorm_le (projection_norm_le_one (past_projection x i n)) (v-w)
  have ht := (dist_triangle (past x i n v) (past x i n w) v).trans
    (add_le_add hdist le_rfl)
  rw [hfix, dist_comm w v] at ht
  linarith

end QG.Scalar.Scattering.ParticleCalibration
