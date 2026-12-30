import QG.Scalar.Geometry.Flow.CutStability

/-! Completeness of the screened amplitudes in the weighted coordinate scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

theorem xWeight_sub (m : ℕ) (u v : Amp) :
    xWeight m (u - v) = xWeight m u - xWeight m v := by
  funext k
  simp only [xWeight, weightedAmp, Pi.sub_apply, smul_sub]

theorem amplitude_norm_of_order {m : ℕ} {v : Amp} (hv : X m v) :
    Amplitude v ∧ normAmp v ≤ xNorm m v := by
  have h := lower_X (n := 0) (Nat.zero_le m) hv
  have hz : xWeight 0 v = v := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, xNorm, hz] using h

private theorem xWeight_unweight (m : ℕ) (v : Amp) :
    xWeight m (weightedAmp v (fun k => (bracket k ^ m)⁻¹)) = v := by
  funext k
  have hb : 0 < bracket k := by unfold bracket; positivity
  change bracket k ^ m • ((bracket k ^ m)⁻¹ • v k) = v k
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_smul]

private theorem coordinates_eq_of_xWeight_eq {m n : ℕ} {u v : Amp}
    (h : xWeight m u = xWeight n v) : coordinates m u = coordinates n v := by
  funext i
  have he : (fun k => xWeight m u k i) = fun k => xWeight n v k i := by rw [h]
  unfold coordinates
  rw [he]

/-- The screened phase subspace is the range of the coordinates at any order. -/
theorem coordinates_mem_freeSpace_of_order {m : ℕ} {y : Amp} (hy : X m y) :
    coordinates m y ∈ freeSpace := by
  let z := weightedAmp (xWeight m y) (fun k => (bracket k ^ 2)⁻¹)
  have hz : xWeight 2 z = xWeight m y := xWeight_unweight 2 _
  have hzX : X 2 z := by
    rw [X, hz]
    exact hy
  exact coordinates_eq_of_xWeight_eq hz ▸ coordinates_mem_freeSpace hzX

theorem freeSpace_realize_order (m : ℕ) {p : Phase} (hp : p ∈ freeSpace) :
    ∃ y : Amp, X m y ∧ coordinates m y = p := by
  obtain ⟨z, hz, hzp⟩ := freeSpace_realize hp
  let y := weightedAmp (xWeight 2 z) (fun k => (bracket k ^ m)⁻¹)
  have hy : xWeight m y = xWeight 2 z := xWeight_unweight m _
  refine ⟨y, ?_, (coordinates_eq_of_xWeight_eq hy).trans hzp⟩
  rw [X, hy]
  exact hz

theorem xNorm_sub_tendsto_of_coordinates {ι : Type} {l : Filter ι} {m : ℕ}
    {u : ι → Amp} {v : Amp} (hv : X m v) (hu : ∀ᶠ n in l, X m (u n))
    (h : Tendsto (fun n => coordinates m (u n)) l (𝓝 (coordinates m v))) :
    Tendsto (fun n => xNorm m (u n - v)) l (𝓝 0) := by
  let C := Real.sqrt (Fintype.card Component)
  have hupper : Tendsto (fun n => C * ‖coordinates m (u n) - coordinates m v‖) l (𝓝 0) := by
    simpa only [dist_eq_norm, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp h).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n => xNorm_nonneg _ _) ?_
  filter_upwards [hu] with n hn
  exact (xNorm_le_coordinates (x_sub hn hv)).trans_eq (by rw [coordinates_sub hn hv])

/-- Weighted coordinate convergence yields convergence of the corresponding
weighted amplitudes in physical L². -/
theorem L2Limit_weighted_of_coordinates {ι : Type} {l : Filter ι} {m : ℕ}
    {u : ι → Amp} {v : Amp} (hv : X m v) (hu : ∀ᶠ n in l, X m (u n))
    (h : Tendsto (fun n => coordinates m (u n)) l (𝓝 (coordinates m v))) :
    L2Limit l (fun n => xWeight m (u n)) (xWeight m v) := by
  refine ⟨hv, hu, ?_⟩
  simpa only [← xWeight_sub, xNorm] using xNorm_sub_tendsto_of_coordinates hv hu h

theorem ampLp_tendsto_of_coordinates {ι : Type} {l : Filter ι} {m : ℕ}
    {u : ι → Amp} {v : Amp} (hv : X m v) (hu : ∀ n, X m (u n))
    (h : Tendsto (fun n => coordinates m (u n)) l (𝓝 (coordinates m v))) :
    Tendsto (fun n => ampLp (u n)) l (𝓝 (ampLp v)) := by
  apply (ampLp_tendsto (fun n => (amplitude_norm_of_order (hu n)).1)
    (amplitude_norm_of_order hv).1).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (xNorm_sub_tendsto_of_coordinates hv (Eventually.of_forall hu) h)
    (fun _ => Real.sqrt_nonneg _) (fun n => (amplitude_norm_of_order (x_sub (hu n) hv)).2)

/-- Two physical representatives of the limit agree almost everywhere,
even when their convergence was established at different orders. -/
theorem ae_of_ampLp_eq {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (h : ampLp u = ampLp v) : u =ᵐ[volume] v :=
  (frameRep_ampLp hu).symm.trans (h ▸ frameRep_ampLp hv)

/-- A sequence that is uniformly Cauchy at every weighted order has one
smooth amplitude representative of all its coordinate limits. -/
theorem smooth_limit_of_coordinate_cauchy {ι : Type} {S : Set ι} {u : ℕ → ι → Amp}
    (hu : ∀ n t, t ∈ S → SmoothEnergy (u n t))
    (hc : ∀ m, UniformCauchySeqOn (fun n t => coordinates m (u n t)) atTop S) :
    ∃ f : ι → Amp, (∀ t ∈ S, SmoothEnergy (f t)) ∧
      ∀ m, TendstoUniformlyOn (fun n t => coordinates m (u n t)) (fun t => coordinates m (f t)) atTop S := by
  classical
  have hpoint (m : ℕ) (t : ι) :
      ∃ p : Phase, t ∈ S → Tendsto (fun n => coordinates m (u n t)) atTop (𝓝 p) := by
    by_cases ht : t ∈ S
    · have hC : CauchySeq (fun n => coordinates m (u n t)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hc m) ε hε
        exact ⟨N, fun n hn k hk => hN n hn k hk t ht⟩
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hC
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose p hp using hpoint
  have hreal (m : ℕ) (t : ι) : ∃ v : Amp, t ∈ S → X m v ∧ coordinates m v = p m t := by
    by_cases ht : t ∈ S
    · have hm := freeSpace_closed.mem_of_tendsto (hp m t ht)
        (Eventually.of_forall fun n => coordinates_mem_freeSpace_of_order (hu n t ht m))
      obtain ⟨v, hv, hpv⟩ := freeSpace_realize_order m hm
      exact ⟨v, fun _ => ⟨hv, hpv⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose v hv using hreal
  have hphys (m : ℕ) (t : ι) (ht : t ∈ S) :
      Tendsto (fun n => ampLp (u n t)) atTop (𝓝 (ampLp (v m t))) := by
    apply ampLp_tendsto_of_coordinates (hv m t ht).1 (fun n => hu n t ht m)
    rw [(hv m t ht).2]
    exact hp m t ht
  have hae (m : ℕ) (t : ι) (ht : t ∈ S) : v m t =ᵐ[volume] v 2 t :=
    ae_of_ampLp_eq (amplitude_norm_of_order (hv m t ht).1).1
      (amplitude_norm_of_order (hv 2 t ht).1).1 (tendsto_nhds_unique (hphys m t ht) (hphys 2 t ht))
  have hX (t : ι) (ht : t ∈ S) (m : ℕ) : X m (v 2 t) := x_of_ae (hv m t ht).1 (hae m t ht)
  refine ⟨v 2, hX, fun m => (hc m).tendstoUniformlyOn_of_tendsto ?_⟩
  intro t ht
  rw [← SmallBranch.coordinates_congr (hv m t ht).1 (hX t ht m) (hae m t ht), (hv m t ht).2]
  exact hp m t ht

end QG.Scalar.Geometry.Dirichlet
