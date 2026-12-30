import QG.Scalar.Scattering.Clustering.ClusterActiveVector
import QG.Scalar.Scattering.Clustering.ClusterPowerDense
import QG.Scalar.Scattering.Clustering.ClusterCoherentProduct

/-! Uniform spin-slot decay implies norm decay of the active vector defect. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private clusterCoherent_amplitude_sum from QG.Scalar.Scattering.Clustering.ClusterCoherentProduct

variable {c : Constants} {x : Realized c}

/-- A norm-bounded test sequence may follow the active defect itself. Summing
the slot limits for that sequence proves norm decay of the defect. -/
theorem clusterActive_decay
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {k : ℕ} (f : Fin k → Amp) (hf : ∀ i, Amplitude (f i))
    {R : ℝ} (hR : 0 ≤ R) (hSupp : ∀ i q, R < ‖q‖ → f i q = 0)
    (y : ℕ → Fin k → Four) (L : Amp → ℕ → ℕ → x.H.E)
    (hL : ∀ u, Amplitude u → (∀ q : Space3, R < ‖q‖ → u q = 0) →
      ∀ r s v, ⟪v, L u r s⟫_ℂ =
        lifted p (prescribedBlock A c true) r s 0 (orderedCount S r (S.expVec u)) v)
    (hslot : ∀ (a d : ℕ) (i : Spins (2+a)) (j : Spins (2+d)) (b : Spins 0)
        (v : ℕ → x.H.E), (∀ m, ‖v m‖ ≤ 1) →
      let D := ((2+a : ℕ) : ℝ) * (c.hbar * R)
      let g (m : ℕ) (h : Fin k) := translateAmp (y m h) (f h)
      let U (u : Amp) := orderedCount S (2+a) (S.expVec u)
      let I (m : ℕ) (u : x.H.E) := ∫ z, clusterSlotTest x D j b
        (fun z => prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
          spectator x u z.1 b z.2.1 i) (v m) z
        ∂((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d)))
      Tendsto (fun m => I m (U (∑ h, g m h)) - ∑ h, I m (U (g m h))) atTop (𝓝 0))
    (r s : ℕ) :
    let g (m : ℕ) (i : Fin k) := translateAmp (y m i) (f i)
    Tendsto (fun m => L (∑ i, g m i) r s - ∑ i, L (g m i) r s) atTop (𝓝 0) := by
  let g (m : ℕ) (i : Fin k) := translateAmp (y m i) (f i)
  have hG (m : ℕ) (i : Fin k) : Amplitude (g m i) := translate_valid (y m i) (hf i)
  have hSum (m : ℕ) : Amplitude (∑ i, g m i) :=
    clusterCoherent_amplitude_sum (hG m) Finset.univ
  have hGSupp (m : ℕ) (i : Fin k) (q : Space3) (hq : R < ‖q‖) : g m i q = 0 := by
    funext j
    simp only [g, translateAmp, hSupp i q hq, Pi.zero_apply, mul_zero]
  have hSumSupp (m : ℕ) (q : Space3) (hq : R < ‖q‖) : (∑ i, g m i) q = 0 := by
    simp only [Finset.sum_apply, hGSupp _ _ _ hq, Finset.sum_const_zero]
  change Tendsto (fun m => L (∑ i, g m i) r s - ∑ i, L (g m i) r s) atTop (𝓝 0)
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hrs.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs.2
    let W (m : ℕ) := L (∑ h, g m h) (2+a) (2+d) - ∑ h, L (g m h) (2+a) (2+d)
    let v (m : ℕ) : x.H.E := (‖W m‖⁻¹ : ℂ) • W m
    have hv (m : ℕ) : ‖v m‖ ≤ 1 := by
      by_cases hm : W m = 0
      · simp [v, hm]
      · exact (norm_smul_inv_norm (𝕜 := ℂ) hm).le
    have hPair (m : ℕ) : ⟪v m, W m⟫_ℂ = (‖W m‖ : ℂ) := by
      by_cases hm : W m = 0
      · simp [v, hm]
      · have hn : (‖W m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hm)
        simp only [v, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, pow_two]
        change (‖W m‖ : ℂ)⁻¹ * ((‖W m‖ : ℂ) * (‖W m‖ : ℂ)) = (‖W m‖ : ℂ)
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

    let D := ((2+a : ℕ) : ℝ) * (c.hbar * R)
    have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg c.quantum.le hR)
    let I (m : ℕ) (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d)) (u : Amp) :=
      ∫ z, clusterSlotTest x D j b
        (fun z => prescribedBlock A c true (2+a) (2+d) z.2.1 z.2.2 i j *
          spectator x (orderedCount S (2+a) (S.expVec u)) z.1 b z.2.1 i) (v m) z
        ∂((volume : Measure (Shell 0)).prod (p.measure (2+a) (2+d)))
    let Δ (m : ℕ) (b : Spins 0) (i : Spins (2+a)) (j : Spins (2+d)) :=
      I m b i j (∑ h, g m h) - ∑ h, I m b i j (g m h)
    have hLimit (b i j) : Tendsto (fun m => Δ m b i j) atTop (𝓝 0) :=
      hslot a d i j b v hv
    have hSumLimit : Tendsto (fun m => ∑ b, ∑ i, ∑ j, Δ m b i j) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun b _ => tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ => hLimit b i j)
    have hEntry (m : ℕ) (u : Amp) (hu : Amplitude u)
        (hSuppU : ∀ q : Space3, R < ‖q‖ → u q = 0) :
        ⟪v m, L u (2+a) (2+d)⟫_ℂ = ∑ b, ∑ i, ∑ j, I m b i j u :=
      (hL u hu hSuppU (2+a) (2+d) (v m)).trans
        (clusterActive_entry p A hA hS hrows hD (orderedCount S (2+a) (S.expVec u))
          (clusterPower_boundedEnergy S hF hu hSuppU) a d (v m))
    have hPairSum (m : ℕ) : ⟪v m, W m⟫_ℂ = ∑ b, ∑ i, ∑ j, Δ m b i j := by
      simp only [W, inner_sub_right, inner_sum, hEntry m _ (hSum m) (hSumSupp m),
        hEntry m _ (hG m _) (hGSupp m _), Δ, Finset.sum_sub_distrib]
      congr 1
      calc
        ∑ h, ∑ b, ∑ i, ∑ j, I m b i j (g m h) =
            ∑ b, ∑ h, ∑ i, ∑ j, I m b i j (g m h) := Finset.sum_comm
        _ = ∑ b, ∑ i, ∑ h, ∑ j, I m b i j (g m h) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b, ∑ i, ∑ j, ∑ h, I m b i j (g m h) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hInnerLimit : Tendsto (fun m => ⟪v m, W m⟫_ℂ) atTop (𝓝 0) :=
      hSumLimit.congr fun m => (hPairSum m).symm
    have hNorm (m : ℕ) : ‖⟪v m, W m⟫_ℂ‖ = ‖W m‖ := by
      rw [hPair, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hNorm, norm_zero] using hInnerLimit.norm
  · have hZero (u : Amp) (hu : Amplitude u)
        (hSuppU : ∀ q : Space3, R < ‖q‖ → u q = 0) : L u r s = 0 := by
      apply ext_inner_left ℂ
      intro v
      simp only [hL u hu hSuppU r s v, lifted, ite_eq_right hrs, inner_zero_right]
    have hZeroDefect (m : ℕ) : L (∑ i, g m i) r s - ∑ i, L (g m i) r s = 0 := by
      simp only [hZero _ (hSum m) (hSumSupp m), hZero _ (hG m _) (hGSupp m _),
        Finset.sum_const_zero, sub_self]
    simpa only [hZeroDefect] using (tendsto_const_nhds (x := (0 : x.H.E)) (f := atTop))

end QG.Scalar.Scattering
