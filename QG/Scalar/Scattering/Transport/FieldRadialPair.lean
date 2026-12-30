import QG.Scalar.Scattering.Transport.FieldProfileKernel
import QG.Scalar.Scattering.Transport.FieldRadialOutput

/-! Joint decay for two free-dated radial outputs under a bounded charge test. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private dated_free_add from QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
open private reserve_pair_bound reserve_read_bound reserve_sector_coord_le
  from QG.Scalar.Scattering.Reserves.ReserveProjectionDecay

private theorem field_charge_free_commute {c : Constants} (x : Realized c)
    {A : Four → ℂ} (hA : IsBoundedBorel A) (s : ℝ) (w : x.H.E) :
    x.F.charge.bounded A (x.F.free s w) = x.F.free s (x.F.charge.bounded A w) := by
  rw [← Spectral.translations_time x.F s w,
    ← Spectral.translations_time x.F s (x.F.charge.bounded A w)]
  simp only [Spectral.translations_spectral]
  rw [boundedMul _ hA (charBB _ _), boundedMul _ (charBB _ _) hA, mul_comm]

private theorem profile_kernel_pair_bound {c : Constants} {x : Realized c} {ϑ : Cutoff}
    {M N : UpperMesh} {j k n : ℕ} {p : Profile c M ϑ j} {q : Profile c N ϑ k}
    {shapesP shapesQ : Space3 → Set (Shell (2+n))} {w z : x.H.E}
    (hw : tensorRange x q shapesQ w) (hz : tensorRange x p shapesP z)
    {A : Four → ℂ} (hA : IsBoundedBorel A) (s : ℝ) :
    ‖⟪x.F.free s (x.F.charge.bounded A w), z⟫_ℂ‖ ≤
      (∑ _ : Spins (2+n), ‖x.F.charge.bounded (fun P => fieldProfileKernel p q A s P.2) w‖) *
        ‖z‖ := by
  refine (reserve_pair_bound x p hz (x.F.free s (x.F.charge.bounded A w))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  refine Finset.sum_le_sum fun i _ => ?_
  let v := x.F.charge.bounded (fun P => fieldProfileKernel p q A s P.2) w
  let f := occupationFockRestLp c ϑ x.F n i v
  have hread := fieldProfileKernel_read p q hA s hw i
  have hI := integral_congr_ae (hread.mono fun _ h => congrArg (fun b : ℂ => ‖b‖ ^ 2) h)
  rw [hI]
  have hSq := (reserve_read_bound q f).2
  exact ((Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (norm_nonneg f))).trans
    (reserve_sector_coord_le x ϑ n v i)

/-- Two opposite radial outputs have a vanishing joint pairing against every
bounded Borel test of the realized four-momentum. -/
theorem RadialOutput.pair {c : Constants} {x : Realized c} {ϑ : Cutoff}
    {u v : ℝ → x.H.E} (hu : RadialOutput x ϑ u) (hv : RadialOutput x ϑ v)
    {A : Four → ℂ} (hA : IsBoundedBorel A) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, x.F.charge.bounded A (u t.1)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨N, k, n, q, shapesQ, w, hw, hRangeW, hWaveU⟩ := hu
  obtain ⟨M, j, m, p, shapesP, z, hz, hRangeZ, hWaveV⟩ := hv
  have hPair (t : ℝ × ℝ) :
      ‖⟪v t.2, x.F.charge.bounded A (u t.1)⟫_ℂ‖ =
        ‖⟪x.F.free (t.2 - t.1) (x.F.charge.bounded A (w t.1)), z t.2⟫_ℂ‖ := by
    rw [norm_inner_symm (𝕜 := ℂ) (v t.2), hWaveU, hWaveV, field_charge_free_commute x hA,
      field_free_inner x, dated_free_add, sub_eq_add_neg]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [hPair]
  by_cases hnm : n = m
  · subst m
    obtain ⟨C, _, hC⟩ := hz.bounded
    have hdateTop : Tendsto (fun t : ℝ × ℝ => t.2 - t.1) (atBot ×ˢ atTop) atTop := by
      refine tendsto_atTop.mpr fun R => ?_
      filter_upwards [tendsto_fst.eventually_le_atBot (0 : ℝ),
        tendsto_snd.eventually_ge_atTop R] with t h₁ h₂
      linarith
    have hdate := hdateTop.mono_right atTop_le_cocompact
    let g (t : ℝ × ℝ) := fieldProfileKernel p q A (t.2 - t.1)
    let f (t : ℝ × ℝ) := x.F.charge.bounded (fun P => g t P.2) (w t.1)
    obtain ⟨hg, ⟨B, hB⟩, hl⟩ := fieldProfileKernel_limits p q hA
    have hlim : Tendsto (fun t => ‖f t‖) (atBot ×ˢ atTop) (𝓝 0) :=
      hw.vanish Prod.fst g (fun t => hg (t.2 - t.1))
        ⟨B, fun t P => hB (t.2 - t.1) P⟩ (fun P => (hl P).comp hdate)
    have hmajor : Tendsto (fun t => (∑ _ : Spins (2+n), ‖f t‖) * C)
        (atBot ×ˢ atTop) (𝓝 0) := by
      simpa only [Finset.sum_const_zero, zero_mul] using
        (tendsto_finsetSum (s := (Finset.univ : Finset (Spins (2+n))))
          (fun _ _ => hlim)).mul (tendsto_const_nhds (x := C))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hmajor
    exact (profile_kernel_pair_bound (hRangeW t.1) (hRangeZ t.2) hA (t.2 - t.1)).trans
      (mul_le_mul_of_nonneg_left (hC t.2) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · refine tendsto_const_nhds.congr fun t => ?_
    rw [field_free_other_count (x := x) (fun h => hnm (Nat.add_left_cancel h))
      (hRangeW t.1).1 (hRangeZ t.2).1 hA, norm_zero]

end QG.Scalar.Scattering
