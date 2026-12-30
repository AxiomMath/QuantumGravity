import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Spectral.Transport

/-! The centered single-particle limit gives the physical compact charge tests. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

theorem poleCorrelation_of_single_limit {c : Constants} {x : Realized c}
    (p : Packets x) (w : Field x)
    (h : ∀ f : Slice, ∃ u : ℝ → x.H.E,
      (∀ L, 0 < L → Graph (w.Φ (dilate L (amplitude c.hbar (0,f)))).operator x.o (u L)) ∧
      Tendsto (fun L => ‖x.energyMap (u L - ⟪x.o,u L⟫_ℂ • x.o) -
        (-Complex.I) • p.single (dilate L (amplitude c.hbar (0,f)))‖) atTop (𝓝 0)) :
    PoleCorrelation w := by
  intro f g χ hχ hc
  choose u hGraph hLimit using h
  let center (s : Slice) (L : ℝ) := u s L - ⟪x.o, u s L⟫_ℂ • x.o
  let v (s : Slice) (L : ℝ) := c.hbar • center s L
  refine ⟨v, fun s L hL => ⟨u s L, hGraph s L hL, rfl⟩, ?_⟩
  let ψ (L : ℝ) (q : Four) := χ ((L/c.hbar) • q)
  let T (L : ℝ) := x.F.charge.bounded (ψ L)
  obtain ⟨C, hC⟩ := hχ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hχBound (q : Four) : ‖χ q‖ ≤ C := hC (Set.mem_range_self q)
  have hψ (L : ℝ) : IsBoundedBorel (ψ L) :=
    ⟨hχ.measurable.comp (measurable_const_smul (L/c.hbar)), C, fun q => hχBound _⟩
  have hOp (L : ℝ) (z : x.H.E) : ‖T L z‖ ≤ C * ‖z‖ :=
    (T L).le_of_opNorm_le (Recognition.boundedNorm _ (hψ L)
      ((norm_nonneg _).trans (hχBound 0)) fun q => hχBound _) z
  let a : ℂ := -Complex.I * c.hbar
  let amp (s : Slice) := amplitude c.hbar (0,s)
  let ref (s : Slice) (L : ℝ) := a • p.single (dilate L (amp s))
  let observed (s : Slice) (L : ℝ) := x.energyMap (v s L)
  let error (s : Slice) (L : ℝ) := ‖observed s L - ref s L‖
  have hError (s : Slice) : Tendsto (error s) atTop (𝓝 0) := by
    have hScaled := (hLimit s).const_mul c.hbar
    rw [mul_zero] at hScaled
    refine hScaled.congr fun L => ?_
    have hDiff : observed s L - ref s L = (c.hbar : ℂ) •
        (x.energyMap (center s L) - (-Complex.I) • p.single (dilate L (amp s))) := by
      simp only [observed, v, ref, a, ← Complex.coe_smul, map_smul, smul_sub, smul_smul, mul_comm]
    change _ = ‖observed s L - ref s L‖
    rw [hDiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  let B (s : Slice) := ‖a • p.single (amp s)‖
  have hRefNorm (s : Slice) (L : ℝ) (hL : 0 < L) : ‖ref s L‖ = B s := by
    have hs : Amplitude (amp s) := Boson.amplitude_valid c.quantum _
    have hLs := Boson.dilate_valid hL hs
    have hSq : ‖p.single (dilate L (amp s))‖ ^ 2 = ‖p.single (amp s)‖ ^ 2 := by
      have hInner := (single_inner p hLs hLs).trans
        ((Boson.dilate_pair hL (amp s) (amp s)).trans (single_inner p hs hs).symm)
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (p.single (dilate L (amp s))),
        ← inner_self_eq_norm_sq (𝕜 := ℂ) (p.single (amp s)), hInner]
    simp only [ref, B, norm_smul, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq]
  have hTransport (L : ℝ) : ⟪v f L, x.C.charge.bounded (ψ L) (v g L)⟫_ℂ =
      ⟪observed f L, T L (observed g L)⟫_ℂ := by
    rw [← x.energyMap.inner_map_map, QG.Spectral.transportBounded x.Q.charges (hψ L)]
  let limit : ℂ := (c.hbar/2 : ℝ) * ∫ k, χ (nullVec k) *
    (∑ i, conj (fourierSlice f k i) * fourierSlice g k i) / ‖k‖
  have hExact (L : ℝ) (hL : 0 < L) : ⟪ref f L, T L (ref g L)⟫_ℂ = limit :=
    pole_single_test p f g χ hχ hc hL
  change Tendsto (fun L => ⟪v f L, x.C.charge.bounded (ψ L) (v g L)⟫_ℂ) atTop (𝓝 limit)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hMajorant : Tendsto (fun L =>
      error f L * (C * (B g + 1)) + (B f * C) * error g L) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hError f).mul_const (C * (B g + 1))).add ((hError g).const_mul (B f * C))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMajorant
  filter_upwards [eventually_gt_atTop (0 : ℝ), (hError g).eventually_lt_const zero_lt_one] with L hL hg
  have hInput : ‖observed g L‖ ≤ B g + 1 := calc
    _ ≤ error g L + ‖ref g L‖ := norm_le_norm_sub_add _ _
    _ ≤ B g + 1 := by rw [hRefNorm g L hL]; linarith
  rw [hTransport L, ← hExact L hL]
  have hSplit : ⟪observed f L, T L (observed g L)⟫_ℂ - ⟪ref f L, T L (ref g L)⟫_ℂ =
      ⟪observed f L - ref f L, T L (observed g L)⟫_ℂ +
        ⟪ref f L, T L (observed g L - ref g L)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    abel
  rw [hSplit]
  calc
    _ ≤ ‖⟪observed f L - ref f L, T L (observed g L)⟫_ℂ‖ +
        ‖⟪ref f L, T L (observed g L - ref g L)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ error f L * ‖T L (observed g L)‖ +
        ‖ref f L‖ * ‖T L (observed g L - ref g L)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ error f L * (C * (B g + 1)) + (B f * C) * error g L := by
      rw [hRefNorm f L hL, mul_assoc (B f) C]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hOp L _) (norm_nonneg _))
      exact (hOp L _).trans (mul_le_mul_of_nonneg_left hInput ((norm_nonneg _).trans (hχBound 0)))

end QG.Scalar.Scattering
