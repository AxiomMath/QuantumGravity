import QG.Scalar.Geometry.Dirichlet.StrongBounds
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Smooth small-signal evolution along each fixed canonical history. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

variable {c : Constants} {C : Chart c}

private theorem gradient_origin (e : Canonical.Evolution C) : e.grad 0 =ᵐ[volume] 0 := by
  have hzero : inBall e.radius 0 := ⟨x_zero 2, by simpa using e.positive.1⟩
  obtain ⟨hX, hbound, _⟩ := e.analytic 0 hzero
  rw [xNorm_zero, mul_zero] at hbound
  have hnorm : normAmp (e.grad 0) = 0 := by
    have ha := (amplitude_norm_of_X hX).2
    exact (ha.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hbound)).antisymm (Real.sqrt_nonneg _)
  exact norm_eq_zero_ae (amplitude_norm_of_X hX).1 hnorm

theorem zero_development (e : Canonical.Evolution C) {y : Amp}
    (hy : y =ᵐ[volume] 0) (T : ℝ) :
    solves e.radius e.grad y (fun _ => 0) T := by
  refine ⟨hy.symm, fun _ _ => ⟨⟨x_zero 2, by simpa using e.positive.1⟩, x_zero, ?_⟩⟩
  intro m
  have hz : xWeight m (vectorField (e.grad 0)) =ᵐ[volume] 0 := by
    filter_upwards [gradient_origin e] with k hk
    funext i
    simp [xWeight, weightedAmp, vectorField, hk]
  have ham : Amplitude (xWeight m (vectorField (e.grad 0))) := by
    refine ⟨fun i => (memLp_congr_ae (hz.fun_comp fun v => v i)).mpr ?_, ?_⟩
    · exact Boson.zero_amplitude.1 i
    · filter_upwards [hz] with k hk
      rw [hk]
      exact Boson.screen_zero k
  refine ⟨ham, Eventually.of_forall fun h => ?_, ?_⟩
  · simp only [sub_self, smul_zero, xWeight_zero]
    exact Boson.zero_amplitude
  · have hnorm : ∀ h : ℝ, normAmp (xWeight m (h⁻¹ • ((0 : Amp) - 0)) -
        xWeight m (vectorField (e.grad 0))) = 0 := by
      intro h
      simp only [sub_self, smul_zero, xWeight_zero, zero_sub]
      have hz' : -xWeight m (vectorField (e.grad 0)) =ᵐ[volume] 0 := by
        simpa only [neg_zero] using hz.neg
      rw [normAmp, Boson.realFrame_pair_congr hz' hz']
      exact Boson.normAmp_zero
    simpa only [hnorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 0))

private theorem regular_snoc (e : Canonical.Evolution C) {d : History} {a : Label × ℝ}
    (hd : Canonical.Regular e d) {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small)
    (hy : SmoothEnergy (Canonical.follow e d + energyData c a.1))
    (hsize : xNorm 6 (Canonical.follow e d + energyData c a.1) ≤ δ)
    (ht : |a.2| ≤ e.time / δ) :
    Canonical.Regular e (d ++ [a]) := by
  intro i
  have hi := i.isLt
  by_cases hp : (i : ℕ) < d.length
  · have he : Canonical.restart e (d ++ [a]) i = Canonical.restart e d i := by
      simp only [Canonical.restart, List.take_append_of_le_length hp.le, List.getElem?_append_left hp]
    obtain ⟨hs, ε, heps, hnorm, hsmall, htime⟩ := hd ⟨i, hp⟩
    rw [← he] at hs hnorm
    refine ⟨hs, ε, heps, hnorm, hsmall, ?_⟩
    change |(d ++ [a])[(i : ℕ)].2| * ε + 0 ≤ e.time
    rw [List.getElem_append_left hp]
    exact htime
  · have he : (i : ℕ) = d.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    have hs : Canonical.restart e (d ++ [a]) (i : ℕ) = Canonical.follow e d + energyData c a.1 := by
      rw [he]
      simp only [Canonical.restart, List.take_append_length, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have ha : (d ++ [a])[(i : ℕ)] = a := by
      simp [he]
    refine ⟨hs ▸ hy, δ, hδ.1, hs ▸ hsize, by simpa using hδ.2, ?_⟩
    change |(d ++ [a])[(i : ℕ)].2| * δ + 0 ≤ e.time
    simpa only [ha, add_zero] using (le_div_iff₀ hδ.1).mp ht

theorem smoothFamily_scaled_kick {f : ℝ → Amp} {U : Set ℝ}
    (hf : SmoothFamily f U) {v : Amp} (hv : SmoothEnergy v) :
    SmoothFamily (fun b => f b + b • v) U := by
  refine ⟨fun b hb m => x_add (hf.1 b hb m) (x_smul b (hv m)), fun m => ?_⟩
  refine ((hf.2 m).add (contDiffOn_id.smul (contDiffOn_const (c := coordinates m v)))).congr
    fun b hb => ?_
  change coordinates m (f b + b • v) = coordinates m (f b) + b • coordinates m v
  rw [coordinates_add (hf.1 b hb m) (x_smul b (hv m)), coordinates_smul b (hv m)]

private theorem scaled_snoc (b : ℝ) (d : History) (a : Label × ℝ) :
    scaled b (d ++ [a]) = scaled b d ++ [(b • a.1, a.2)] := by
  simp [scaled]

private theorem scaled_follow_near (e : Canonical.Evolution C) (d : History) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      (∀ b ∈ U, Canonical.Regular e (scaled b d)) ∧
      SmoothFamily (fun b => Canonical.follow e (scaled b d)) U ∧
      Canonical.follow e (scaled 0 d) =ᵐ[volume] 0 := by
  induction d using List.reverseRecOn with
  | nil =>
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ _ => Canonical.emptyRegular e,
      ⟨fun _ _ => x_zero, fun m => (contDiffOn_const (c := coordinates m 0))⟩, EventuallyEq.rfl⟩
  | append_singleton d a ih =>
    obtain ⟨U, hU, hU₀, hreg, hfamily, hzero⟩ := ih
    let y (b : ℝ) := Canonical.follow e (scaled b d) + energyData c (b • a.1)
    have hf : SmoothFamily y U := by
      unfold y
      simp only [energyData_smul]
      exact smoothFamily_scaled_kick hfamily (Canonical.CarrierLabels.smoothLabels c a.1)
    have hzero' : y 0 =ᵐ[volume] 0 := by
      simpa only [y, energyData_smul, zero_smul, add_zero] using hzero
    let δ := min e.small (e.time / (|a.2| + 1))
    have hden : 0 < |a.2| + 1 := by positivity
    have hδ : δ ∈ Ioc 0 e.small :=
      ⟨lt_min e.positive.2.1 (div_pos e.positive.2.2.1 hden), min_le_left _ _⟩
    have htime : |a.2| ≤ e.time / δ := by
      apply (le_div_iff₀ hδ.1).mpr
      have hmul := (le_div_iff₀ hden).mp (min_le_right e.small (e.time / (|a.2| + 1)))
      nlinarith [hδ.1]
    let B (b : ℝ) := Real.sqrt (Fintype.card Component) * ‖coordinates 6 (y b)‖
    have hB : ContinuousOn B U := continuousOn_const.mul (hf.2 6).continuousOn.norm
    have hB₀ : B 0 < δ := by
      simp only [B, Canonical.SmallBranch.coordinates_congr (hf.1 0 hU₀ 6) (x_zero 6) hzero',
        coordinates_zero, norm_zero, mul_zero]
      exact hδ.1
    let V := U ∩ B ⁻¹' Iio δ
    have hV : IsOpen V := hB.isOpen_inter_preimage hU isOpen_Iio
    have hV₀ : 0 ∈ V := ⟨hU₀, hB₀⟩
    have hfV : SmoothFamily y V :=
      ⟨fun b hb => hf.1 b hb.1, fun m => (hf.2 m).mono inter_subset_left⟩
    have hsize (b : ℝ) (hb : b ∈ V) : xNorm 6 (y b) ≤ δ :=
      (xNorm_le_coordinates (hfV.1 b hb 6)).trans (show B b < δ from hb.2).le
    obtain ⟨N⟩ := familyBuffer e hV hV₀ hfV (hsize 0 hV₀) hδ
    have hfollow (b : ℝ) : Canonical.follow e (scaled b (d ++ [a])) = e.flow (y b) a.2 := by
      rw [scaled_snoc, followAppendWait]
    refine ⟨N.domain, N.openDomain, N.centre, ?_, ?_, ?_⟩
    · intro b hb
      have hbV := N.contained hb
      rw [scaled_snoc]
      exact regular_snoc e (hreg b hbV.1) hδ (hfV.1 b hbV) (hsize b hbV) htime
    · simpa only [hfollow] using smoothFamily_wait (e := e) N htime
    · rw [hfollow]
      exact ((e.evolution (y 0) δ (hfV.1 0 hV₀) (hsize 0 hV₀) hδ).2.1 _
        (zero_development e hzero' _) _ htime).symm

/-- Each fixed history has a common neighbourhood of scale zero on which
all starts are regular and the endpoint is smooth in every weighted coordinate. -/
theorem scaled_history_smooth (e : Canonical.Evolution C) (d : History) :
    ∃ ε > 0,
      (∀ b ∈ Metric.ball (0 : ℝ) ε, Canonical.Regular e (scaled b d)) ∧
      SmoothFamily (fun b => Canonical.follow e (scaled b d)) (Metric.ball 0 ε) ∧
      Canonical.follow e (scaled 0 d) =ᵐ[volume] 0 := by
  obtain ⟨U, hU, hU₀, hreg, hf, hzero⟩ := scaled_follow_near e d
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU₀)
  exact ⟨ε, hε, fun b hb => hreg b (hsub hb),
    ⟨fun b hb => hf.1 b (hsub hb), fun m => (hf.2 m).mono hsub⟩, hzero⟩

end QG.Scalar.Fields
