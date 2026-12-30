import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph
import QG.Scalar.Scattering.Gram

/-! Both time directions and their adjoints in the realized energy graph. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Recognition

variable {H : Hilbert} {hbar : ℝ}

private theorem fock_graph_bounded (F : Fock H hbar) {f g : ℝ → ℂ}
    (hf : Measurable f) (hg : IsBoundedBorel g) {v w : H.E} (hw : Graph (F.energy.mult f) v w) :
    Graph (F.energy.mult f) (F.energy.bounded g v) (F.energy.bounded g w) := by
  rw [fock_energy_graph_wave F hf] at hw ⊢
  intro n
  filter_upwards [hw n, fock_energy_bounded_wave F hg n v, fock_energy_bounded_wave F hg n w]
    with k hfw hgv hgw
  rw [hgw, hgv, hfw, smul_comm]

private theorem fock_graph_projection (F : Fock H hbar) {f : ℝ → ℂ} (hf : Measurable f)
    {v w : H.E} (hw : Graph (F.energy.mult f) v w) :
    Graph (F.energy.mult f) (fockHighCountProjection F v) (fockHighCountProjection F w) := by
  rw [fock_energy_graph_wave F hf] at hw ⊢
  intro n
  by_cases hn : 2 ≤ n
  · filter_upwards [hw n, fockHighCountProjection_wave_high F hn v,
      fockHighCountProjection_wave_high F hn w] with k h₁ h₂ h₃
    rwa [h₂, h₃]
  · filter_upwards [fockHighCountProjection_wave_low F (Nat.lt_of_not_ge hn) v,
      fockHighCountProjection_wave_low F (Nat.lt_of_not_ge hn) w] with k h₁ h₂
    simp [h₁, h₂]

private theorem graph_smul_pair {A : PartialOp H} {v w : H.E} (h : Graph A v w) (a : ℂ) :
    Graph A (a • v) (a • w) := by
  obtain ⟨hv, rfl⟩ := h
  exact ⟨A.domain.smul_mem a hv, A.map_smul a ⟨v, hv⟩⟩

private theorem graph_sub_pair {A : PartialOp H} {v w u z : H.E}
    (h : Graph A v w) (h' : Graph A u z) : Graph A (v - u) (w - z) := by
  obtain ⟨hv, rfl⟩ := h
  obtain ⟨hu, rfl⟩ := h'
  exact ⟨A.domain.sub_mem hv hu, A.map_sub ⟨v, hv⟩ ⟨u, hu⟩⟩

private theorem fockHighCountProjection_norm_le (F : Fock H hbar) :
    ‖fockHighCountProjection F‖ ≤ 1 := by
  rw [fockHighCountProjection, ← boundedInd F.number measurableSet_Ici]
  exact boundedNorm F.number (indBB measurableSet_Ici) zero_le_one (fun e => by
    by_cases he : e ∈ Set.Ici (2 : ℝ) <;> simp [ind, he])

variable {c : Constants}

private theorem fockEnergy_nonnegative (F : Fock H c.hbar) : F.energy.nonnegative := by
  unfold Spectrum.nonnegative
  apply ContinuousLinearMap.ext
  intro v
  apply Boson.wave_eq_zero F
  intro n
  rw [F.totalEnergy _ measurableSet_Iio]
  filter_upwards [F.particles (Prod.fst ⁻¹' Set.Iio (0 : ℝ)) (measurable_fst measurableSet_Iio) n v] with k hk
  have hk' := Boson.freeTotal_mem_cone c.quantum.le k
  have hp : 0 ≤ (freeTotal c.hbar k).1 := (norm_nonneg _).trans hk'
  simpa [not_lt_of_ge hp] using hk

private theorem radialFockEnergySymbol_double (s a e : ℝ) (he : 0 ≤ s + e) :
    radialFockEnergySymbol s (a * 2) e = (‖radialFockEnergySymbol s a e‖ ^ 2 : ℝ) := by
  unfold radialFockEnergySymbol
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he _),
    Real.rpow_mul he, Real.rpow_two]

private theorem energy_graph_interpolate (F : Fock H c.hbar) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    {v w y : H.E} (hw : Graph (F.energy.mult (radialFockEnergySymbol s a)) v w)
    (hy : Graph (F.energy.mult (radialFockEnergySymbol s (a * 2))) v y) :
    ‖w‖ ^ 2 ≤ ‖v‖ * ‖y‖ := by
  rw [graphNorm F.energy (radialFockEnergySymbol_measurable s a) hw]
  have he : ⟪v, y⟫_ℂ = ((∫ e, ‖radialFockEnergySymbol s a e‖ ^ 2 ∂F.energy.law v) : ℝ) := by
    rw [graphDiag F.energy (radialFockEnergySymbol_measurable s _) hy, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [positiveAE (fockEnergy_nonnegative F) v] with e he
    exact radialFockEnergySymbol_double s a e (add_nonneg hs he)
  rw [← Complex.ofReal_re (∫ e, ‖radialFockEnergySymbol s a e‖ ^ 2 ∂F.energy.law v), ← he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)


variable {x : Realized c} {ϑ : Cutoff} {width : ℕ → Option ℝ}

/-- Free evolution on either side of the carrier preserves the energy graph with the same bound. -/
theorem occupationRadialCarrier_free_energy_graph (x : Realized c) (ϑ : Cutoff)
    (width : ℕ → Option ℝ) (hw : ∀ n, WidthValid (width n)) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a t : ℝ)
    {v w : x.H.E} (h : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol s a))
      (occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw) t v) y ∧
        ‖y‖ ≤ occupationRadialGraphBound ϑ B a * ‖w‖ := by
  have hf := radialFockEnergySymbol_measurable s a
  obtain ⟨y, hy, hnorm⟩ := occupationRadialCarrier_energy_graph x ϑ width hw hB hcut hs a
    (fock_graph_bounded x.F hf (forwardBB c.hbar t) h)
  refine ⟨x.F.free (-t) y, fock_graph_bounded x.F hf (forwardBB c.hbar (-t)) hy, ?_⟩
  change ‖y‖ ≤ occupationRadialGraphBound ϑ B a * ‖x.F.free t w‖ at hnorm
  rw [free_norm] at hnorm
  simpa only [free_norm] using hnorm

/-- The free limit acts by the appropriate imaginary phase on active occupations. -/
def occupationRadialFreeLimit (F : Fock H hbar) (outgoing : Bool) : Op H :=
  (if outgoing then Complex.I else -Complex.I) • fockHighCountProjection F

private theorem freeLimit_graph (F : Fock H hbar) (outgoing : Bool)
    {f : ℝ → ℂ} (hf : Measurable f) {v w : H.E} (h : Graph (F.energy.mult f) v w) :
    Graph (F.energy.mult f) (occupationRadialFreeLimit F outgoing v)
      (occupationRadialFreeLimit F outgoing w) :=
  graph_smul_pair (fock_graph_projection F hf h) (if outgoing then Complex.I else -Complex.I)

private theorem freeLimit_norm (F : Fock H hbar) (outgoing : Bool) (w : H.E) :
    ‖occupationRadialFreeLimit F outgoing w‖ ≤ ‖w‖ := by
  have h := (fockHighCountProjection F).le_of_opNorm_le (fockHighCountProjection_norm_le F) w
  cases outgoing <;> simpa [occupationRadialFreeLimit, norm_smul] using h

private theorem strong_energy_on_double_graph (x : Realized c) (ϑ : Cutoff)
    (width : ℕ → Option ℝ) (hw : ∀ n, WidthValid (width n)) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    (outgoing : Bool) {v w z : x.H.E}
    (h : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w)
    (h₂ : Graph (x.F.energy.mult (radialFockEnergySymbol s (a * 2))) v z)
    {y : ℝ → x.H.E} (hy : ∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol s a))
      (occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw) t v) (y t)) :
    Tendsto y (if outgoing then atTop else atBot) (𝓝 (occupationRadialFreeLimit x.F outgoing w)) := by
  let l : Filter ℝ := if outgoing then atTop else atBot
  let U := occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw)
  let L := occupationRadialFreeLimit x.F outgoing
  let C := (occupationRadialGraphBound ϑ B (a * 2) + 1) * ‖z‖
  have hC : 0 ≤ C := mul_nonneg (by
    linarith [occupationRadialGraphBound_nonneg ϑ hB (a * 2)]) (norm_nonneg _)
  have hbase : Tendsto (fun t => U t v) l (𝓝 (L v)) :=
    occupationRadialCarrier_tendsto x ϑ width hw outgoing v
  have hin : Tendsto (fun t => ‖U t v - L v‖ * C) l (𝓝 0) := by
    have hzero := (hbase.sub (tendsto_const_nhds (x := L v))).norm.mul_const C
    simpa using hzero
  have hint (t : ℝ) : ‖y t - L w‖ ^ 2 ≤ ‖U t v - L v‖ * C := by
    obtain ⟨zt, hzt, hn⟩ :=
      occupationRadialCarrier_free_energy_graph x ϑ width hw hB hcut hs (a * 2) t h₂
    have hzb : ‖zt - L z‖ ≤ C := calc
      _ ≤ ‖zt‖ + ‖L z‖ := norm_sub_le _ _
      _ ≤ _ := by
        unfold C
        rw [add_mul, one_mul]
        exact add_le_add hn (freeLimit_norm x.F outgoing z)
    exact (energy_graph_interpolate x.F hs a
      (graph_sub_pair (hy t) (freeLimit_graph x.F outgoing (radialFockEnergySymbol_measurable s a) h))
      (graph_sub_pair hzt (freeLimit_graph x.F outgoing (radialFockEnergySymbol_measurable s _) h₂))).trans
      (mul_le_mul_of_nonneg_left hzb (norm_nonneg _))
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hin.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))] with t ht
  change ‖U t v - L v‖ * C < ε ^ 2 at ht
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hint t).trans_lt ht)

/-- Both free time directions converge in the full graph norm of the shifted or homogeneous power. -/
theorem occupationRadialCarrier_energy_free_tendsto (x : Realized c) (ϑ : Cutoff)
    (width : ℕ → Option ℝ) (hw : ∀ n, WidthValid (width n)) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    (outgoing : Bool) {v w : x.H.E} (h : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol s a))
        (occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw) t v) (y t)) ∧
      Graph (x.F.energy.mult (radialFockEnergySymbol s a))
        (occupationRadialFreeLimit x.F outgoing v) (occupationRadialFreeLimit x.F outgoing w) ∧
      Tendsto (fun t => (occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw) t v, y t))
        (if outgoing then atTop else atBot)
        (𝓝 (occupationRadialFreeLimit x.F outgoing v, occupationRadialFreeLimit x.F outgoing w)) := by
  let l : Filter ℝ := if outgoing then atTop else atBot
  let U := occupationRadialFreeConjugate (occupationRadialCarrier x ϑ width hw)
  let L := occupationRadialFreeLimit x.F outgoing
  let C := occupationRadialGraphBound ϑ B a
  have hC : 0 ≤ C := occupationRadialGraphBound_nonneg ϑ hB a
  let f := radialFockEnergySymbol s a
  let f₂ := radialFockEnergySymbol s (a * 2)
  have hf : Measurable f := radialFockEnergySymbol_measurable s a
  have hf₂ : Measurable f₂ := radialFockEnergySymbol_measurable s (a * 2)
  choose y hy _ using fun t =>
    occupationRadialCarrier_free_energy_graph x ϑ width hw hB hcut hs a t h
  have hbase : Tendsto (fun t => U t v) l (𝓝 (L v)) :=
    occupationRadialCarrier_tendsto x ϑ width hw outgoing v
  refine ⟨y, hy, freeLimit_graph x.F outgoing hf h, hbase.prodMk_nhds ?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hδ : 0 < ε / 2 / (C + 1) := by positivity
  let P (n : ℕ) := x.F.energy.P (band f₂ n)
  have hP : Tendsto (fun n => P n w) atTop (𝓝 w) := QG.Spectral.bandLimit x.F.energy hf₂ w
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.1 hP) _ hδ).exists
  let u := P N v
  let z := P N w
  have hclose : ‖z - w‖ < ε / 2 / (C + 1) := by simpa only [dist_eq_norm] using hN
  have hu : Graph (x.F.energy.mult f) u z := by
    dsimp [u, z, P]
    rw [← boundedInd x.F.energy (bandMeas hf₂ N)]
    exact fock_graph_bounded x.F hf (indBB (bandMeas hf₂ N)) h
  have hu₂ : Graph (x.F.energy.mult f₂) u (x.F.energy.bounded (cut f₂ N) v) :=
    QG.Spectral.cutGraph x.F.energy hf₂ v N
  choose yN hyN _ using fun t =>
    occupationRadialCarrier_free_energy_graph x ϑ width hw hB hcut hs a t hu
  have htN := strong_energy_on_double_graph x ϑ width hw hB hcut hs a outgoing hu hu₂ hyN
  filter_upwards [(Metric.tendsto_nhds.1 htN) (ε / 2) (by positivity)] with t ht
  have hdiff : Graph (x.F.energy.mult f) (v - u) (w - z) := graph_sub_pair h hu
  obtain ⟨d, hd, hd_norm⟩ :=
    occupationRadialCarrier_free_energy_graph x ϑ width hw hB hcut hs a t hdiff
  have he : y t - yN t = d := by
    apply QG.Spectral.graphUnique _ hd
    simpa only [map_sub] using graph_sub_pair (hy t) (hyN t)
  have htail : ‖y t - yN t‖ + ‖L z - L w‖ < ε / 2 := calc
    _ ≤ C * ‖w - z‖ + ‖z - w‖ := by
      rw [he, ← map_sub]
      exact add_le_add hd_norm (freeLimit_norm x.F outgoing (z - w))
    _ = (C + 1) * ‖z - w‖ := by rw [add_mul, one_mul, norm_sub_rev w z]
    _ < ε / 2 := by
      simpa only [mul_comm (C + 1)] using (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hclose
  rw [dist_eq_norm] at ht ⊢
  calc
    ‖y t - L w‖ = ‖(y t - yN t) + (yN t - L z) + (L z - L w)‖ := by
      congr 1
      abel
    _ ≤ (‖y t - yN t‖ + ‖yN t - L z‖) + ‖L z - L w‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith


/-- The skew identity gives the two adjoint free limits in the same full energy graph. -/
theorem occupationRadialCarrier_adjoint_energy_free_tendsto (x : Realized c) (ϑ : Cutoff)
    (width : ℕ → Option ℝ) (hw : ∀ n, WidthValid (width n)) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    (outgoing : Bool) {v w : x.H.E} (h : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.mult (radialFockEnergySymbol s a))
        (x.F.free (-t) ((occupationRadialCarrier x ϑ width hw).op.adjoint (x.F.free t v))) (y t)) ∧
      Graph (x.F.energy.mult (radialFockEnergySymbol s a))
        (-(occupationRadialFreeLimit x.F outgoing v)) (-(occupationRadialFreeLimit x.F outgoing w)) ∧
      Tendsto (fun t => (x.F.free (-t) ((occupationRadialCarrier x ϑ width hw).op.adjoint
        (x.F.free t v)), y t)) (if outgoing then atTop else atBot)
        (𝓝 (-(occupationRadialFreeLimit x.F outgoing v), -(occupationRadialFreeLimit x.F outgoing w))) := by
  obtain ⟨y, hy, hlimit, ht⟩ :=
    occupationRadialCarrier_energy_free_tendsto x ϑ width hw hB hcut hs a outgoing h
  rw [occupationRadialCarrier_adjoint]
  refine ⟨fun t => -y t, fun t => ?_, ?_, ?_⟩
  · simpa only [neg_apply, map_neg, neg_one_smul, occupationRadialFreeConjugate,
      ContinuousLinearMap.comp_apply] using graph_smul_pair (hy t) (-1)
  · simpa only [neg_one_smul] using graph_smul_pair hlimit (-1)
  · have h₁ := (continuous_fst.tendsto _).comp ht
    have h₂ := (continuous_snd.tendsto _).comp ht
    simpa only [Function.comp_apply, neg_apply, map_neg, occupationRadialFreeConjugate,
      ContinuousLinearMap.comp_apply] using h₁.neg.prodMk_nhds h₂.neg

end QG.Scalar.Scattering
