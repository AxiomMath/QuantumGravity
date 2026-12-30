import QG.Scalar.Scattering.Clustering.ClusterDefect
import Mathlib.Topology.Sequences

/-! Extension of finite-core defect decay to compact times on count-entire orbits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private propagation_collision_energy from QG.Scalar.Scattering.Clustering.ClusterPropagation

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Decay of the actual collision derivation defect on finite-count,
bounded-energy inputs along pairwise spacelike separation. -/
def FiniteClusterDecay (x : Realized c) : Prop :=
  ∀ {k : ℕ} (u : Fin k → x.H.E), (∀ i, u i ∈ collisionCore x) →
    ∀ y : ℕ → Fin k → Four,
      (∀ i j, i ≠ j →
        Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) →
      Tendsto (fun m => clusterDefect x (y m) u) atTop (𝓝 0)

private abbrev clusterUniformCut (x : Realized c) (N : ℕ) : Op x.H :=
  x.F.number.P (Iic (N : ℝ))

private theorem clusterUniformCut_support {D : ℝ} {u : x.H.E}
    (hu : boundedEnergy x D u) (N : ℕ) :
    boundedEnergy x D (clusterUniformCut x N u) ∧ finiteCount x N (clusterUniformCut x N u) := by
  constructor
  · change (x.F.energy.P (Iic D) * clusterUniformCut x N) u = clusterUniformCut x N u
    rw [(energy_number_commute x measurableSet_Iic (measurableSet_Iic (a := (N : ℝ)))).eq,
      mul_apply_eq_comp, show x.F.energy.P (Iic D) u = u from hu]
  · change (clusterUniformCut x N * clusterUniformCut x N) u = clusterUniformCut x N u
    rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

private theorem orderedCount_clusterUniformCut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (u : x.H.E) (N i : ℕ) :
    orderedCount S i (clusterUniformCut x N u) = if i ≤ N then orderedCount S i u else 0 := by
  have hSlice : orderedCount S i = x.F.number.P {(i : ℝ)} := by
    simp only [hF, orderedCount, Sectors.fock]
  rw [hSlice]
  change (x.F.number.P {(i : ℝ)} * clusterUniformCut x N) u = _
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic]
  by_cases hi : i ≤ N
  · have hsub : ({(i : ℝ)} : Set ℝ) ⊆ Iic (N : ℝ) :=
      singleton_subset_iff.mpr (mem_Iic.mpr (Nat.cast_le.mpr hi))
    rw [inter_eq_self_of_subset_left hsub, ite_eq_left hi]
  · have hn : (i : ℝ) ∉ Iic (N : ℝ) := fun hi' => hi (Nat.cast_le.mp (mem_Iic.mp hi'))
    have hdis : ({(i : ℝ)} : Set ℝ) ∩ Iic (N : ℝ) = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hn)
    have hEmpty : x.F.number.P ∅ = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hMass := x.F.number.mass v ∅ .empty
      simp only [MeasureTheory.Measure.real, measure_empty, ENNReal.toReal_zero] at hMass
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hMass.symm)
    rw [hdis, hEmpty, zero_apply, ite_eq_right hi]

private theorem clusterUniformCut_countEntire (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {u : x.H.E} (hu : CountEntire S u) (N : ℕ) : CountEntire S (clusterUniformCut x N u) := by
  intro B hB
  refine (hu B hB).of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (zero_le_one.trans hB) i) (norm_nonneg _)) (fun i => ?_)
  rw [orderedCount_clusterUniformCut S hF]
  split
  · exact le_rfl
  · rw [norm_zero, mul_zero]
    positivity

private theorem tendsto_clusterUniformCut_countMass_sub (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {u : x.H.E} (hu : CountEntire S u) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun N => countMass S B (clusterUniformCut x N u - u)) atTop (𝓝 0) := by
  let f (N i : ℕ) := B^i * ‖orderedCount S i (clusterUniformCut x N u - u)‖
  have hterm (N i : ℕ) : f N i = if i ≤ N then 0 else B^i * ‖orderedCount S i u‖ := by
    dsimp only [f]
    rw [map_sub, orderedCount_clusterUniformCut S hF]
    split <;> simp
  have hpoint (i : ℕ) : Tendsto (fun N => f N i) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun N hi => by
      change 0 = f N i
      rw [hterm, ite_eq_left hi])
  have hdom : ∀ᶠ N in atTop, ∀ i : ℕ, ‖f N i‖ ≤ B^i * ‖orderedCount S i u‖ := by
    refine Eventually.of_forall fun N i => ?_
    rw [hterm]
    split
    · rw [norm_zero]
      positivity
    · rw [Real.norm_of_nonneg (by positivity)]
  simpa only [f, countMass, tsum_zero] using
    tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) (hu B hB) hpoint hdom

private theorem tendsto_clusterDefect_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hdec : FiniteClusterDecay x) {D : ℝ} (hD : 0 ≤ D)
    {k : ℕ} {u : Fin k → x.H.E} (huE : ∀ i, boundedEnergy x D (u i))
    (hu : ∀ i, CountEntire S (u i)) (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j →
      Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) :
    Tendsto (fun m => clusterDefect x (y m) u) atTop (𝓝 0) := by
  let cut (N : ℕ) (i : Fin k) := clusterUniformCut x N (u i)
  have hcutSupport (N : ℕ) (i : Fin k) : boundedEnergy x D (cut N i) ∧ finiteCount x N (cut N i) :=
    clusterUniformCut_support (huE i) N
  have hcutEnt (N : ℕ) (i : Fin k) : CountEntire S (cut N i) :=
    clusterUniformCut_countEntire S hF (hu i) N
  -- A bad translation at each of arbitrarily large cuts would contradict
  -- weighted stability along that sequence of cuts.
  have hUniform (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ N in atTop, ∀ z : Fin k → Four, ‖clusterDefect x z (cut N) - clusterDefect x z u‖ < δ := by
    by_contra hNot
    obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hNot)
    push Not at hBad
    choose z hz using hBad
    have hlim (i : Fin k) (B : ℝ) (hB : 1 ≤ B) :
        Tendsto (fun n => countMass S B (cut (φ n) i - u i)) atTop (𝓝 0) :=
      (tendsto_clusterUniformCut_countMass_sub S hF (hu i) hB).comp hφ.tendsto_atTop
    have hd := tendsto_clusterDefect_sub S hF ho h g hr hD huE hu
      (fun n i => (hcutSupport (φ n) i).1) (fun n i => hcutEnt (φ n) i) hlim z
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hd) δ hδ).exists
    exact (not_lt_of_ge (hz n)) (by simpa only [dist_zero_right] using hn)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hUniform (ε/2) (half_pos hε))
  have hcore (i : Fin k) : cut N i ∈ collisionCore x :=
    ⟨N, D, (hcutSupport N i).1, (hcutSupport N i).2⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hdec (cut N) hcore y hSep)) (ε/2) (half_pos hε)]
    with m hm
  rw [dist_zero_right] at hm ⊢
  calc
    ‖clusterDefect x (y m) u‖ =
        ‖clusterDefect x (y m) (cut N) -
          (clusterDefect x (y m) (cut N) - clusterDefect x (y m) u)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖clusterDefect x (y m) (cut N)‖ +
          ‖clusterDefect x (y m) (cut N) - clusterDefect x (y m) u‖ := norm_sub_le _ _
    _ < ε := by linarith [hN N le_rfl (y m)]

/-- Finite-core defect decay implies uniform decay along the actual
count-entire collision orbits on each compact signed time interval. -/
theorem eventually_clusterDefect_orbit (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hdec : FiniteClusterDecay x) {D : ℝ} (hD : 0 ≤ D)
    {k : ℕ} (u : Fin k → x.H.E) (huE : ∀ i, boundedEnergy x D (u i))
    (hu : ∀ i, CountEntire S (u i)) (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j →
      Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop)
    {R ε : ℝ} (_hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t, |t| ≤ R →
      ‖clusterDefect x (y m) (fun i => collision x t (u i))‖ < ε := by
  let a (t : ℝ) (i : Fin k) := collision x t (u i)
  have haE (t : ℝ) (i : Fin k) : boundedEnergy x D (a t i) :=
    propagation_collision_energy g (huE i) t
  have ha (t : ℝ) (i : Fin k) : CountEntire S (a t i) :=
    collision_countEntire S hF h g hr hD (huE i) (hu i) t
  change ∀ᶠ m in atTop, ∀ t, |t| ≤ R → ‖clusterDefect x (y m) (a t)‖ < ε
  by_contra hNot
  obtain ⟨m, hm, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hNot)
  push Not at hBad
  choose t ht hlarge using hBad
  have hb (n : ℕ) : t n ∈ Icc (-R) R := abs_le.mp (ht n)
  obtain ⟨τ, _, φ, hφ, hτ⟩ := (isCompact_Icc (a := -R) (b := R)).isSeqCompact hb
  let m' (n : ℕ) := m (φ n)
  have hm' : Tendsto m' atTop atTop := hm.tendsto_atTop.comp hφ.tendsto_atTop
  have hlim (i : Fin k) (B : ℝ) (hB : 1 ≤ B) :
      Tendsto (fun n => countMass S B (a (t (φ n)) i - a τ i)) atTop (𝓝 0) :=
    (tendsto_collision_countMass_sub S hF h g hr hD hB (huE i) (hu i) τ).comp hτ
  have hDiff := tendsto_clusterDefect_sub S hF ho h g hr hD (haE τ) (ha τ)
    (fun n => haE (t (φ n))) (fun n => ha (t (φ n))) hlim (fun n => y (m' n))
  have hFixed := (tendsto_clusterDefect_fixed S hF ho h g hr hdec hD (haE τ) (ha τ) y hSep).comp hm'
  have hAll : Tendsto (fun n => clusterDefect x (y (m' n)) (a (t (φ n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_add_cancel, add_zero] using hDiff.add hFixed
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hAll) ε hε).exists
  exact (not_lt_of_ge (hlarge (φ n))) (by simpa only [m', dist_zero_right] using hn)

end QG.Scalar.Scattering
