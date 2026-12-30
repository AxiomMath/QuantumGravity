import QG.Scalar.Scattering.Delay.DelaySectorLimit
import QG.Spectral.Calculus

/-! Energy graph bounds for the exact fixed delay compressions. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay


theorem delayMass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

/-- Each logarithmic piece has a finite upper bound on physical energy. -/
def delayPieceEnergyCap (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) : ℝ :=
  c.mass * Real.sqrt ((n : ℝ) *
    Real.exp (((a : ℝ) + 1 + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ))))

theorem delayPieceEnergyCap_nonneg (c : Constants) (W : Windows) (n : ℕ) (a : ℤ) :
    0 ≤ delayPieceEnergyCap c W n a :=
  mul_nonneg (delayMass_pos c).le (Real.sqrt_nonneg _)

theorem delayPieceEnergy_le {c : Constants} {W : Windows} {n : ℕ} {a : ℤ}
    {k : Shell n} (hk : k ∈ pieceSet c W n a) :
    (freeTotal c.hbar k).1 ≤ delayPieceEnergyCap c W n a := by
  have hn : 5 ≤ n := hk.1.1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE : 0 < energy c k := W.positive.trans_le hk.1.2.1
  have hδ : 0 < 2 * Real.log (1 + W.δ) :=
    mul_pos (by norm_num) (Real.log_pos (by linarith [W.ratio.1]))
  have hright : Real.log ((energy c k)^2 / n) / (2 * Real.log (1 + W.δ)) -
      n * Real.sqrt 2 < (a : ℝ) + 1 := hk.2.2
  have hlog := (div_lt_iff₀ hδ).mp (sub_lt_iff_lt_add.mp hright)
  have hsq := (div_lt_iff₀ hn0).mp (Real.lt_exp_of_log_lt hlog)
  have hroot : energy c k ≤ Real.sqrt ((n : ℝ) *
      Real.exp (((a : ℝ) + 1 + n * Real.sqrt 2) * (2 * Real.log (1 + W.δ)))) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [mul_comm (Real.exp _) (n : ℝ)] using hsq.le
  rw [delayPieceEnergyCap, mul_comm]
  exact (div_le_iff₀ (delayMass_pos c)).mp hroot

/-- The output of the momentum-piece compression lies in its spectral band. -/
theorem delayPna_energyProjection {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (v : x.H.E) :
    x.F.energy.P (Set.Icc 0 (delayPieceEnergyCap c A.windows n a)) (Pna x A n a v) =
      Pna x A n a v := by
  let S := Set.Icc 0 (delayPieceEnergyCap c A.windows n a)
  have hS : MeasurableSet S := measurableSet_Icc
  change x.F.energy.P S (Pna x A n a v) = Pna x A n a v
  refine ext_inner_left ℂ fun u => ?_
  have hAdj : (x.F.energy.P S).adjoint = x.F.energy.P S := x.F.energy.symm S hS
  rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, delayPna_inner, delayPna_inner]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [fock_energy_bounded_wave x.F (indBB hS) n u] with k hu
  rw [boundedInd x.F.energy hS] at hu
  rw [hu, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ pieceSet c A.windows n a
  · have hE : 0 < energy c k := A.windows.positive.trans_le hk.1.2.1
    have he : (freeTotal c.hbar k).1 ∈ S :=
      ⟨(show 0 ≤ (freeTotal c.hbar k).1 from by
          have h := (lt_div_iff₀ (delayMass_pos c)).mp hE
          simpa only [zero_mul] using h.le), delayPieceEnergy_le hk⟩
    simp [ind, hk, he]
  · simp [ind, hk]

private theorem bandSymbol_bound {R p e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) R) :
    ‖(((1 + e)^p : ℝ) : ℂ)‖ ≤ (1 + R)^(max p 0) := by
  have hbase : 1 ≤ 1 + e := le_add_of_nonneg_right he.1
  have hbase0 : 0 ≤ 1 + e := zero_le_one.trans hbase
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hbase0 p)]
  exact (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left p 0)).trans
    (Real.rpow_le_rpow hbase0 (add_le_add_right he.2 1) (le_max_right p 0))

private theorem power_graph_of_projection {H : Hilbert} (E : Spectrum H)
    {S : Set ℝ} (hS : MeasurableSet S) {p C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ e ∈ S, ‖(((1 + e)^p : ℝ) : ℂ)‖ ≤ C) :
    ∃ W : Op H, ‖W‖ ≤ C ∧ ∀ v, Graph (E.power p) (E.P S v) (W v) := by
  let f : ℝ → ℂ := fun e => ((1 + e)^p : ℝ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg (e : ℝ) : ‖(f * ind S) e‖ ≤ C := by
    by_cases he : e ∈ S
    · simpa [ind, he, f] using hb e he
    · simpa [ind, he] using hC
  have hbb : IsBoundedBorel (f * ind S) :=
    ⟨hf.mul (indBB hS).1, C, hg⟩
  refine ⟨E.bounded (f * ind S), boundedNorm E hbb hC hg, fun v => ?_⟩
  rw [← boundedInd E hS]
  exact (Spectral.graphProduct (indBB hS).1 hf
    (Spectral.graphBounded E (indBB hS) v)).mpr (Spectral.graphBounded E hbb v)

theorem delay_graph_tendsto {H : Hilbert} (E : Spectrum H)
    {S : Set ℝ} (hS : MeasurableSet S) {R p : ℝ}
    (hR : 0 ≤ R) (hRange : S ⊆ Set.Icc 0 R) {u : ℝ → H.E} {l : Filter ℝ}
    (hu : Tendsto u l (𝓝 0)) (hfix : ∀ t, E.P S (u t) = u t) :
    ∃ y : ℝ → H.E, (∀ t, Graph (E.power p) (u t) (y t)) ∧
      Tendsto y l (𝓝 0) := by
  obtain ⟨W, _, hW⟩ := power_graph_of_projection E hS
    (p := p) (Real.rpow_nonneg (by linarith : 0 ≤ 1 + R) (max p 0))
    (fun _ he => bandSymbol_bound (hRange he))
  refine ⟨fun t => W (u t), fun t => ?_, ?_⟩
  · simpa only [hfix t] using hW (u t)
  · have h := (W.continuous.tendsto 0).comp hu
    rw [map_zero] at h
    exact h

/-- Output of a fixed logarithmic piece remains in its exact bounded
physical-energy band after the delay operation. -/
theorem delayLna_energyProjection {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (v : x.H.E) :
    x.F.energy.P (Set.Icc 0 (delayPieceEnergyCap c A.windows n a)) (Lna x A n a v) =
      Lna x A n a v :=
  delayPna_energyProjection x A n a _

private theorem delay_conjugated_graph_tendsto {c : Constants} (x : Realized c)
    {S : Set ℝ} (hS : MeasurableSet S) {R p : ℝ}
    (hR : 0 ≤ R) (hRange : S ⊆ Set.Icc 0 R)
    (T : Op x.H) (hfix : ∀ v, x.F.energy.P S (T v) = T v) (v : x.H.E)
    (hlim : Tendsto (fun t : ℝ => T (x.F.free t v)) (cocompact ℝ) (𝓝 0)) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (x.F.free (-t) (T (x.F.free t v))) (y t)) ∧
      Tendsto y (cocompact ℝ) (𝓝 0) := by
  refine delay_graph_tendsto x.F.energy hS hR hRange
    (delay_free_conjugate_tendsto_of_right x T v hlim) fun t => ?_
  rw [delayFreeCommutation_of_energyProjection x hS, hfix]

/-- The free conjugate of the frozen delay on a fixed logarithmic piece
vanishes in every real power graph of physical free energy at both ends. -/
theorem delayLna_graph_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (n : ℕ) (a : ℤ) (p : ℝ) (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (x.F.free (-t) (Lna x A n a (x.F.free t v))) (y t)) ∧
      Tendsto y (cocompact ℝ) (𝓝 0) :=
  delay_conjugated_graph_tendsto x measurableSet_Icc
    (delayPieceEnergyCap_nonneg c A.windows n a) (Set.Subset.rfl)
    (Lna x A n a) (delayLna_energyProjection x A n a) v (delayLna_free_tendsto x A n a v)

private theorem delay_cell_edges_pos (M : UpperMesh) (j : ℕ) : 0 < M.edge j := by
  have h : M.edge 0 ≤ M.edge j := M.ordered.monotone (Nat.zero_le j)
  rw [M.first] at h
  exact M.low.trans_le h

/-- A fixed upper-cell delay has the same vanishing property for
all real powers, using only the upper endpoint of that cell. -/
theorem delayLI_graph_tendsto {c : Constants} (x : Realized c)
    {M : UpperMesh} (A : Design c M) (j : ℕ) (p : ℝ) (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (x.F.free (-t) (LI x A j (x.F.free t v))) (y t)) ∧
      Tendsto y (cocompact ℝ) (𝓝 0) := by
  let S := (fun e : ℝ => e / c.mass) ⁻¹' M.cell j
  have hS : MeasurableSet S := measurableSet_Ico.preimage (measurable_id.div_const _)
  have hcap : 0 ≤ M.edge (j + 1) * c.mass :=
    (mul_pos (delay_cell_edges_pos M (j + 1)) (delayMass_pos c)).le
  have hrange : S ⊆ Set.Icc 0 (M.edge (j + 1) * c.mass) := by
    intro e he
    have hl : M.edge j ≤ e / c.mass := he.1
    have hu : e / c.mass < M.edge (j + 1) := he.2
    have h : 0 < e / c.mass := (delay_cell_edges_pos M j).trans_le hl
    exact ⟨by simpa only [zero_mul] using ((lt_div_iff₀ (delayMass_pos c)).mp h).le,
      ((div_lt_iff₀ (delayMass_pos c)).mp hu).le⟩
  refine delay_conjugated_graph_tendsto x hS hcap hrange (LI x A j) (fun w => ?_) v
    (delayLI_free_tendsto x A j v)
  have hP : x.F.energy.P S * x.F.energy.P S = x.F.energy.P S := by
    rw [← x.F.energy.inter S S hS hS, Set.inter_self]
  unfold LI
  change x.F.energy.P S (x.F.energy.P S
    ((∑ n ∈ Finset.Icc 5 ⌊(1 + M.edge (j + 1)) ^ 4⌋₊, B x A.g n (A.D n))
      (x.F.energy.P S w))) = _
  rw [← mul_apply_eq_comp, hP]
  rfl


end QG.Scalar.Scattering
