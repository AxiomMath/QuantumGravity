import QG.Scalar.Scattering.Clustering.ClusterOrbit
import QG.Approximation.Regulators.PowerRead

/-! Stability of the collision derivation defect under weighted factor approximation. -/

noncomputable section

open Filter Function
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Spectral
open QG.Approximation (applied applied_eq)

open private clusterOrbit_translation_energy from QG.Scalar.Scattering.Clustering.ClusterOrbit

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The actual collision generator on the translated product minus the sum
obtained by applying it to one factor at a time. -/
def clusterDefect (x : Realized c) {k : ℕ} (z : Fin k → Four) (u : Fin k → x.H.E) : x.H.E :=
  let a := fun i => freeTranslation x (z i) (u i)
  let b := fun i => freeTranslation x (z i) (applied x.K.operator (u i))
  applied x.K.operator (clusterProduct x a) - clusterTangent x a b

private theorem exists_clusterApplied_bound (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : x.H.E, boundedEnergy x D u → CountEntire S u →
      Graph x.K.operator u (applied x.K.operator u) ∧
      boundedEnergy x D (applied x.K.operator u) ∧ CountEntire S (applied x.K.operator u) ∧
      countMass S B (applied x.K.operator u) ≤ C * countMass S (2*B) u := by
  obtain ⟨C, hC, hGraph⟩ := exists_collision_countMass_graph_bound S hF h g hr hD hB
  refine ⟨C, hC, fun u huE hu => ?_⟩
  obtain ⟨y, hy, hyE, hyEnt, hmass⟩ := hGraph u huE hu
  rw [applied_eq hy]
  exact ⟨hy, hyE, hyEnt, hmass⟩

private theorem tendsto_clusterApplied_countMass_sub (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D B : ℝ} (hD : 0 ≤ D) (hB : 1 ≤ B)
    {ι : Type*} {l : Filter ι} {u v : ι → x.H.E}
    (huE : ∀ s, boundedEnergy x D (u s)) (hu : ∀ s, CountEntire S (u s))
    (hvE : ∀ s, boundedEnergy x D (v s)) (hv : ∀ s, CountEntire S (v s))
    (hlim : Tendsto (fun s => countMass S (2*B) (v s - u s)) l (𝓝 0)) :
    Tendsto (fun s => countMass S B (applied x.K.operator (v s) - applied x.K.operator (u s)))
      l (𝓝 0) := by
  obtain ⟨C, _, hBound⟩ := exists_clusterApplied_bound S hF h g hr hD hB
  have hzero : Tendsto (fun s => C * countMass S (2*B) (v s - u s)) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  refine squeeze_zero (fun _ => countMass_nonneg S (zero_le_one.trans hB) _) (fun s => ?_) hzero
  have hvg := (hBound (v s) (hvE s) (hv s)).1
  have hug := (hBound (u s) (huE s) (hu s)).1
  have he : boundedEnergy x D (v s - u s) := by
    change x.F.energy.P (Set.Iic D) (v s - u s) = v s - u s
    rw [map_sub, show x.F.energy.P (Set.Iic D) (v s) = v s from hvE s,
      show x.F.energy.P (Set.Iic D) (u s) = u s from huE s]
  rw [← applied_eq (graphSub hvg hug)]
  exact (hBound (v s - u s) he (countEntire_sub S (hv s) (hu s))).2.2.2

private theorem tendsto_translated_clusterProduct_countMass_sub (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac) {k : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {ι : Type*} {l : Filter ι} {u : Fin k → x.H.E} {v : ι → Fin k → x.H.E}
    (hu : ∀ i, CountEntire S (u i)) (hv : ∀ s i, CountEntire S (v s i))
    (hlim : ∀ i, Tendsto (fun s => countMass S ((2 : ℝ)^k*B) (v s i - u i)) l (𝓝 0))
    (z : ι → Fin k → Four) :
    Tendsto (fun s => countMass S B
      (clusterProduct x (fun i => freeTranslation x (z s i) (v s i)) -
       clusterProduct x (fun i => freeTranslation x (z s i) (u i)))) l (𝓝 0) := by
  let W : ℝ := (2 : ℝ)^k*B
  have hW : 1 ≤ W := le_trans hB (le_mul_of_one_le_left (zero_le_one.trans hB)
    (one_le_pow₀ (by norm_num)))
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  let δ (s : ι) := ∑ i, countMass S W (v s i - u i)
  let R := ∑ i, countMass S W (u i)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => countMass_nonneg S hW₀ _
  have hδ₀ (s : ι) : 0 ≤ δ s := Finset.sum_nonneg fun _ _ => countMass_nonneg S hW₀ _
  have hδ (s : ι) (i : Fin k) : countMass S W (v s i - u i) ≤ δ s :=
    Finset.single_le_sum (f := fun j => countMass S W (v s j - u j))
      (fun _ _ => countMass_nonneg S hW₀ _) (Finset.mem_univ i)
  have hU (i : Fin k) : countMass S W (u i) ≤ R :=
    Finset.single_le_sum (fun _ _ => countMass_nonneg S hW₀ _) (Finset.mem_univ i)
  have hV (s : ι) (i : Fin k) : countMass S W (v s i) ≤ R + δ s := calc
    _ = countMass S W ((v s i - u i) + u i) := by rw [sub_add_cancel]
    _ ≤ countMass S W (v s i - u i) + countMass S W (u i) :=
      countMass_add_le S hW (countEntire_sub S (hv s i) (hu i)) (hu i)
    _ ≤ _ := (add_le_add (hδ s i) (hU i)).trans_eq (add_comm _ _)
  have hδlim : Tendsto δ l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hBoundLim : Tendsto (fun s => (k : ℝ) * δ s * (R + δ s)^(k-1)) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using
      (hδlim.const_mul (k : ℝ)).mul ((hδlim.const_add R).pow (k-1))
  refine squeeze_zero (fun _ => countMass_nonneg S (zero_le_one.trans hB) _) (fun s => ?_) hBoundLim
  let u' (i : Fin k) := freeTranslation x (z s i) (u i)
  let v' (i : Fin k) := freeTranslation x (z s i) (v s i)
  have hu' (i : Fin k) : CountEntire S (u' i) :=
    (countEntire_freeTranslation_iff S hF (z s i) _).mpr (hu i)
  have hv' (i : Fin k) : CountEntire S (v' i) :=
    (countEntire_freeTranslation_iff S hF (z s i) _).mpr (hv s i)
  refine bosonProduct_countMass_sub_le S hF ho hv' hu'
    (clusterProduct_spec S hF ho hv') (clusterProduct_spec S hF ho hu')
    hB (add_nonneg hR (hδ₀ s)) (hδ₀ s) ?_ ?_ ?_
  · intro i
    simpa only [v', countMass_freeTranslation S hF] using hV s i
  · intro i
    simpa only [u', countMass_freeTranslation S hF] using
      (hU i).trans (le_add_of_nonneg_right (hδ₀ s))
  · intro i
    simpa only [v', u', ← map_sub, countMass_freeTranslation S hF] using hδ s i

private theorem tendsto_zero_of_countMass (S : Sectors x.H) {ι : Type*} {l : Filter ι}
    {u : ι → x.H.E} (hu : ∀ s, CountEntire S (u s))
    (hmass : Tendsto (fun s => countMass S 1 (u s)) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using
    squeeze_zero (fun s => norm_nonneg (u s))
      (fun s => norm_le_countMass S le_rfl (hu s)) hmass

/-- Weighted factor approximation controls the difference of the collision
derivation defects uniformly in the translations. -/
theorem tendsto_clusterDefect_sub (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {D : ℝ} (hD : 0 ≤ D) {k : ℕ} {ι : Type*} {l : Filter ι}
    {u : Fin k → x.H.E} {v : ι → Fin k → x.H.E}
    (huE : ∀ i, boundedEnergy x D (u i)) (hu : ∀ i, CountEntire S (u i))
    (hvE : ∀ s i, boundedEnergy x D (v s i)) (hv : ∀ s i, CountEntire S (v s i))
    (hlim : ∀ i (B : ℝ), 1 ≤ B → Tendsto (fun s => countMass S B (v s i - u i)) l (𝓝 0))
    (z : ι → Fin k → Four) :
    Tendsto (fun s => clusterDefect x (z s) (v s) - clusterDefect x (z s) u) l (𝓝 0) := by
  let K := applied x.K.operator
  let a (s : ι) (i : Fin k) := freeTranslation x (z s i) (u i)
  let a' (s : ι) (i : Fin k) := freeTranslation x (z s i) (v s i)
  let w (s : ι) := clusterProduct x (a s)
  let w' (s : ι) := clusterProduct x (a' s)
  have ha (s : ι) (i : Fin k) : CountEntire S (a s i) :=
    (countEntire_freeTranslation_iff S hF (z s i) _).mpr (hu i)
  have ha' (s : ι) (i : Fin k) : CountEntire S (a' s i) :=
    (countEntire_freeTranslation_iff S hF (z s i) _).mpr (hv s i)
  have hwE (s : ι) : boundedEnergy x ((k : ℝ)*D) (w s) :=
    clusterProduct_boundedEnergy S hF ho hD
      (fun i => clusterOrbit_translation_energy (z s i) (huE i)) (ha s)
  have hwE' (s : ι) : boundedEnergy x ((k : ℝ)*D) (w' s) :=
    clusterProduct_boundedEnergy S hF ho hD
      (fun i => clusterOrbit_translation_energy (z s i) (hvE s i)) (ha' s)
  have hw (s : ι) : CountEntire S (w s) :=
    (bosonProduct_countEntire S hF ho (ha s) (clusterProduct_spec S hF ho (ha s))).1
  have hw' (s : ι) : CountEntire S (w' s) :=
    (bosonProduct_countEntire S hF ho (ha' s) (clusterProduct_spec S hF ho (ha' s))).1
  have hcap : 0 ≤ (k : ℝ)*D := mul_nonneg (Nat.cast_nonneg _) hD
  have hProductMass : Tendsto (fun s => countMass S 2 (w' s - w s)) l (𝓝 0) := by
    exact tendsto_translated_clusterProduct_countMass_sub S hF ho (by norm_num) hu hv
      (fun i => hlim i _ (le_trans (by norm_num : (1 : ℝ) ≤ 2)
        (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))))) z
  have hKProductMass : Tendsto (fun s => countMass S 1 (K (w' s) - K (w s))) l (𝓝 0) :=
    tendsto_clusterApplied_countMass_sub S hF h g hr hcap le_rfl hwE hw hwE' hw' (by
      simpa only [mul_one] using hProductMass)
  obtain ⟨_, _, hOutput⟩ := exists_clusterApplied_bound S hF h g hr hcap (B := 1) le_rfl
  have hKProduct : Tendsto (fun s => K (w' s) - K (w s)) l (𝓝 0) :=
    tendsto_zero_of_countMass S (fun s => countEntire_sub S
      (hOutput (w' s) (hwE' s) (hw' s)).2.2.1 (hOutput (w s) (hwE s) (hw s)).2.2.1)
      hKProductMass
  obtain ⟨_, _, hInput⟩ := exists_clusterApplied_bound S hF h g hr hD (B := 1) le_rfl
  have hKu (i : Fin k) : CountEntire S (K (u i)) := (hInput (u i) (huE i) (hu i)).2.2.1
  have hKv (s : ι) (i : Fin k) : CountEntire S (K (v s i)) :=
    (hInput (v s i) (hvE s i) (hv s i)).2.2.1
  let insertK (f : Fin k → x.H.E) (i : Fin k) := Function.update f i (K (f i))
  have hInsertE (f : Fin k → x.H.E) (i : Fin k)
      (hf : ∀ j, CountEntire S (f j)) (hKf : ∀ j, CountEntire S (K (f j))) :
      ∀ j, CountEntire S (insertK f i j) := by
    intro j
    by_cases hj : j = i
    · subst j; simpa only [insertK, Function.update_self] using hKf i
    · simpa only [insertK, Function.update_of_ne hj] using hf j
  have hInsertLim (i j : Fin k) :
      Tendsto (fun s => countMass S ((2 : ℝ)^k*1) (insertK (v s) i j - insertK u i j))
        l (𝓝 0) := by
    have hPow : 1 ≤ (2 : ℝ)^k*1 := by rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hj : j = i
    · subst j
      simp only [insertK, Function.update_self]
      exact tendsto_clusterApplied_countMass_sub S hF h g hr hD hPow
        (fun _ => huE i) (fun _ => hu i) (fun s => hvE s i) (fun s => hv s i)
        (hlim i _ (by linarith))
    · simpa only [insertK, Function.update_of_ne hj] using hlim j _ hPow
  let b (s : ι) (i : Fin k) := freeTranslation x (z s i) (K (u i))
  let b' (s : ι) (i : Fin k) := freeTranslation x (z s i) (K (v s i))
  have hTranslateInsert (f : Fin k → x.H.E) (s : ι) (i : Fin k) :
      (fun j => freeTranslation x (z s j) (insertK f i j)) =
        Function.update (fun j => freeTranslation x (z s j) (f j)) i
          (freeTranslation x (z s i) (K (f i))) := by
    funext j
    by_cases hj : j = i <;> simp [insertK, hj]
  have hInsertTerm (i : Fin k) : Tendsto (fun s =>
      clusterProduct x (Function.update (a' s) i (b' s i)) -
      clusterProduct x (Function.update (a s) i (b s i))) l (𝓝 0) := by
    have hEntire (f : Fin k → x.H.E) (s : ι) (hf : ∀ j, CountEntire S (insertK f i j)) :
        CountEntire S (clusterProduct x (fun j => freeTranslation x (z s j) (insertK f i j))) := by
      have hf' (j : Fin k) : CountEntire S (freeTranslation x (z s j) (insertK f i j)) :=
        (countEntire_freeTranslation_iff S hF (z s j) _).mpr (hf j)
      exact (bosonProduct_countEntire S hF ho hf' (clusterProduct_spec S hF ho hf')).1
    have huIns := hInsertE u i hu hKu
    have hvIns (s : ι) := hInsertE (v s) i (hv s) (hKv s)
    have hh := tendsto_zero_of_countMass S (fun s => countEntire_sub S
      (hEntire (v s) s (hvIns s)) (hEntire u s huIns))
      (tendsto_translated_clusterProduct_countMass_sub S hF ho le_rfl huIns hvIns (hInsertLim i) z)
    simpa only [hTranslateInsert, a, a', b, b'] using hh
  have hTangent : Tendsto (fun s => clusterTangent x (a' s) (b' s) -
      clusterTangent x (a s) (b s)) l (𝓝 0) := by
    simpa only [clusterTangent, Finset.sum_sub_distrib, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hInsertTerm i)
  have hh := hKProduct.sub hTangent
  rw [sub_self] at hh
  refine hh.congr (fun s => ?_)
  change (K (w' s) - K (w s)) -
      (clusterTangent x (a' s) (b' s) - clusterTangent x (a s) (b s)) =
    (K (w' s) - clusterTangent x (a' s) (b' s)) -
      (K (w s) - clusterTangent x (a s) (b s))
  abel

end QG.Scalar.Scattering
