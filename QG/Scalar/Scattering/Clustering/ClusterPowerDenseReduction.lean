import QG.Scalar.Scattering.Clustering.ClusterPowerDense

/-! Extending coherent-power slice decay to the full collision core. -/

noncomputable section

open Filter Function Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Spectral
open QG.Approximation (applied applied_eq)

open private clusterEntireSpace clusterMultilinearValue clusterMultilinearValue_eq from QG.Scalar.Scattering.Clustering.ClusterTangent
open private clusterOrbit_translation_energy from QG.Scalar.Scattering.Clustering.ClusterOrbit
open private exists_clusterApplied_bound from QG.Scalar.Scattering.Clustering.ClusterDefect
open private clusterSlices_finiteCount_iff clusterSlices_countEntire from QG.Scalar.Scattering.Clustering.ClusterSlices

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem clusterPower_translation_finiteCount (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (z : Four) {N : ℕ} {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (freeTranslation x z u) := by
  refine (clusterSlices_finiteCount_iff S hF N _).mpr fun n hn => ?_
  rw [orderedCount_freeTranslation S hF, (clusterSlices_finiteCount_iff S hF N _).mp hu n hn, map_zero]

private def clusterPower_translateEntire (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (z : Four) : clusterEntireSpace S →ₗ[ℂ] clusterEntireSpace S :=
  ((freeTranslation x z).toLinearMap.comp (clusterEntireSpace S).subtype).codRestrict _
    fun u => (countEntire_freeTranslation_iff S hF z _).mpr u.property

private theorem clusterPower_defect_multilinear (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (N : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} (z : Fin k → Four) :
    ∃ M : MultilinearMap ℂ (fun _ : Fin k => clusterPowerSpan S N R) x.H.E,
      ∀ u, M u = clusterDefect x z (fun i => (u i : x.H.E)) := by
  let V := clusterPowerSpan S N R
  let E := (N : ℝ) * (c.hbar * R)
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg N) (mul_nonneg c.quantum.le hR)
  have hBand (u : V) : boundedEnergy x E (u : x.H.E) ∧ finiteCount x N (u : x.H.E) :=
    clusterPowerSpan_support S hF hR u.property
  let L : V →ₗ[ℂ] clusterEntireSpace S :=
    V.subtype.codRestrict _ (fun u => clusterSlices_countEntire S hF (hBand u).2)
  obtain ⟨_, _, hK⟩ := exists_clusterApplied_bound S hF h g hr hE (B := 1) le_rfl
  have hApplied (u : V) : Graph x.K.operator (u : x.H.E) (applied x.K.operator u) ∧
      CountEntire S (applied x.K.operator u) :=
    ⟨(hK u (hBand u).1 (L u).property).1, (hK u (hBand u).1 (L u).property).2.2.1⟩
  let K₀ : V →ₗ[ℂ] x.K.operator.domain := V.subtype.codRestrict _
    (fun u => (hApplied u).1.choose)
  have hK₀ (u : V) : x.K.operator.toFun (K₀ u) = applied x.K.operator u :=
    (applied_eq ⟨(K₀ u).property, rfl⟩).symm
  let K₁ : V →ₗ[ℂ] clusterEntireSpace S :=
    (x.K.operator.toFun.comp K₀).codRestrict _ (fun u => by
      change CountEntire S (x.K.operator.toFun (K₀ u))
      rw [hK₀]
      exact (hApplied u).2)
  let Lz (i : Fin k) := (clusterPower_translateEntire S hF (z i)).comp L
  let Kz (i : Fin k) := (clusterPower_translateEntire S hF (z i)).comp K₁
  let P := clusterMultilinearValue S k
  let Pz := P.compLinearMap Lz
  have hPz (u : Fin k → V) :
      Pz u = clusterProduct x (fun i => freeTranslation x (z i) (u i : x.H.E)) :=
    clusterMultilinearValue_eq S hF ho _
  have hDom (u : Fin k → V) : Pz u ∈ x.K.operator.domain := by
    rw [hPz]
    let a (i : Fin k) := freeTranslation x (z i) (u i : x.H.E)
    have ha (i : Fin k) : CountEntire S (a i) := (Lz i (u i)).property
    have haE (i : Fin k) : boundedEnergy x E (a i) :=
      clusterOrbit_translation_energy (z i) (hBand (u i)).1
    have haN (i : Fin k) : finiteCount x N (a i) :=
      clusterPower_translation_finiteCount S hF (z i) (hBand (u i)).2
    exact g.1 ⟨k*N, (k : ℝ)*E, clusterProduct_boundedEnergy S hF ho hE haE ha,
      clusterProduct_finiteCount S hF ho haN⟩
  refine ⟨x.K.operator.toFun.compMultilinearMap (Pz.codRestrict _ hDom) -
    ∑ i, P.compLinearMap (update Lz i (Kz i)), fun u => ?_⟩
  have hFirst : x.K.operator.toFun (Pz.codRestrict _ hDom u) = applied x.K.operator (Pz u) :=
    (applied_eq ⟨hDom u, rfl⟩).symm
  rw [sub_apply, LinearMap.compMultilinearMap_apply,
    hFirst, hPz, sum_apply, clusterDefect, clusterTangent]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.compLinearMap_apply, clusterMultilinearValue_eq S hF ho]
  apply congrArg (clusterProduct x)
  funext j
  by_cases hj : j = i
  · subst j
    simp only [update_self]
    change freeTranslation x (z i) (x.K.operator.toFun (K₀ (u i))) =
      freeTranslation x (z i) (applied x.K.operator (u i))
    rw [hK₀]
  · rw [update_of_ne hj, update_of_ne hj]
    rfl

private theorem clusterPower_multilinear_mem
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (U : Set E) (V : Submodule ℂ F) {k : ℕ}
    (M : MultilinearMap ℂ (fun _ : Fin k => Submodule.span ℂ U) F)
    (hM : ∀ u, (∀ i, (u i : E) ∈ U) → M u ∈ V)
    (u : Fin k → Submodule.span ℂ U) : M u ∈ V := by
  induction k with
  | zero => exact hM u (fun i => Fin.elim0 i)
  | succ k ih =>
    have hHead (v : Fin k → Submodule.span ℂ U) (hv : ∀ i, (v i : E) ∈ U)
        (w : E) (hw : w ∈ Submodule.span ℂ U) : M.curryLeft ⟨w, hw⟩ v ∈ V := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        rw [MultilinearMap.curryLeft_apply]
        refine hM _ (fun i => Fin.cases ?_ (fun j => ?_) i)
        · simpa only [Fin.cons_zero] using hw
        · simpa only [Fin.cons_succ] using hv j
      | zero =>
        change M.curryLeft 0 v ∈ V
        simpa only [map_zero, zero_apply] using V.zero_mem
      | add a b ha hb ha' hb' =>
        change M.curryLeft (⟨a, ha⟩ + ⟨b, hb⟩) v ∈ V
        rw [map_add, add_apply]
        exact V.add_mem ha' hb'
      | smul a b hb hb' =>
        change M.curryLeft (a • ⟨b, hb⟩) v ∈ V
        rw [map_smul, smul_apply]
        exact V.smul_mem a hb'
    have h := ih (M.curryLeft (u 0)) (fun v hv => hHead v hv (u 0) (u 0).property) (Fin.tail u)
    rwa [MultilinearMap.curryLeft_apply, Fin.cons_self_tail] at h

private def clusterPower_zeroLimits : Submodule ℂ (ℕ → x.H.E) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto f atTop (𝓝 0) at hf
    change Tendsto g atTop (𝓝 0) at hg
    change Tendsto (fun m => f m + g m) atTop (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro z f hf
    change Tendsto f atTop (𝓝 0) at hf
    change Tendsto (fun m => z • f m) atTop (𝓝 0)
    simpa only [smul_zero] using hf.const_smul z

private theorem clusterPowerSpan_decay (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hd : ClusterPowerDecay x S)
    {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {u : Fin k → x.H.E} (hu : ∀ i, u i ∈ clusterPowerSpan S N R)
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j →
      Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) (n : ℕ) :
    Tendsto (fun m => x.F.number.P {(n : ℝ)} (clusterDefect x (y m) u)) atTop (𝓝 0) := by
  choose M hM using fun m => clusterPower_defect_multilinear S hF ho h g hr N hR (y m)
  let A := MultilinearMap.pi (fun m =>
    (x.F.number.P {(n : ℝ)}).toLinearMap.compMultilinearMap (M m))
  have hAll (v : Fin k → clusterPowerSpan S N R)
      (hv : ∀ i, ∃ a ≤ N, ∃ f : Amp, Amplitude f ∧
        (∀ p : Space3, R < ‖p‖ → f p = 0) ∧ (v i : x.H.E) = orderedCount S a (S.expVec f)) :
      A v ∈ clusterPower_zeroLimits := by
    choose a _ f hf hSupp he using hv
    change Tendsto (fun m => x.F.number.P {(n : ℝ)} (M m v)) atTop (𝓝 0)
    simp only [hM, he]
    exact hd a f hf R hR hSupp y hSep n
  have hlim := clusterPower_multilinear_mem _ clusterPower_zeroLimits A hAll (fun i => ⟨u i, hu i⟩)
  change Tendsto (fun m => x.F.number.P {(n : ℝ)} (M m (fun i => ⟨u i, hu i⟩))) atTop (𝓝 0) at hlim
  simpa only [hM] using hlim

/-- Norm convergence under a common finite occupation ceiling gives convergence
in every weighted count mass. -/
theorem tendsto_countMass_sub_of_finiteCount (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {N : ℕ} {v : ℕ → x.H.E} {u : x.H.E} (hv : ∀ m, finiteCount x N (v m))
    (hu : finiteCount x N u) (hlim : Tendsto v atTop (𝓝 u)) (B : ℝ) :
    Tendsto (fun m => countMass S B (v m-u)) atTop (𝓝 0) := by
  have hSum (m : ℕ) : countMass S B (v m-u) =
      ∑ n ∈ Finset.range (N+1), B^n * ‖orderedCount S n (v m-u)‖ := by
    unfold countMass
    refine tsum_eq_sum fun n hn => ?_
    have hn' : N < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    rw [map_sub, (clusterSlices_finiteCount_iff S hF N _).mp (hv m) n hn',
      (clusterSlices_finiteCount_iff S hF N _).mp hu n hn', sub_self, norm_zero, mul_zero]
  simp_rw [hSum]
  have hzero : Tendsto (fun m => v m-u) atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := u))
  have hPoint (n : ℕ) : Tendsto (fun m => B^n * ‖orderedCount S n (v m-u)‖) atTop (𝓝 0) := by
    have hn := ((orderedCount S n).continuous.tendsto 0).comp hzero
    simpa only [Function.comp_def, map_zero, norm_zero, mul_zero] using hn.norm.const_mul (B^n)
  simpa using tendsto_finsetSum (Finset.range (N+1)) (fun n _ => hPoint n)

/-- Compactly supported coherent-power tests suffice for exact output
occupation slice decay on all collision-core inputs. -/
theorem clusterSliceDecay_of_powers (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hd : ClusterPowerDecay x S) : ClusterSliceDecay x := by
  intro k u hu y hSep n
  choose n₀ e huE huN using hu
  let N := ∑ i : Fin k, n₀ i
  let E := ∑ i : Fin k, max 0 (e i)
  let R := E / c.hbar
  let E' := max E ((N : ℝ) * (c.hbar * R))
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hR : 0 ≤ R := div_nonneg hE c.quantum.le
  have hER : E ≤ c.hbar * R := by
    dsimp only [R]
    have he : c.hbar * (E / c.hbar) = E := by field_simp [c.quantum.ne']
    exact he.ge
  have hEnergy (i : Fin k) : boundedEnergy x E (u i) := by
    refine boundedEnergy_mono ((le_max_right 0 (e i)).trans ?_) (huE i)
    exact Finset.single_le_sum (f := fun j => max 0 (e j))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  have hCount (i : Fin k) : finiteCount x N (u i) :=
    finiteCount_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (huN i)
  have hExists (i : Fin k) := mem_closure_iff_seq_limit.mp
    (mem_closure_clusterPowerSpan S hF hER (hEnergy i) (hCount i))
  choose v hv hvLim using hExists
  let w (r : ℕ) (i : Fin k) := v i r
  have hwBand (r : ℕ) (i : Fin k) := clusterPowerSpan_support S hF hR (hv i r)
  have hWeight (i : Fin k) (B : ℝ) :
      Tendsto (fun r => countMass S B (w r i - u i)) atTop (𝓝 0) :=
    tendsto_countMass_sub_of_finiteCount S hF (fun r => (hwBand r i).2) (hCount i) (hvLim i) B
  have hUniform (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ r in atTop, ∀ z : Fin k → Four, ‖clusterDefect x z (w r) - clusterDefect x z u‖ < δ := by
    by_contra hNot
    obtain ⟨φ, hφ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.mp hNot)
    push Not at hBad
    choose z hz using hBad
    have hd' := tendsto_clusterDefect_sub S hF ho h g hr (D := E') (hE.trans (le_max_left _ _))
      (fun i => boundedEnergy_mono (le_max_left _ _) (hEnergy i))
      (fun i => clusterSlices_countEntire S hF (hCount i))
      (fun r i => boundedEnergy_mono (le_max_right _ _) (hwBand (φ r) i).1)
      (fun r i => clusterSlices_countEntire S hF (hwBand (φ r) i).2)
      (fun i B _ => (hWeight i B).comp hφ.tendsto_atTop) z
    obtain ⟨r, hr⟩ := ((Metric.tendsto_nhds.mp hd') δ hδ).exists
    exact (not_lt_of_ge (hz r)) (by simpa only [dist_zero_right] using hr)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hNear⟩ := (hUniform (ε/2) (half_pos hε)).exists
  have hSlice := clusterPowerSpan_decay S hF ho h g hr hd hR (fun i => hv i r) y hSep n
  let P := x.F.number.P {(n : ℝ)}
  filter_upwards [(Metric.tendsto_nhds.mp hSlice) (ε/2) (half_pos hε)] with m hm
  change dist (P (clusterDefect x (y m) u)) 0 < ε
  rw [dist_zero_right] at hm ⊢
  have hCon := (fromSpectral x.F.number).toEvents.contract
    (MeasurableSet.singleton (n : ℝ)) (clusterDefect x (y m) (w r) - clusterDefect x (y m) u)
  change ‖P (clusterDefect x (y m) (w r) - clusterDefect x (y m) u)‖ ≤ _ at hCon
  rw [map_sub] at hCon
  have he := norm_sub_le (P (clusterDefect x (y m) (w r)))
    (P (clusterDefect x (y m) (w r)) - P (clusterDefect x (y m) u))
  rw [sub_sub_cancel] at he
  have hAdd := add_lt_add (show ‖P (clusterDefect x (y m) (w r))‖ < ε/2 from hm)
    (hCon.trans_lt (hNear (y m)))
  rw [add_halves] at hAdd
  exact he.trans_lt hAdd

end QG.Scalar.Scattering
