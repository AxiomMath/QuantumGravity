import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Flow.Composition
import QG.Canonical.CarrierLabels

/-! Smooth variation of all actual starts along a finite history, including
starts on the public size and waiting-time boundaries. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow

variable {c : Constants} {C : Chart c}

theorem x_add {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) : X m (y + z) := by
  have hw : xWeight m (y + z) = xWeight m y + xWeight m z := by
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]
  unfold X
  rw [hw]
  exact Boson.amplitude_add hy hz

theorem x_smul {m : ℕ} {z : Amp} (a : ℝ) (hz : X m z) : X m (a • z) := by
  have hw : xWeight m (a • z) = a • xWeight m z := by
    funext k
    simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (bracket k ^ m) a]
  unfold X
  rw [hw]
  simpa only [Complex.coe_smul] using Boson.amplitude_smul (a : ℂ) hz

theorem coordinates_add {m : ℕ} {y z : Amp} (hy : X m y) (hz : X m z) :
    coordinates m (y + z) = coordinates m y + coordinates m z := by
  funext i
  have h := x_add hy hz
  simp only [coordinates, Pi.add_apply, dite_eq_left (h.1 i),
    dite_eq_left (hy.1 i), dite_eq_left (hz.1 i)]
  apply Lp.ext
  filter_upwards [(h.1 i).coeFn_toLp, Lp.coeFn_add ((hy.1 i).toLp _) ((hz.1 i).toLp _),
    (hy.1 i).coeFn_toLp, (hz.1 i).coeFn_toLp] with k hk hsum h₁ h₂
  rw [hk, hsum, Pi.add_apply, h₁, h₂]
  simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]

theorem coordinates_smul {m : ℕ} {z : Amp} (a : ℝ) (hz : X m z) :
    coordinates m (a • z) = a • coordinates m z := by
  funext i
  have h := x_smul a hz
  simp only [coordinates, Pi.smul_apply, dite_eq_left (h.1 i), dite_eq_left (hz.1 i)]
  apply Lp.ext
  filter_upwards [(h.1 i).coeFn_toLp, Lp.coeFn_smul a ((hz.1 i).toLp _),
    (hz.1 i).coeFn_toLp] with k hk hmul h₁
  rw [hk, hmul, Pi.smul_apply, h₁]
  simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (bracket k ^ m) a]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smoothFamily_kick {f : P → Amp} {O : Set P} (hf : SmoothFamily f O)
    {v : Amp} (hv : SmoothEnergy v) : SmoothFamily (fun p => f p + v) O := by
  refine ⟨fun p hp m => x_add (hf.1 p hp m) (hv m), fun m => ?_⟩
  exact ((hf.2 m).add (contDiffOn_const (c := coordinates m v))).congr
    fun p hp => coordinates_add (hf.1 p hp m) (hv m)

theorem smoothFamily_ray {v : Amp} (hv : SmoothEnergy v) :
    SmoothFamily (fun s : ℝ => s • v) Set.univ := by
  refine ⟨fun s _ m => x_smul s (hv m), fun m => ?_⟩
  exact (contDiffOn_id.smul (contDiffOn_const (c := coordinates m v))).congr
    fun s _ => coordinates_smul s (hv m)

variable [FiniteDimensional ℝ P]

/-- The buffer axiom in Euclidean coordinates gives the very same flow
on a neighbourhood in any finite-dimensional real parameter space. -/
theorem familyBuffer (e : Canonical.Evolution C) {f : P → Amp} {O : Set P} {p : P}
    {δ : ℝ} (hO : IsOpen O) (hp : p ∈ O) (hf : SmoothFamily f O)
    (hs : xNorm 6 (f p) ≤ δ) (hδ : δ ∈ Set.Ioc 0 e.small) :
    Nonempty (Neighbourhood c e.radius e.grad e.lift e.flow f p O δ (e.time / δ)) := by
  let b := (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv
  have hf' : SmoothFamily (f ∘ b.symm) (b.symm ⁻¹' O) :=
    ⟨fun _ h => hf.1 _ h, fun m => (hf.2 m).comp b.symm.contDiff.contDiffOn
      (Set.mapsTo_preimage _ _)⟩
  obtain ⟨N⟩ := e.buffer.near _ _ _ (b p) δ (hO.preimage b.symm.continuous)
    (by simpa using hp) hf' (by simpa using hs) hδ
  refine ⟨⟨b ⁻¹' N.domain, N.openDomain.preimage b.continuous, N.centre, ?_,
    N.size, N.sizeBuffer, N.horizon, N.timeBuffer, ?_, ?_⟩⟩
  · intro u hu
    simpa using N.contained (show b u ∈ N.domain from hu)
  · intro u hu
    simpa using N.equation (b u) hu
  · intro m
    have h : ContDiff ℝ ∞ (fun q : P × ℝ => (b q.1, q.2)) :=
      (b.contDiff.comp contDiff_fst).prodMk contDiff_snd
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (N.planes m).comp (s := (b ⁻¹' N.domain) ×ˢ Set.Ioo (-N.horizon) N.horizon)
        h.contDiffOn (fun _ hq => ⟨hq.1, hq.2⟩)

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 600000 in
/-- Evaluation at any advertised time, including either endpoint. -/
theorem smoothFamily_wait {e : Canonical.Evolution C} {f : P → Amp} {O : Set P} {p : P}
    {δ T : ℝ} (N : Neighbourhood c e.radius e.grad e.lift e.flow f p O δ T)
    {t : ℝ} (ht : |t| ≤ T) : SmoothFamily (fun u => e.flow (f u) t) N.domain := by
  have ht' := N.publicTime ht
  refine ⟨fun u hu => ((N.equation u hu).2.2.1.2 t ⟨ht'.1.le, ht'.2.le⟩).2.1, fun m => ?_⟩
  have hpair : ContDiffOn ℝ ∞ (fun u : P => (u, t)) N.domain :=
    contDiffOn_id.prodMk contDiffOn_const
  exact (N.planes m).comp hpair (fun _ hu => ⟨hu, ht'⟩)

theorem smoothFamily_follow (e : Canonical.Evolution C) {d : History} (hd : Canonical.Regular e d)
    {f : P → Amp} {p : P} (hzero : f p = 0) {O : Set P} (hO : IsOpen O) (hp : p ∈ O)
    (hf : SmoothFamily f O) (i : ℕ) (hi : i ≤ d.length) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ SmoothFamily (fun u => Canonical.follow e (d.take i) (f u)) U := by
  induction i with
  | zero => exact ⟨O, hO, hp, Set.Subset.rfl, hf⟩
  | succ i ih =>
    obtain ⟨U, hU, hu, hsub, hu'⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨_, δ, hδ, hs, ht⟩ := validWaitBounds e hd le_rfl hi
    have hk := smoothFamily_kick hu' (Canonical.CarrierLabels.smoothLabels c d[i].1)
    obtain ⟨N⟩ := familyBuffer e hU hu hk (δ := δ)
      (by simpa [Canonical.restart, hzero, show i < d.length from hi] using hs) hδ
    refine ⟨N.domain, N.openDomain, N.centre, N.contained.trans hsub, ?_⟩
    simpa only [List.take_succ_eq_append_getElem (show i < d.length from hi), followAppendWait,
      waitTime, List.getElem?_eq_getElem (show i < d.length from hi), Option.getD_some] using
      smoothFamily_wait (e := e) N ht

theorem tangentRestarts (e : Canonical.Evolution C) (d : History) (hd : Canonical.Regular e d)
    (z : Label) : Canonical.TangentRestarts e d z := by
  intro i hi
  obtain ⟨_, δ, hδ, hs, ht⟩ := validWaitBounds e hd le_rfl hi
  obtain ⟨U, hU, hu, _, hf⟩ := smoothFamily_follow e hd (p := (0 : ℝ)) (zero_smul ℝ _)
    isOpen_univ (Set.mem_univ _) (smoothFamily_ray (Canonical.CarrierLabels.smoothLabels c z))
    i hi.le
  have hk := smoothFamily_kick hf (Canonical.CarrierLabels.smoothLabels c (d[i]?.getD (0,0)).1)
  obtain ⟨N⟩ := familyBuffer e hU hu hk (δ := δ)
    (by simpa only [zero_smul, Canonical.restart] using hs) hδ
  exact ⟨δ, hδ, hs, ht, ⟨{ N with contained := Set.subset_univ _ }⟩⟩

/-- A one-wait differential on every regular extension gives a linearization along the
whole history. -/
theorem linearizes_of_steps (e : Canonical.Evolution C)
    (hstep : ∀ h a, Canonical.Regular e (h ++ [a]) → ∃ S, StepTransports e h a S) :
    ∃ S : History → Tangent, Canonical.Linearizes e S ∧
      ∀ h, Canonical.Regular e h → ∀ z,
        L2Limit (𝓝[≠] (0 : ℝ)) (fun t => (S h).inverse (historyVariation e h z t))
          (amplitude c.hbar z) :=
  exists_historyTangent e hstep (tangentRestarts e)

end QG.Scalar.Geometry
