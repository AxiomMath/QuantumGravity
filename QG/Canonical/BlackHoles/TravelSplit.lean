import QG.Recognition.Total
import QG.Canonical.BlackHoles.Aperture

/-! Separate the ordinary chart-band Fock factor from the entire optical complement before
applying the travelling cuts. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Classical

namespace QG.Canonical.ReleasedColumn
open QG.ScalarModel QG.ScalarModel.BH

/-- The fixed physical-frequency chart of one dyad, in the original momentum coordinates. -/
def travelChart (c : Constants) (j : ℕ) : Set Space3 :=
  {k | r j * frequency c k ∈ plateau (r j) 16}

/-- Fock extension by vacuum outside the chart, in every occupation and species. -/
def chartSupported {c : Constants} (x : Realized c) (j : ℕ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k : Shell n ∂volume, (∃ i : Fin n, k i ∉ travelChart c j) → x.F.wave n v k = 0

/-- A physical Fock split of the full optical output and a home for all its
spectators with the original spatial multiplicity. The coordinate change
itself follows from the Gram identities of the three supplied splits. -/
structure TravelSplit {c : Constants} (x : Realized c) (j : ℕ) (S : Split x.H x.H x.H) where
  other : Hilbert
  band : Hilbert
  optical : Split other band x.H
  enlarged : Split x.H other x.H
  insert : Iso band x.H
  bandRange : Set.range insert = {v | chartSupported x j v}
  vacuum : x.F.o ∈ Set.range insert
  weyl : ∀ g : Amp, Amplitude g →
    (∀ᵐ k ∂volume, k ∉ travelChart c j → g k = 0) →
    ∃ W : Op band, optical.right.pull W = unitaryOp (x.F.D g) ∧
      ∀ v, insert (W v) = x.F.D g (insert v)
  mateBand : ∀ v,
    x.θ.boundary.symmetry.mate (S.right.pull (projector insert) v) =
      S.right.pull (projector insert) (x.θ.boundary.symmetry.mate v)

variable {A H K : Hilbert}

private theorem pairTotal (S : Split A H K) :
    Recognition.Total (fun p : A.E × H.E => S.pair p.1 p.2) := by
  apply (Recognition.totalSpan _).mpr
  apply S.full.mono
  apply Submodule.span_mono
  rintro _ ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩

private def withLeft (S : Split A H K) (a : A.E) : Between H K :=
  let L : H.E →ₗ[ℂ] K.E :=
    { toFun := S.pair a
      map_add' := fun u v => Recognition.eqByTotal (pairTotal S) fun p => by
        simp only [S.inner, inner_add_right, mul_add]
      map_smul' := fun z u => Recognition.eqByTotal (pairTotal S) fun p => by
        simp only [RingHom.id_apply, S.inner, inner_smul_right]
        ring }
  L.mkContinuous ‖a‖ fun v => le_of_eq <| by
    change ‖S.pair a v‖ = _
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), S.inner, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

namespace TravelSplit

variable {c : Constants} {x : Realized c} {j : ℕ} {S : Split x.H x.H x.H}
variable (T : TravelSplit x j S)

private def sourcePair (p : x.H.E × T.other.E × T.band.E) : x.H.E :=
  S.pair p.1 (T.optical.pair p.2.1 p.2.2)

private def targetPair (p : x.H.E × T.other.E × T.band.E) : x.H.E :=
  S.pair (T.enlarged.pair p.1 p.2.1) (T.insert p.2.2)

private theorem sourceTotal : Recognition.Total T.sourcePair := by
  apply (Recognition.totalSpan _).mpr
  let D := Submodule.span ℂ (Set.range T.sourcePair)
  change Dense (D : Set x.H.E)
  apply Dense.of_closure
  apply S.full.mono
  rw [← Submodule.topologicalClosure_coe]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, v, rfl⟩
  let W := withLeft S a
  change W v ∈ D.topologicalClosure
  have h : {z | ∃ b t, z = T.optical.pair b t} ⊆
      (D.topologicalClosure.comap W.toLinearMap : Set x.H.E) := by
    rintro _ ⟨b, t, rfl⟩
    exact D.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (a,b,t)))
  exact closure_minimal (Submodule.span_le.mpr h)
    (D.isClosed_topologicalClosure.preimage W.continuous) (T.optical.full v)

private theorem sameGram : Matrix.gram ℂ T.sourcePair = Matrix.gram ℂ T.targetPair := by
  ext p q
  simp only [Matrix.gram_apply, sourcePair, targetPair, S.inner, T.optical.inner,
    T.enlarged.inner, LinearIsometry.inner_map_map, mul_assoc]

/-- The single regrouping on the full placement carrier, including entangled inputs. -/
def regroup : Iso x.H x.H :=
  (Finsupp.linearCombination ℂ T.targetPair).extendOfIsometry T.sourceTotal
    (fun f => (Registration.combination_norm T.sameGram f).symm)

theorem onPair (a : x.H.E) (b : T.other.E) (t : T.band.E) :
    T.regroup (S.pair a (T.optical.pair b t)) =
      S.pair (T.enlarged.pair a b) (T.insert t) := by
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ T.targetPair) T.sourceTotal
    (fun f => (Registration.combination_norm T.sameGram f).symm) (Finsupp.single (a,b,t) 1)
  simpa only [Finsupp.linearCombination_single, one_smul, sourcePair, targetPair, regroup] using h

theorem spatialSpectator (A : Op x.H) (v : x.H.E) :
    T.regroup (S.left.pull A v) = S.left.pull (T.enlarged.left.pull A) (T.regroup v) := by
  have h : T.regroup.toContinuousLinearMap.comp (S.left.pull A) =
      (S.left.pull (T.enlarged.left.pull A)).comp T.regroup.toContinuousLinearMap := by
    apply Recognition.onTotal T.sourceTotal
    rintro ⟨a, b, t⟩
    simp only [sourcePair, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      S.first, T.onPair, T.enlarged.first]
  exact DFunLike.congr_fun h v

theorem opticalSpectator (A : Op T.other) (v : x.H.E) :
    T.regroup (S.right.pull (T.optical.left.pull A) v) =
      S.left.pull (T.enlarged.right.pull A) (T.regroup v) := by
  have h : T.regroup.toContinuousLinearMap.comp (S.right.pull (T.optical.left.pull A)) =
      (S.left.pull (T.enlarged.right.pull A)).comp T.regroup.toContinuousLinearMap := by
    apply Recognition.onTotal T.sourceTotal
    rintro ⟨a, b, t⟩
    simp only [sourcePair, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      S.second, T.optical.first, T.onPair, S.first, T.enlarged.second]
  exact DFunLike.congr_fun h v

theorem onTravel (W : Op T.band) (U : Op x.H)
    (hU : ∀ t, T.insert (W t) = U (T.insert t)) (v : x.H.E) :
    T.regroup (S.right.pull (T.optical.right.pull W) v) = S.right.pull U (T.regroup v) := by
  have h : T.regroup.toContinuousLinearMap.comp (S.right.pull (T.optical.right.pull W)) =
      (S.right.pull U).comp T.regroup.toContinuousLinearMap := by
    apply Recognition.onTotal T.sourceTotal
    rintro ⟨a, b, t⟩
    simp only [sourcePair, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      S.second, T.optical.second, T.onPair, hU]
  exact DFunLike.congr_fun h v

theorem bandWeyl (g : Amp) (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, k ∉ travelChart c j → g k = 0) (v : x.H.E) :
    T.regroup (S.right.pull (unitaryOp (x.F.D g)) v) =
      S.right.pull (unitaryOp (x.F.D g)) (T.regroup v) := by
  obtain ⟨W, hW, hU⟩ := T.weyl g hg hs
  nth_rw 1 [← hW]
  exact T.onTravel W (unitaryOp (x.F.D g)) hU v

theorem bandProjection (v : x.H.E) :
    S.right.pull (projector T.insert) (T.regroup v) = T.regroup v := by
  have h : (S.right.pull (projector T.insert)).comp T.regroup.toContinuousLinearMap =
      T.regroup.toContinuousLinearMap := by
    apply Recognition.onTotal T.sourceTotal
    rintro ⟨a, b, t⟩
    simp only [sourcePair, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      T.onPair, S.second]
    have ht : projector T.insert (T.insert t) = T.insert t := by
      change T.insert (T.insert.toContinuousLinearMap.adjoint (T.insert t)) = T.insert t
      exact congrArg T.insert (DFunLike.congr_fun T.insert.adjoint_comp_self t)
    rw [ht]
  exact DFunLike.congr_fun h v

theorem mateProjection (v : x.H.E) :
    S.right.pull (projector T.insert) (x.θ.boundary.symmetry.mate (T.regroup v)) =
      x.θ.boundary.symmetry.mate (T.regroup v) := by
  rw [← T.mateBand, T.bandProjection]

/-- On the specified optical vectors, modulation is the physical ordinary
unitary applied only to the native travelling factor. The equality is on
the original carrier before moving any spectator. -/
def modulates (U : Unitary x.H x.H) (before after : x.H.E → x.H.E) : Prop :=
  ∃ W : Unitary T.band T.band,
    (∀ t, T.insert (W t) = U (T.insert t)) ∧
    ∀ v, after v = T.optical.right.pull (unitaryOp W) (before v)

theorem modulationOnPair {U : Unitary x.H x.H} {before after : x.H.E → x.H.E}
    (h : T.modulates U before after) (a v : x.H.E) :
    T.regroup (S.pair a (after v)) =
      S.right.pull (unitaryOp U) (T.regroup (S.pair a (before v))) := by
  obtain ⟨W, hW, h⟩ := h
  rw [h v, ← S.second]
  exact T.onTravel (unitaryOp W) (unitaryOp U) hW _

theorem modulationOnCarrier {U : Unitary x.H x.H} {before after : Op x.H}
    (h : T.modulates U before after) (v : x.H.E) :
    T.regroup (S.right.pull after v) =
      S.right.pull (unitaryOp U) (T.regroup (S.right.pull before v)) := by
  have hh : T.regroup.toContinuousLinearMap.comp (S.right.pull after) =
      (S.right.pull (unitaryOp U)).comp
        (T.regroup.toContinuousLinearMap.comp (S.right.pull before)) := by
    apply Recognition.onTotal (pairTotal S)
    rintro ⟨a, v⟩
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      S.second] using T.modulationOnPair h a v
  exact DFunLike.congr_fun hh v

/-- In the full post-optical output, the ordinary chart Weyls are the actual
travelling-arm Weyls. The four other outputs and the purifying multiplicity
act entirely in the complementary factor. -/
def respects {P : Hilbert} (R : ℝ) (arms : Fin 5 → Channel x.H x.H)
    (purifying : Channel x.H P) : Prop :=
  (∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∉ travelChart c j → g k = 0) →
    (arms 0).pull (unitaryOp (x.F.D g)) = unitaryOp (x.F.D g)) ∧
  (∀ i, i ≠ 0 → ∀ U, (arms i).pull U ∈ Set.range T.optical.left.pull) ∧
  (∀ U, purifying.pull U ∈ Set.range T.optical.left.pull) ∧
  (∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0) →
    isometry T.regroup (S.right.pull (unitaryOp (x.F.D g))) =
      S.right.pull ((arms 0).pull (unitaryOp (x.F.D g))))

/-- Any actual complement observable can be read after regrouping on the left
alone. This applies to each of the other four arms and to the purifier. -/
theorem retainsObservable {A : Op x.H} (hA : A ∈ Set.range T.optical.left.pull) :
    ∃ C : Op T.other, ∀ v : x.H.E, T.regroup (S.right.pull A v) =
      S.left.pull (T.enlarged.right.pull C) (T.regroup v) := by
  obtain ⟨C, rfl⟩ := hA
  exact ⟨C, T.opticalSpectator C⟩

end TravelSplit

end QG.Canonical.ReleasedColumn
