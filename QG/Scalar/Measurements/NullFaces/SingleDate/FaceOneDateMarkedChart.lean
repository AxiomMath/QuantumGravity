import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateExteriorSymmetry
/-! The canonical position read respects ordered append and bosonic assembly
on the entire closed physical sector. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector chart)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp_valid)
open private ScreenWord physicalSource positionAmp orderedWave orderedWave_inner chart_word
  momentumClosure momentumSynthesis from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private append_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOrderedAppend
open private dialAmbientPerm dialAmbientPerm_rep from QG.Scalar.Laboratory.Dials.DialOrderedPermutations
open private sectorRep from QG.Boson.Completion
open private ambient_eq ambientWave_rep permuted_product
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem oneDateOrderedWord_rep {n : ℕ} (f : Fin n → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume) :
    sectorRep (orderedWave f hf) =ᵐ[volume] productSector f :=
  ambientWave_rep _ _

private theorem oneDateAppend_word {n m : ℕ} (f : Fin n → Amp) (g : Fin m → Amp)
    (w : Fin (n+m) → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume)
    (hg : ∀ j i, MemLp (fun k => g j k i) 2 volume)
    (hw : ∀ j i, MemLp (fun k => w j k i) 2 volume)
    (hLeft : ∀ j, w (Fin.castAdd m j) = f j)
    (hRight : ∀ j, w (Fin.natAdd n j) = g j) :
    oneDateAppend (orderedWave f hf) (orderedWave g hg) = orderedWave w hw := by
  apply ambient_eq
  filter_upwards [(oneDateAppend_rep _ _).trans
    (append_ae (oneDateOrderedWord_rep f hf) (oneDateOrderedWord_rep g hg)),
    oneDateOrderedWord_rep w hw] with k hk hwk
  rw [hk, hwk]
  funext i
  simp only [addSlot, productSector, Fin.prod_univ_add, hLeft, hRight]

private theorem oneDatePerm_word {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → Amp)
    (hf : ∀ j i, MemLp (fun k => f j k i) 2 volume) :
    dialAmbientPerm π (orderedWave f hf) =
      orderedWave (f ∘ π.symm) (fun j i => hf (π.symm j) i) := by
  apply ambient_eq
  filter_upwards [dialAmbientPerm_rep π (orderedWave f hf),
    (shell_perm_preserving π).quasiMeasurePreserving.ae (oneDateOrderedWord_rep f hf),
    oneDateOrderedWord_rep (f ∘ π.symm) (fun j i => hf (π.symm j) i)] with k hp hk hq
  change sectorRep (orderedWave f hf) (k ∘ π) = productSector f (k ∘ π) at hk
  rw [hp, hq]
  funext i
  rw [hk]
  exact permuted_product f π k i

private abbrev oneDatePhysicalWord {a : ℝ} (ha : 0 < a) {n : ℕ} (u : ScreenWord n) :
    PositionSector n :=
  orderedWave (fun j => physicalSource a (u j)) (fun j => (physicalAmp_valid ha (u j)).1)

private abbrev oneDateSpatialWord {n : ℕ} (u : ScreenWord n) : PositionSector n :=
  orderedWave (fun j => positionAmp (u j)) (fun j i => Lp.memLp ((u j).val i))

private theorem oneDatePhysicalWord_append {a : ℝ} (ha : 0 < a) {n m : ℕ}
    (f : ScreenWord n) (g : ScreenWord m) :
    oneDateAppend (oneDatePhysicalWord ha f) (oneDatePhysicalWord ha g) =
      oneDatePhysicalWord ha (Fin.append f g) := by
  apply oneDateAppend_word
  · intro j
    rw [Fin.append_left]
  · intro j
    rw [Fin.append_right]

private theorem oneDateOnMomentumClosure {a : ℝ} (ha : 0 < a) {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : PositionSector n →L[ℂ] E)
    (h : ∀ w : ScreenWord n, F (oneDatePhysicalWord ha w) = G (oneDatePhysicalWord ha w))
    {u : PositionSector n} (hu : u ∈ momentumClosure ha n) : F u = G u := by
  apply closure_minimal (t := {v | F v = G v}) _ (isClosed_eq F.continuous G.continuous) hu
  rintro _ ⟨q, rfl⟩
  change F (momentumSynthesis ha n q) = G (momentumSynthesis ha n q)
  simp only [momentumSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

/-- Appending physical blocks commutes with the same chart on both closed
momentum sectors. -/
theorem oneDateChart_append {a : ℝ} (ha : 0 < a) {n m : ℕ}
    {u : PositionSector n} {v : PositionSector m}
    (hu : u ∈ momentumClosure ha n) (hv : v ∈ momentumClosure ha m) :
    chart ha (n+m) (oneDateAppend u v) = oneDateAppend (chart ha n u) (chart ha m v) := by
  refine oneDateOnMomentumClosure ha ((chart ha (n+m)).comp (oneDateAppendLeft v))
    ((oneDateAppendLeft (chart ha m v)).comp (chart ha n)) (fun f => ?_) hu
  refine oneDateOnMomentumClosure ha
    ((chart ha (n+m)).comp (oneDateAppendRight (oneDatePhysicalWord ha f)))
    ((oneDateAppendRight (chart ha n (oneDatePhysicalWord ha f))).comp (chart ha m)) (fun g => ?_) hv
  change chart ha (n+m) (oneDateAppend (oneDatePhysicalWord ha f) (oneDatePhysicalWord ha g)) =
    oneDateAppend (chart ha n (oneDatePhysicalWord ha f)) (chart ha m (oneDatePhysicalWord ha g))
  rw [oneDatePhysicalWord_append, chart_word ha, chart_word ha, chart_word ha]
  symm
  change oneDateAppend (oneDateSpatialWord f) (oneDateSpatialWord g) =
    oneDateSpatialWord (Fin.append f g)
  apply oneDateAppend_word
  · intro j
    rw [Fin.append_left]
  · intro j
    rw [Fin.append_right]

private theorem oneDateMomentumMap {a : ℝ} (ha : 0 < a) {n m : ℕ}
    (F : PositionSector n →L[ℂ] PositionSector m)
    (h : ∀ w : ScreenWord n, F (oneDatePhysicalWord ha w) ∈ momentumClosure ha m)
    {u : PositionSector n} (hu : u ∈ momentumClosure ha n) : F u ∈ momentumClosure ha m := by
  apply closure_minimal (t := {v | F v ∈ momentumClosure ha m}) _
    ((LinearMap.range (momentumSynthesis ha m)).isClosed_topologicalClosure.preimage F.continuous) hu
  rintro _ ⟨q, rfl⟩
  change F (momentumSynthesis ha n q) ∈ momentumClosure ha m
  simp only [momentumSynthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

theorem oneDateAppend_mem_momentumClosure {a : ℝ} (ha : 0 < a) {n m : ℕ}
    {u : PositionSector n} {v : PositionSector m}
    (hu : u ∈ momentumClosure ha n) (hv : v ∈ momentumClosure ha m) :
    oneDateAppend u v ∈ momentumClosure ha (n+m) := by
  refine oneDateMomentumMap ha (oneDateAppendLeft v) (fun f => ?_) hu
  refine oneDateMomentumMap ha (oneDateAppendRight (oneDatePhysicalWord ha f)) (fun g => ?_) hv
  change oneDateAppend (oneDatePhysicalWord ha f) (oneDatePhysicalWord ha g) ∈ momentumClosure ha (n+m)
  rw [oneDatePhysicalWord_append]
  apply (LinearMap.range (momentumSynthesis ha (n+m))).le_topologicalClosure
  exact ⟨Finsupp.single (Fin.append f g) 1, by simp [momentumSynthesis]⟩

private theorem oneDateChart_perm {a : ℝ} (ha : 0 < a) {n : ℕ}
    (π : Equiv.Perm (Fin n)) {u : PositionSector n} (hu : u ∈ momentumClosure ha n) :
    chart ha n (dialAmbientPerm π u) = dialAmbientPerm π (chart ha n u) := by
  refine oneDateOnMomentumClosure ha ((chart ha n).comp (dialAmbientPerm π))
    ((dialAmbientPerm π).comp (chart ha n)) (fun f => ?_) hu
  change chart ha n (dialAmbientPerm π (oneDatePhysicalWord ha f)) =
    dialAmbientPerm π (chart ha n (oneDatePhysicalWord ha f))
  rw [oneDatePerm_word]
  change chart ha n (oneDatePhysicalWord ha (f ∘ π.symm)) =
    dialAmbientPerm π (chart ha n (oneDatePhysicalWord ha f))
  rw [chart_word ha, chart_word ha, oneDatePerm_word]
  rfl

theorem oneDateChart_symmetrize {a : ℝ} (ha : 0 < a) {n : ℕ}
    {u : PositionSector n} (hu : u ∈ momentumClosure ha n) :
    chart ha n (oneDatePositionSymmetrize n u) = oneDatePositionSymmetrize n (chart ha n u) := by
  simp only [oneDatePositionSymmetrize, smul_apply, sum_apply, map_smul, map_sum, oneDateChart_perm ha _ hu]

end QG.Scalar.Laboratory
