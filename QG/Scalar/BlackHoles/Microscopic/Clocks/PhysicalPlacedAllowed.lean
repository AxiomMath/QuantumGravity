import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalAllowedSamples
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

/-! Transport the residual test through the original measured polygon chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.PolygonView
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPlacedAllowed

open PhysicalAllowedSamples
open PhysicalPolygonRead (orderedWave chart_push_ae ordered_sampling chart_factor_pos)
open PhysicalPolygonEmbedding (orderedImage)
open private splitCoordinates splitCoordinates_qmp insert_splitCoordinates split_spins
  ae_eq_prod_of_slices from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private prefixClock from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order} (A : Chart s μ shape)

private theorem tail_measurable {n : ℕ} (σ : Spins n) :
    MeasurableSet {k : Shell n | TailTest c s k σ} := by
  have hm (i : ℕ) : MeasurableSet {k : Shell n | threshold s < mass s i ∧
      (Finset.univ.filter fun j => σ j = sc ∧ frequency c (k j) ∈ Body.hardBand (mass s i)).card = 8} := by
    have hc : Measurable (fun k : Shell n =>
        (Finset.univ.filter fun j => σ j = sc ∧ frequency c (k j) ∈ Body.hardBand (mass s i)).card) := by
      simp_rw [Finset.card_filter]
      apply Finset.measurable_sum
      intro j _
      apply Measurable.ite
      · apply (MeasurableSet.const _).inter
        exact (show Measurable (fun k : Shell n => frequency c (k j)) by
          unfold frequency
          fun_prop) measurableSet_Ioo
      · exact measurable_const
      · exact measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun hc measurable_const)
  have h := (PhysicalPostCut.low_measurable c s n).union (MeasurableSet.iUnion hm)
  convert h using 1
  ext k
  simp [TailTest]

private theorem row_pair_qmp (odd : Bool) :
    Measure.QuasiMeasurePreserving (fun a : Row => (a.frame, a.momentum))
      (rows μ odd) (μ.prod (volume : Measure Space3)) := by
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let rest : Measure (ℝ × Shape41 × Space3) := volume.prod (volume.prod (scalarMeasure odd))
  have h := (measurePreserving_prodAssoc μ (volume : Measure Space3) rest).symm
    MeasurableEquiv.prodAssoc
  exact (Measure.quasiMeasurePreserving_fst (μ := μ.prod (volume : Measure Space3)) (ν := rest)).comp
    h.quasiMeasurePreserving

private def OrderedTest (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting)
    {n : ℕ} (odd : Bool) (σ : Spins n) (q : CarrierMomenta × Shell n) : Prop :=
  ‖Body.momentum c (insertMomenta c odd q.1 q.2)‖ ≤ 0.02 * r s.1 ∧ TailTest c s q.2 σ

private theorem orderedTest_measurable {n : ℕ} (odd : Bool) (σ : Spins n) :
    MeasurableSet {q : CarrierMomenta × Shell n | OrderedTest c s odd σ q} := by
  have hi : Measurable (fun q : CarrierMomenta × Shell n => insertMomenta c odd q.1 q.2) :=
    (ordered_sampling c odd n univ).measurable
  have hm : Measurable (Body.momentum c : Shell (16 + scalarCount odd + n) → Space3) := by
    unfold Body.momentum
    exact (measurable_const (a := c.length)).smul (Finset.measurable_sum _ fun j _ => measurable_pi_apply (X := fun _ : Fin (16 + scalarCount odd + n) => Space3) j)
  exact (measurableSet_le (hm.comp hi).norm measurable_const).inter
    (measurable_snd (tail_measurable (c := c) (s := s) σ))

variable {b : Radius} {p : Body.Calibration b} {initial : ℕ} {e τ C : ℝ}
  {F : Mat3 × Space3 → x.H.E} {g : ℝ → Shape41 → ℂ} {v : x.H.E}

private theorem placed_row_test
    (hF : EmissionSpace.Residual x p s μ initial e τ C F)
    (hv : EmissionSpace.Placed x A g F v) (odd : Bool) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ n, ∀ᵐ k : Shell n ∂volume,
      ∀ σ spin, orderedWave odd n v (A.momenta a) k σ spin ≠ 0 →
        OrderedTest c s odd σ (A.momenta a,k) := by
  filter_upwards [(row_pair_qmp (μ := μ) odd).ae hF.2, hv.2 odd] with a ha hw hd n
  filter_upwards [ha n, hw hd n] with k hk hWave σ spin hne
  have hNonzero : x.F.wave n (F (a.frame,a.momentum)) k σ ≠ 0 := by
    intro hz
    have he := hWave σ spin
    rw [hz, mul_zero, smul_zero] at he
    exact hne ((smul_eq_zero.mp he).resolve_left (chart_factor_pos (c := c) A hd n).ne')
  have h := hk σ hNonzero
  exact ⟨by change ‖Body.momentum c (insertMomenta c odd (A.momenta a) k)‖ ≤ _
            rw [inserted_momentum A hd]
            exact h.2.1, residual_tail h.2.2⟩

private def OrderedCheck (odd : Bool) (n : ℕ) (v : x.H.E)
    (k : Shell (16 + scalarCount odd + n)) : Prop :=
  let q := splitCoordinates c odd n k
  q.1 ∈ A.momenta '' A.domain odd → ∀ (σ : Spins n) (spin : Fin 16 → Axis × Axis),
    x.F.wave (16 + scalarCount odd + n) v k (insertSpins odd spin σ) ≠ 0 →
      OrderedTest c s odd σ q

private theorem placed_ordered_check
    (hF : EmissionSpace.Residual x p s μ initial e τ C F)
    (hv : EmissionSpace.Placed x A g F v) (odd : Bool) (n : ℕ) :
    ∀ᵐ k ∂volume, OrderedCheck A odd n v k := by
  let : SFinite (scalarMeasure odd) := by cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let : SFinite (momenta odd) := by unfold momenta; infer_instance
  let t := A.momenta '' A.domain odd
  let m := (momenta odd).restrict t
  have ht : MeasurableSet t := (A.measurable odd).1
  have hpush := chart_push_ae A (placed_row_test A hF hv odd)
  have hslices : ∀ᵐ q ∂m, ∀ᵐ k : Shell n ∂volume,
      ∀ σ spin, orderedWave odd n v q k σ spin ≠ 0 → OrderedTest c s odd σ (q,k) := by
    filter_upwards [hpush, ae_restrict_mem ht] with q hq hmem
    have he : A.momenta (A.read odd q) = q := A.rightInverse odd hmem
    simpa only [he] using hq n
  have hpair (σ : Spins n) (spin : Fin 16 → Axis × Axis) :
      ∀ᵐ q : CarrierMomenta × Shell n ∂m.prod volume,
        orderedWave odd n v q.1 q.2 σ spin ≠ 0 → OrderedTest c s odd σ q := by
    let w : CarrierMomenta × Shell n → ℂ := fun q => orderedWave odd n v q.1 q.2 σ spin
    have hw : AEMeasurable w (m.prod volume) :=
      ((x.F.valid _ v).1 (insertSpins odd spin σ)).aestronglyMeasurable.aemeasurable
        |>.comp_quasiMeasurePreserving (ordered_sampling c odd n t)
    let bad : Set (CarrierMomenta × Shell n) := {q | OrderedTest c s odd σ q}ᶜ
    have hb : MeasurableSet bad := (orderedTest_measurable (c := c) (s := s) odd σ).compl
    have hzero : bad.indicator w =ᵐ[m.prod volume] fun _ => 0 := by
      apply ae_eq_prod_of_slices (hw.indicator hb) aemeasurable_const
      filter_upwards [hslices] with q hq
      filter_upwards [hq] with k hk
      by_cases hTest : OrderedTest c s odd σ (q,k)
      · exact indicator_of_notMem (by simpa [bad] using hTest) _
      · exact (indicator_of_mem (by exact hTest) _).trans (not_ne_iff.mp fun hn => hTest (hk σ spin hn))
    filter_upwards [hzero] with q hq hn
    by_contra hTest
    exact hn ((indicator_of_mem (show q ∈ bad from hTest) w).symm.trans hq)
  have hall : ∀ᵐ q : CarrierMomenta × Shell n ∂((momenta odd).restrict t).prod volume,
      ∀ σ spin, orderedWave odd n v q.1 q.2 σ spin ≠ 0 → OrderedTest c s odd σ q :=
    ae_all_iff.mpr fun σ => ae_all_iff.mpr fun spin => hpair σ spin
  rw [Measure.restrict_prod_eq_prod_univ] at hall
  have hp := (ae_restrict_iff' (ht.prod MeasurableSet.univ)).mp hall
  filter_upwards [(splitCoordinates_qmp c odd n).ae hp] with k hk hmem σ spin hn
  have hTest := hk (show splitCoordinates c odd n k ∈ t ×ˢ (univ : Set (Shell n)) from
    ⟨hmem, trivial⟩) σ spin
  apply hTest
  simpa only [orderedWave, insert_splitCoordinates] using hn

private def AlignedCover {N : ℕ} (k : Shell N) (σ : Spins N) : Prop :=
  ∃ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
    (splitCoordinates c odd n ((k ∘ π) ∘ Fin.cast hN)).1 ∈ A.momenta '' A.domain odd ∧
    clockParticles c (r s.1) ((k ∘ π) ∘ Fin.cast hN) ((σ ∘ π) ∘ Fin.cast hN) = prefixClock odd n ∧
    ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis),
      (σ ∘ π) ∘ Fin.cast hN = insertSpins odd τ j

private theorem alignedCover_of_prefix {N : ℕ} {k : Shell N} {σ : Spins N} {a : Row}
    (odd : Bool) (ha : a ∈ A.domain odd) (index : Fin (16 + scalarCount odd) ↪ Fin N)
    (hLeg : ∀ j : Fin 16, σ (index (Fin.castAdd (scalarCount odd) j)) ≠ sc ∧
      c.length • k (index (Fin.castAdd (scalarCount odd) j)) = (A.momenta a).1 j)
    (hScalar : ∀ j : Fin (scalarCount odd), σ (index (Fin.natAdd 16 j)) = sc ∧
      c.length • k (index (Fin.natAdd 16 j)) = a.scalar)
    (hEven : odd = false → a.scalar = 0)
    (hIndices : {j | j ∈ clockParticles c (r s.1) k σ} = range index) :
    AlignedCover (c := c) A k σ := by
  have hn : 16 + scalarCount odd ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective index index.injective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd n) index
    (Fin.castAdd_injective _ _) index.injective
  refine ⟨odd, n, rfl, π, ?_, ?_, ?_⟩
  · have hq : (splitCoordinates c odd n (k ∘ π)).1 = A.momenta a := by
      apply Prod.ext
      · funext j
        change c.length • k (π (Fin.castAdd n (Fin.castAdd (scalarCount odd) j))) = _
        rw [hπ]
        exact (hLeg j).2
      · change (if h : 0 < scalarCount odd then c.length •
            k (π (Fin.castAdd n (Fin.natAdd 16 ⟨0,h⟩))) else 0) = a.scalar
        split
        · rw [hπ]
          exact (hScalar _).2
        · cases odd
          · exact (hEven rfl).symm
          · contradiction
    exact ⟨a, ha, hq.symm⟩
  · ext j
    have he : j ∈ clockParticles c (r s.1) ((k ∘ π) ∘ Fin.cast rfl)
        ((σ ∘ π) ∘ Fin.cast rfl) ↔ π j ∈ clockParticles c (r s.1) k σ := by
      simp [clockParticles]
    rw [he]
    rw [show (π j ∈ clockParticles c (r s.1) k σ) ↔ π j ∈ range index from
      Set.ext_iff.mp hIndices (π j)]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, π.injective ((hπ i).trans hi)⟩
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i, (hπ i).symm⟩
  · change ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis), σ ∘ π = insertSpins odd τ j
    exact split_spins (σ ∘ π) (fun j => by simpa [hπ] using (hLeg j).1)
      (fun j => by simpa [hπ] using (hScalar j).1)

private theorem occupied_alignedCover {N : ℕ} {k : Shell N} {σ : Spins N}
    (h : Occupied A c k σ) : AlignedCover (c := c) A k σ := by
  obtain ⟨i, l, a, ha, ht, hl, hIndices⟩ := h
  cases l with
  | none =>
    exact alignedCover_of_prefix A false ha i ht (fun j => j.elim0) (fun _ => hl)
      (by
        ext j
        exact (Set.ext_iff.mp hIndices j).trans (or_iff_left (by simp)))
  | some l =>
    have hne : l ∉ range i := fun ⟨j, he⟩ => (ht j).1 (he.symm ▸ hl.1)
    let index : Fin (16 + scalarCount true) ↪ Fin N :=
      ⟨Fin.snoc i l, Fin.snoc_injective_iff.mpr ⟨i.injective, hne⟩⟩
    refine alignedCover_of_prefix A true ha index ?_ ?_ (by simp) ?_
    · intro j
      change σ (Fin.snoc (α := fun _ => Fin N) i l j.castSucc) ≠ sc ∧
        c.length • k (Fin.snoc (α := fun _ => Fin N) i l j.castSucc) = (A.momenta a).1 j
      simpa only [Fin.snoc_castSucc] using ht j
    · intro j
      change Fin 1 at j
      have hj : Fin.natAdd 16 j = Fin.last 16 := by
        rw [Subsingleton.elim j (0 : Fin 1)]
        rfl
      change σ (Fin.snoc (α := fun _ => Fin N) i l (Fin.natAdd 16 j)) = sc ∧
        c.length • k (Fin.snoc (α := fun _ => Fin N) i l (Fin.natAdd 16 j)) = a.scalar
      simpa only [hj, Fin.snoc_last] using hl

    · rw [hIndices]
      ext j
      constructor
      · rintro (⟨l', rfl⟩ | h)
        · refine ⟨l'.castSucc, ?_⟩
          change Fin.snoc (α := fun _ => Fin N) i l l'.castSucc = i l'
          simp only [Fin.snoc_castSucc]
        · have e : l = j := Option.some.inj h
          refine ⟨Fin.last 16, ?_⟩
          change Fin.snoc (α := fun _ => Fin N) i l (Fin.last 16) = j
          rw [Fin.snoc_last, e]
      · rintro ⟨l', rfl⟩
        refine Fin.lastCases ?_ (fun i' => ?_) l'
        · right
          change some l = some (Fin.snoc (α := fun _ => Fin N) i l (Fin.last 16))
          rw [Fin.snoc_last]
        · left
          refine ⟨i', ?_⟩
          change i i' = Fin.snoc (α := fun _ => Fin N) i l i'.castSucc
          simp only [Fin.snoc_castSucc]

private theorem occupied_goodClock {N : ℕ} {k : Shell N} {σ : Spins N}
    (h : Occupied A c k σ) : goodClock c (r s.1) k σ := by
  obtain ⟨i, l, a, _, hLeg, hScalar, hIndices⟩ := h
  let I := clockParticles c (r s.1) k σ
  have scalar (j : Fin N) (hj : l = some j) : σ j = sc := by
    subst l
    exact hScalar.1
  have idx (j : Fin N) : j ∈ I ↔ j ∈ range i ∨ l = some j := Set.ext_iff.mp hIndices j
  have hTT : I.filter (fun j => σ j ≠ sc) = Finset.univ.map i := by
    ext j
    rw [Finset.mem_filter, idx, Finset.mem_map]
    constructor
    · rintro ⟨⟨j', rfl⟩ | hl, hSpin⟩
      · exact ⟨j', Finset.mem_univ _, rfl⟩
      · exact (hSpin (scalar j hl)).elim
    · rintro ⟨j', _, rfl⟩
      exact ⟨Or.inl ⟨j', rfl⟩, (hLeg j').1⟩
  have hScalarIndex (j : Fin N) (hj : j ∈ I.filter fun j => σ j = sc) : l = some j := by
    obtain ⟨hi, hSpin⟩ := Finset.mem_filter.mp hj
    rcases (idx j).1 hi with ⟨j', rfl⟩ | he
    · exact ((hLeg j').1 hSpin).elim
    · exact he
  change (I.filter fun j => σ j ≠ sc).card = 16 ∧ (I.filter fun j => σ j = sc).card ≤ 1
  refine ⟨by rw [hTT, Finset.card_map, Finset.card_univ, Fintype.card_fin], ?_⟩
  exact Finset.card_le_one_iff.mpr fun hj hj' =>
    Option.some.inj ((hScalarIndex _ hj).symm.trans (hScalarIndex _ hj'))

private theorem ordered_check_all
    (hF : EmissionSpace.Residual x p s μ initial e τ C F)
    (hv : EmissionSpace.Placed x A g F v) (N : ℕ) :
    ∀ᵐ k : Shell N ∂volume,
      ∀ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
        OrderedCheck A odd n v ((k ∘ π) ∘ Fin.cast hN) := by
  apply ae_all_iff.mpr
  intro odd
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro hN
  subst N
  apply ae_all_iff.mpr
  intro π
  exact (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (placed_ordered_check A hF hv odd n)

/-- The registered clock group in a placed generator determines its
actual residual index set after permutation. The original residual
momentum and low or high tests pass to the canonical allowed test. -/
theorem placed_allowed (hF : EmissionSpace.Residual x p s μ initial e τ C F)
    (hv : EmissionSpace.Placed x A g F v) : allowed x (r s.1) v := by
  apply (allowed_iff_supported _ _).mpr
  intro N
  have hSym : ∀ᵐ k : Shell N ∂volume, ∀ (π : Equiv.Perm (Fin N)) σ,
      x.F.wave N v (k ∘ π) (σ ∘ π) = x.F.wave N v k σ :=
    ae_all_iff.mpr fun π => (x.F.valid N v).2.1 π
  have hOcc : ∀ᵐ k : Shell N ∂volume, ∀ (π : Equiv.Perm (Fin N)) σ,
      x.F.wave N v (k ∘ π) σ ≠ 0 → Occupied A c (k ∘ π) σ :=
    ae_all_iff.mpr fun π => (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (hv.1 N)
  filter_upwards [hv.1 N, ordered_check_all A hF hv N, hSym, hOcc] with k hok hCheck hSym hOcc σ hn
  obtain ⟨odd, n, hN, π, hm, hc, j, spin, hSpin⟩ := occupied_alignedCover A (hok σ hn)
  subst N
  change σ ∘ π = insertSpins odd spin j at hSpin
  change (splitCoordinates c odd n (k ∘ π)).1 ∈ A.momenta '' A.domain odd at hm
  change clockParticles c (r s.1) (k ∘ π) (σ ∘ π) = prefixClock odd n at hc
  have hn' : x.F.wave (16 + scalarCount odd + n) v (k ∘ π) (σ ∘ π) ≠ 0 :=
    fun hz => hn ((hSym π σ).symm.trans hz)
  have ht := hCheck odd n rfl π hm j spin (hSpin ▸ hn')
  let q := splitCoordinates c odd n (k ∘ π)
  have hRebuild : insertMomenta c odd q.1 q.2 = k ∘ π := insert_splitCoordinates c odd n _
  apply (sample_perm (r s.1) k σ π).mp
  refine ⟨occupied_goodClock A (hOcc π (σ ∘ π) hn'), ?_, ?_⟩
  · rw [← hRebuild]
    exact ht.1
  · rw [hSpin, ← hRebuild] at hc ⊢
    exact inserted_rest hc ht.2

end QG.Scalar.Microscopic.PhysicalPlacedAllowed
