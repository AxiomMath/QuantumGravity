import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotSpectralSupport

/-! The canonical placement test on the original Fock samples. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.PolygonView
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalAllowedSamples

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The exact two branches of the canonical placement test, on the
complement of the clock particles in the original shell. -/
def RestTest (c : Constants) (R : ℝ) {N : ℕ} (k : Shell N) (σ : Spins N) : Prop :=
  let I := (clockParticles c R k σ)ᶜ
  let h := frequency c ∘ k
  let D := ∑ i ∈ I, h i
  let T := ∑ i ∈ I, rounded (h i)^2/(1+rounded (h i))
  (D ∈ Icc (0.1*R) (6*R) ∧ T ≤ R^(7/10:ℝ) ∧
    (∀ i ∈ I, h i ≤ R^(9/20:ℝ)) ∧ I.card ≤ R^4) ∨
  ∃ m > R^(9/10:ℝ), (I.filter fun i => σ i = sc ∧ h i ∈ Body.hardBand m).card = 8

abbrev Sample (c : Constants) (R : ℝ) {N : ℕ} (k : Shell N) (σ : Spins N) : Prop :=
  goodClock c R k σ ∧ ‖Body.momentum c k‖ ≤ 0.02 * R ∧ RestTest c R k σ

theorem allowed_iff_supported (R : ℝ) (v : x.H.E) :
    allowed x R v ↔ BodyPlacement.Supported x v (fun _ => Sample c R) := Iff.rfl

open private prefixClock from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen

private theorem prefix_compl (odd : Bool) (n : ℕ) :
    (prefixClock odd n)ᶜ = Finset.univ.map (Fin.natAddEmb (16 + scalarCount odd)) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [prefixClock]
    intro i hi
    have hv := congrArg Fin.val hi
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  · intro j
    constructor
    · intro _
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro _
      simp [prefixClock]
      intro i hi
      have hv := congrArg Fin.val hi
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega

/-- The original total momentum adds the full carrier charge and the
residual momentum in the same physical units. -/
theorem inserted_momentum {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} (A : Chart s μ shape) {odd : Bool} {a : Row}
    (ha : a ∈ A.domain odd) {n : ℕ} (k : Shell n) :
    Body.momentum c (insertMomenta c odd (A.momenta a) k) = a.momentum + Body.momentum c k := by
  have hc : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  unfold Body.momentum
  rw [Fin.sum_univ_add, Fin.sum_univ_add, smul_add, smul_add]
  have hTT : c.length • (∑ i : Fin 16,
      insertMomenta c odd (A.momenta a) k (Fin.castAdd n (Fin.castAdd (scalarCount odd) i))) =
        ∑ i : Fin 16, (A.momenta a).1 i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [insertMomenta, smul_smul, hc]
  have hS : c.length • (∑ i : Fin (scalarCount odd),
      insertMomenta c odd (A.momenta a) k (Fin.castAdd n (Fin.natAdd 16 i))) = a.scalar := by
    cases odd
    · have hz : a.scalar = 0 := (A.regular false a ha).2.2.2.2.1
      change c.length • (∑ i : Fin 0, _) = a.scalar
      simp [hz]
    · rw [Finset.smul_sum]
      simp [scalarCount, insertMomenta, smul_smul, hc, Chart.momenta,
        QG.Canonical.PolygonView.coordinates]
      change (Finset.univ : Finset (Fin 1)).card • a.scalar = a.scalar
      rw [Finset.card_univ, Fintype.card_fin, one_nsmul]
  rw [hTT, hS]
  change (∑ i : Fin 16, (A.momenta a).1 i) + a.scalar + _ = _
  rw [show (∑ i : Fin 16, (A.momenta a).1 i) + a.scalar = a.momentum from A.momentum ha]
  simp only [insertMomenta, Fin.addCases_right]

/-- The residual information used by the placement test. The high
witness is the original discrete mass of the residual branch. -/
def TailTest (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) {n : ℕ}
    (k : Shell n) (σ : Spins n) : Prop :=
  EmissionRest.Low c s k ∨ ∃ i : ℕ, threshold s < mass s i ∧
    (Finset.univ.filter fun j => σ j = sc ∧ frequency c (k j) ∈ Body.hardBand (mass s i)).card = 8

theorem residual_tail {s : QG.ScalarModel.BH.IdleLaw.Setting} {b : Radius} {p : Body.Calibration b}
    {initial : ℕ} {e τ C : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n}
    (h : EmissionRest.Allowed c p s initial e τ C k σ) : TailTest c s k σ := by
  rcases h with hLow | ⟨i, _, hMass, hHigh⟩
  · exact Or.inl hLow
  · refine Or.inr ⟨i, hMass, ?_⟩
    have hh : (BodyPlacement.bandLegs c k (Body.hardBand (mass s i))).card = 8 := hHigh.2.2.1
    have hs (j : Fin n) (hj : frequency c (k j) ∈ Body.hardBand (mass s i)) : σ j = sc := by
      apply hHigh.2.1 j
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    rw [← hh]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BodyPlacement.bandLegs]
    exact ⟨And.right, fun hj => ⟨hs j hj, hj⟩⟩

/-- Both canonical residual branches imply the canonical placement rest
test once the actual clock set equals the carrier prefix. -/
theorem inserted_rest {s : QG.ScalarModel.BH.IdleLaw.Setting}
    {odd : Bool} {n : ℕ} {m : CarrierMomenta}
    {k : Shell n} {σ : Spins n} {spin : Fin 16 → Axis × Axis}
    (hClock : clockParticles c (r s.1) (insertMomenta c odd m k) (insertSpins odd spin σ) =
      prefixClock odd n)
    (hRest : TailTest c s k σ) :
    RestTest c (r s.1) (insertMomenta c odd m k) (insertSpins odd spin σ) := by
  unfold RestTest
  rw [hClock, prefix_compl]
  rcases hRest with hLow | ⟨i, hMass, hHigh⟩
  · left
    simp only [Finset.sum_map, Fin.natAddEmb_apply, Function.comp_apply, insertMomenta,
      Fin.addCases_right, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact ⟨hLow.2.1, hLow.2.2.1, fun j hj => by
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
      simpa only [Fin.natAddEmb_apply, insertMomenta, Fin.addCases_right] using hLow.2.2.2 l,
      hLow.1⟩
  · refine Or.inr ⟨mass s i, hMass, ?_⟩
    rw [Finset.filter_map, Finset.card_map]
    have hf (j : Fin n) :
        insertSpins odd spin σ (Fin.natAddEmb (16 + scalarCount odd) j) = σ j :=
      Fin.addCases_right j
    have hk (j : Fin n) :
        insertMomenta c odd m k (Fin.natAddEmb (16 + scalarCount odd) j) = k j :=
      Fin.addCases_right j
    simpa only [Function.comp_apply, hf, hk] using hHigh

private theorem clock_map {N : ℕ} (R : ℝ) (k : Shell N) (σ : Spins N)
    (π : Equiv.Perm (Fin N)) :
    (clockParticles c R (k ∘ π) (σ ∘ π)).map π.toEmbedding = clockParticles c R k σ := by
  unfold clockParticles
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩

private theorem compl_map {N : ℕ} (π : Equiv.Perm (Fin N)) (I : Finset (Fin N)) :
    Iᶜ.map π.toEmbedding = (I.map π.toEmbedding)ᶜ := by
  ext j
  simp only [Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩ ⟨i', hi', h⟩
    exact hi (π.injective h ▸ hi')
  · intro h
    refine ⟨π.symm j, fun hj => h ⟨π.symm j, hj, π.apply_symm_apply j⟩, π.apply_symm_apply j⟩

private theorem filtered_card {N : ℕ} (π : Equiv.Perm (Fin N)) (I L : Finset (Fin N))
    (hI : I.map π.toEmbedding = L) (P Q : Fin N → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ j, P j ↔ Q (π j)) :
    (I.filter P).card = (L.filter Q).card := by
  have hm : (I.filter P).map π.toEmbedding = L.filter Q := by
    rw [← hI]
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, (hPQ i).mp hp⟩
    · rintro ⟨⟨i, hi, rfl⟩, hq⟩
      exact ⟨i, ⟨hi, (hPQ i).mpr hq⟩, rfl⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card hm)

private theorem momentum_perm {N : ℕ} (k : Shell N) (π : Equiv.Perm (Fin N)) :
    Body.momentum c (k ∘ π) = Body.momentum c k :=
  congrArg (c.length • ·) (Equiv.sum_comp π k)

/-- The full test is read on original particle labels and is invariant
under the permutation used to put the clock legs first. -/
theorem sample_perm {N : ℕ} (R : ℝ) (k : Shell N) (σ : Spins N)
    (π : Equiv.Perm (Fin N)) :
    Sample c R (k ∘ π) (σ ∘ π) ↔ Sample c R k σ := by
  let J := clockParticles c R (k ∘ π) (σ ∘ π)
  let K := clockParticles c R k σ
  have hJ : J.map π.toEmbedding = K := clock_map R k σ π
  have hI : Jᶜ.map π.toEmbedding = Kᶜ := by rw [compl_map, hJ]
  have hsum (g : Fin N → ℝ) : (∑ j ∈ Jᶜ, g (π j)) = ∑ j ∈ Kᶜ, g j := by
    rw [← hI, Finset.sum_map]
    rfl
  have hcard : Jᶜ.card = Kᶜ.card := by rw [← hI, Finset.card_map]
  have hcap (g : Fin N → Prop) : (∀ j ∈ Jᶜ, g (π j)) ↔ ∀ j ∈ Kᶜ, g j := by
    rw [← hI]
    exact ⟨fun h _ hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact h i hi, fun h i hi => h _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)⟩
  have hhard (m : ℝ) :
      (Jᶜ.filter fun j => σ (π j) = sc ∧ frequency c (k (π j)) ∈ Body.hardBand m).card =
        (Kᶜ.filter fun j => σ j = sc ∧ frequency c (k j) ∈ Body.hardBand m).card := by
    exact filtered_card π Jᶜ Kᶜ hI _ _ (fun _ => Iff.rfl)
  have hgood : goodClock c R (k ∘ π) (σ ∘ π) ↔ goodClock c R k σ := by
    change (J.filter (fun j => σ (π j) ≠ sc)).card = 16 ∧
        (J.filter (fun j => σ (π j) = sc)).card ≤ 1 ↔
      (K.filter (fun j => σ j ≠ sc)).card = 16 ∧ (K.filter (fun j => σ j = sc)).card ≤ 1
    have hT := filtered_card π J K hJ (fun j => σ (π j) ≠ sc) (fun j => σ j ≠ sc) (fun _ => Iff.rfl)
    have hS := filtered_card π J K hJ (fun j => σ (π j) = sc) (fun j => σ j = sc) (fun _ => Iff.rfl)
    exact and_congr (Iff.of_eq (congrArg (· = 16) hT)) (Iff.of_eq (congrArg (· ≤ 1) hS))
  have hrest : RestTest c R (k ∘ π) (σ ∘ π) ↔ RestTest c R k σ := by
    unfold RestTest
    simp only [Function.comp_apply]
    change (_ ∧ _ ∧ _ ∧ (Jᶜ.card : ℝ) ≤ _) ∨ _ ↔
      (_ ∧ _ ∧ _ ∧ (Kᶜ.card : ℝ) ≤ _) ∨ _
    rw [hsum (fun j => frequency c (k j)),
      hsum (fun j => rounded (frequency c (k j))^2 / (1 + rounded (frequency c (k j)))),
      hcap (fun j => frequency c (k j) ≤ R^(9/20:ℝ)), hcard]
    exact or_congr Iff.rfl (exists_congr fun m => and_congr Iff.rfl (by rw [hhard m]))
  exact and_congr hgood (and_congr (by rw [momentum_perm]) hrest)

/-- Reversing the physical momenta leaves every threshold and count
unchanged and reverses only the signed total momentum. -/
theorem sample_neg {N : ℕ} (R : ℝ) (k : Shell N) (σ : Spins N) :
    Sample c R (-k) σ ↔ Sample c R k σ := by
  have hf : frequency c ∘ (-k) = frequency c ∘ k := by
    funext j
    simp [frequency]
  have hi : clockParticles c R (-k) σ = clockParticles c R k σ := by
    unfold clockParticles
    congr 1
    funext j
    rw [show frequency c ((-k) j) = frequency c (k j) from congrFun hf j]
  have hp : ‖Body.momentum c (-k)‖ = ‖Body.momentum c k‖ := by
    unfold Body.momentum
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, smul_neg, norm_neg]
  unfold Sample goodClock RestTest
  rw [hi, hp, hf]

/-- The low ceiling excludes both types of clock leg at every positive
dyad index. At the boundary dyad the closed scalar band shares an endpoint. -/
theorem low_excludes_clock {s : QG.ScalarModel.BH.IdleLaw.Setting} (hDyad : 0 < s.1)
    {n : ℕ} {k : Shell n} {σ : Spins n} (hLow : EmissionRest.Low c s k) :
    clockParticles c (r s.1) k σ = ∅ := by
  have hr : 1 < r s.1 := by
    unfold r
    exact one_lt_pow₀ (by norm_num) hDyad.ne'
  have h45_54 : r s.1 ^ (9/20 : ℝ) < r s.1 ^ (54/100 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num)
  have h45_80 : r s.1 ^ (9/20 : ℝ) < r s.1 ^ (4/5 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hs : clockGroup (r s.1) (σ i) (frequency c (k i)) := (Finset.mem_filter.mp hi).2
  have hcap := hLow.2.2.2 i
  rcases hs with ⟨_, hTT⟩ | ⟨_, hScalar⟩
  · exact (not_lt_of_ge (hcap.trans h45_80.le)) hTT
  · exact (not_lt_of_ge hScalar.1) (hcap.trans_lt h45_54)

end QG.Scalar.Microscopic.PhysicalAllowedSamples
