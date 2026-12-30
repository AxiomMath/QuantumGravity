import QG.Scalar.Scattering.Delay.DelayMaskAdjoints
import QG.Boson.Diagonal

/-! The exact logarithmic pieces are orthogonal projections on physical Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

private theorem delayEnergy_perm (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : Shell n) : energy c (k ∘ σ) = energy c k := by
  unfold energy
  have h := (Boson.ShellObservable.charge c.hbar).perm n σ k
  change freeTotal c.hbar (k ∘ σ) = freeTotal c.hbar k at h
  rw [h]

private theorem delayFastLegs_perm (c : Constants) (W : Windows) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    (fastLegs c W (k ∘ σ)).map σ.toEmbedding = fastLegs c W k := by
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, fastLegs, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi, fun h => ⟨σ.symm j, by simpa using h, σ.apply_symm_apply j⟩⟩

private theorem delayFastLegs_filter_perm (c : Constants) (W : Windows) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) (P : Fin n → Prop) [DecidablePred P] :
    ((fastLegs c W (k ∘ σ)).filter (P ∘ σ)).map σ.toEmbedding =
      (fastLegs c W k).filter P := by
  rw [← delayFastLegs_perm c W σ k]
  ext j
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨i, ⟨hi, hP⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hP⟩
  · rintro ⟨⟨i, hi, rfl⟩, hP⟩
    exact ⟨i, ⟨hi, hP⟩, rfl⟩

private theorem delayWindow_perm_forward (c : Constants) (W : Windows) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) (hk : k ∈ windowSet c W n) :
    k ∘ σ ∈ windowSet c W n := by
  simp only [windowSet, mem_ofPred_eq, delayEnergy_perm c σ k, Function.comp_apply] at hk ⊢
  obtain ⟨hn, hE, hratio, hmax, ⟨b₁, b₂, hb₁, hb₂, hb⟩, ha⟩ := hk
  refine ⟨hn, hE, hratio, fun i => hmax (σ i), ⟨b₁, b₂, hb₁, hb₂, ?_⟩, ?_⟩
  · intro i hi
    apply hb (σ i)
    rw [← delayFastLegs_perm c W σ k]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  · obtain ⟨a₁, a₂, ha₁, ha₂, hsum, h₁, h₂⟩ := ha
    refine ⟨a₁, a₂, ha₁, ha₂, ?_, ?_, ?_⟩
    · rw [← delayFastLegs_perm c W σ k, Finset.sum_map] at hsum
      exact hsum
    · have he := congrArg Finset.card (delayFastLegs_filter_perm c W σ k
        (fun i => |legEnergy c (k i) - a₁| ≤ spacing n ^ 2 * Real.log (Real.exp 1 + n)))
      rw [Finset.card_map] at he
      simp only [Function.comp_def] at he ⊢
      rw [he]
      exact h₁
    · have he := congrArg Finset.card (delayFastLegs_filter_perm c W σ k
        (fun i => |legEnergy c (k i) - a₂| ≤ spacing n ^ 2 * Real.log (Real.exp 1 + n)))
      rw [Finset.card_map] at he
      simp only [Function.comp_def] at he ⊢
      rw [he]
      exact h₂

/-- The piece is unchanged by permuting the particle slots. -/
theorem delayPiece_perm (c : Constants) (W : Windows) {n : ℕ} (a : ℤ)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ pieceSet c W n a ↔ k ∈ pieceSet c W n a := by
  have hwindow : k ∘ σ ∈ windowSet c W n ↔ k ∈ windowSet c W n := by
    refine ⟨fun h => ?_, delayWindow_perm_forward c W σ k⟩
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      delayWindow_perm_forward c W σ.symm (k ∘ σ) h
  simp only [pieceSet, mem_ofPred_eq, hwindow, delayEnergy_perm c σ k]

/-- Distinct endpoints cut disjoint half-open logarithmic bands on the same sector. -/
theorem delayPiece_disjoint (c : Constants) (W : Windows) (n : ℕ) {a b : ℤ} (hab : a ≠ b) :
    Disjoint (pieceSet c W n a) (pieceSet c W n b) := by
  refine Set.disjoint_left.mpr fun k ha hb => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    exact (ha.2.2.trans_le h').not_ge hb.2.1
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    exact (hb.2.2.trans_le h').not_ge ha.2.1

private def delaySinglePieceSet (c : Constants) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (m : ℕ) : Set (Shell m) :=
  if h : n = m then h ▸ pieceSet c d.windows n a else ∅

private theorem delaySinglePieceSet_measurable (c : Constants) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (m : ℕ) : MeasurableSet (delaySinglePieceSet c d n a m) := by
  by_cases h : n = m
  · subst m
    simpa [delaySinglePieceSet] using d.pieceBorel n a
  · simp [delaySinglePieceSet, h]

private def delayPieceObservable (c : Constants) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) : Boson.ShellObservable ℝ where
  value m := (delaySinglePieceSet c d n a m).indicator (fun _ => 1)
  measurable m := measurable_const.indicator (delaySinglePieceSet_measurable c d n a m)
  perm m σ k := by
    by_cases h : n = m
    · subst m
      simp only [delaySinglePieceSet, dite_true, Set.indicator, delayPiece_perm]
    · simp [delaySinglePieceSet, h]

private theorem delayPieceObservable_preimage (c : Constants) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (m : ℕ) :
    (delayPieceObservable c d n a).value m ⁻¹' {1} = delaySinglePieceSet c d n a m := by
  ext k
  by_cases hk : k ∈ delaySinglePieceSet c d n a m <;>
    simp [delayPieceObservable, hk, Set.indicator]

/-- The piece acts on the actual bosonic wave by its indicator on the chosen
occupation and by zero on every other occupation. -/
theorem delayPna_wave {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (v : x.H.E) (m : ℕ) :
    x.F.wave m (Pna x d n a v) =ᵐ[volume]
      (delaySinglePieceSet c d n a m).indicator (x.F.wave m v) := by
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let A := delayPieceObservable c d n a
  obtain ⟨w, hw⟩ := A.mask_exists S (measurableSet_singleton (1 : ℝ)) v
  have hW (j : ℕ) : x.F.wave j w =ᵐ[volume]
      (delaySinglePieceSet c d n a j).indicator (x.F.wave j v) := by
    simpa only [A, S, Boson.ShellObservable.mask, delayPieceObservable_preimage] using hw j
  suffices h : Pna x d n a v = w by
    rw [h]
    exact hW m
  apply ext_inner_left ℂ
  intro u
  have hzero (j : ℕ) (hj : j ≠ n) : sectorInner (x.F.wave j u) (x.F.wave j w) = 0 := by
    have hz : x.F.wave j w =ᵐ[volume] 0 := by
      filter_upwards [hW j] with k hk
      simpa [delaySinglePieceSet, Ne.symm hj] using hk
    rw [Boson.sectorInner_congr EventuallyEq.rfl hz]
    simp [sectorInner]
  have hsum := (x.F.inner u w).unique (hasSum_single n hzero)
  rw [hsum, delayPna_inner, Boson.sectorInner_congr EventuallyEq.rfl (hW n)]
  unfold sectorInner
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    refine Eventually.of_forall fun k => ?_
    by_cases hk : k ∈ pieceSet c d.windows n a <;>
      simp [delaySinglePieceSet, Set.indicator, ind, hk]
  · intro i _
    refine (((x.F.valid n u).1 i).star.integrable_mul ((x.F.valid n w).1 i)).congr ?_
    filter_upwards [hW n] with k hk
    simp [hk]

/-- The exact canonical piece compression is idempotent. -/
theorem delayPna_idempotent {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    (n : ℕ) (a : ℤ) (v : x.H.E) : Pna x d n a (Pna x d n a v) = Pna x d n a v := by
  apply wave_extensionality x.F
  intro m
  filter_upwards [delayPna_wave x d n a (Pna x d n a v) m, delayPna_wave x d n a v m]
    with k h₁ h₂
  by_cases h : k ∈ delaySinglePieceSet c d n a m <;> simp [h, Set.indicator, h₁, h₂]

/-- Canonical piece projections have mutually orthogonal ranges. -/
theorem delayPna_disjoint {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    {n m : ℕ} {a b : ℤ} (h : (n,a) ≠ (m,b)) (v : x.H.E) :
    Pna x d n a (Pna x d m b v) = 0 := by
  apply wave_extensionality x.F
  intro j
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hz : x.F.wave j (0 : x.H.E) =ᵐ[volume] 0 := by
    simpa [S] using S.wave_smul j 0 v
  filter_upwards [delayPna_wave x d n a (Pna x d m b v) j,
    delayPna_wave x d m b v j, hz] with k h₁ h₂ h₀
  rw [h₀, h₁]
  by_cases hn : n = j
  · subst j
    by_cases hm : m = n
    · subst m
      have hab : a ≠ b := fun e => h (by rw [e])
      by_cases hk : k ∈ pieceSet c d.windows n a
      · have hk' : k ∉ pieceSet c d.windows n b := fun hb =>
          Set.disjoint_left.mp (delayPiece_disjoint c d.windows n hab) hk hb
        simpa [delaySinglePieceSet, Set.indicator, hk, hk'] using h₂
      · simp [delaySinglePieceSet, Set.indicator, hk]
    · simp only [delaySinglePieceSet, hm, dite_false, Set.indicator_empty] at h₂
      simp [h₂]
  · simp [delaySinglePieceSet, hn]

end QG.Scalar.Scattering
