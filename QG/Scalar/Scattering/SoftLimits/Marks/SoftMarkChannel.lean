import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelGeometry

/-! Two stripped cubic vertices on the hard pair with a fixed soft spectator. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open scoped Classical

open private markedShell markedShell_insert removeSlot insertNth_perm parentSlot channel_daughters_insert
  channel_incident_insert channel_insert_head channel_input_slot channel_output_hard
  channelLocality channel_split_survives from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelGeometry

open private mark_perm_cases mark_daughters_vec crossDaughters crossDaughters_incident
  reverseArrow reverseArrow_value mark_cis_chain from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCross

/-- Between the two cubic vertices, a separated soft spectator is either
untouched or the coefficient vanishes on the separated input and output. -/
def softMarkChannel (c : Constants) (D : RareGapCut) (r s : ℕ → ℝ)
    (U W : ℕ → Shell 3 → ℂ) : Prop :=
  ∃ (cross : Bool) (X' Y' : SoftMarkArrow) (α β : Equiv.Perm (Fin 2)) (z : ℂ),
    ∀ j (q : Shell 2) (k : Space3) (L M H : ℝ),
      L ≤ M → M ≤ H → ‖k‖ ≤ L → (∀ i, H < ‖q i‖) →
      (∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖) →
      (∀ π : Equiv.Perm (Fin 2), U j ![(q ∘ π) 0, (q ∘ π) 1, k] = 0) →
      (∀ (A : SoftMarkArrow) (x y : Space3) (i l : Fin 3), A.value c D j 1 (x,y) ≠ 0 →
        (‖![x,y,x+y] i‖ ≤ L → ‖![x,y,x+y] l‖ ≤ M) ∧
        (‖![x,y,x+y] i‖ ≤ M → ‖![x,y,x+y] l‖ ≤ H)) →
      W j ![q 0,q 1,k] = z * ∫ p, cis (softMarkAngle cross (r j) (s j) (q ∘ β) p) *
        (softMarkProduct cross X' Y' c D j 1 (q ∘ β) p *
          U j ![(softMarkInput cross (q ∘ β) p ∘ α) 0,
            (softMarkInput cross (q ∘ β) p ∘ α) 1,k])

private theorem softMarkChannel_zero {c : Constants} {D : RareGapCut} {r s : ℕ → ℝ}
    {U W : ℕ → Shell 3 → ℂ} (X Y : SoftMarkArrow)
    (h : ∀ j q k L M H, L ≤ M → M ≤ H → ‖k‖ ≤ L → (∀ i, H < ‖q i‖) →
      (∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖) →
      (∀ π : Equiv.Perm (Fin 2), U j (markedShell (q ∘ π) k) = 0) →
      channelLocality c D j L M H → W j (markedShell q k) = 0) :
    softMarkChannel c D r s U W := by
  refine ⟨false, X, Y, Equiv.refl _, Equiv.refl _, 0, fun j q k L M H hLM hMH hk hq hU hOff hl => ?_⟩
  rw [zero_mul]
  exact h j q k L M H hLM hMH hk hq hU hOff hl

private def channelSection (U : ℕ → Shell 3 → ℂ) (k : Space3) : ℕ → Sector 2 :=
  fun j q _ => U j (markedShell q k)

private def channelSpin : Spins 2 := fun _ => sc

/-- The reduced permutation fixes the pair or selects the orientation of the crossing. -/
private theorem channel_cross_cases (τ : Equiv.Perm (Fin 3)) :
    (∀ (q : Shell 2) (p : Space3), fastTreeIncident (fastTreeDaughters q p ∘ τ) = q) ∨
    ∃ a b : Bool, ∀ (q : Shell 2) (p : Space3),
      fastTreeDaughters q (if b then q 0-p else p) ∘ τ = crossDaughters a q p := by
  rcases mark_perm_cases τ with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · left
    intro q p
    funext k
    fin_cases k
    · change (fastTreeDaughters q p) (τ 0) + (fastTreeDaughters q p) (τ 1) = q 0
      rw [h0,h1,mark_daughters_vec]
      change p + (q 0-p) = q 0
      abel
    · change (fastTreeDaughters q p) (τ 2) = q 1
      rw [h2]
      rfl
  · left
    intro q p
    funext k
    fin_cases k
    · change (fastTreeDaughters q p) (τ 0) + (fastTreeDaughters q p) (τ 1) = q 0
      rw [h0,h1,mark_daughters_vec]
      change q 0-p+p = q 0
      abel
    · change (fastTreeDaughters q p) (τ 2) = q 1
      rw [h2]
      rfl
  · refine Or.inr ⟨false, false, ?_⟩
    intro q p
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2]
  · refine Or.inr ⟨true, false, ?_⟩
    intro q p
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2]
  · refine Or.inr ⟨false, true, ?_⟩
    intro q p
    have hSub : q 0 - (q 0-p) = p := by abel
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2,hSub]
  · refine Or.inr ⟨true, true, ?_⟩
    intro q p
    have hSub : q 0 - (q 0-p) = p := by abel
    funext k
    fin_cases k <;> simp [mark_daughters_vec,crossDaughters,Function.comp_apply,h0,h1,h2,hSub]

private theorem channel_cross_formula (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (F : ℕ → Sector 2) (i : Spins 2) (α : Equiv.Perm (Fin 2))
    (τ : Equiv.Perm (Fin 3)) (a b : Bool)
    (hτ : ∀ (q : Shell 2) p,
      fastTreeDaughters q (if b then q 0-p else p) ∘ τ = crossDaughters a q p) (j : ℕ) (q : Shell 2) :
    softMarkJoin c D Y s (softMarkPerm τ (softMarkSplit c D X r (softMarkStart F i α))) j q =
      softMarkContraction true c D (reverseArrow a X) (reverseArrow b Y) r s F i α j q := by
  let G (p : Space3) := cis (s j * (‖q 0‖ - (‖p‖ + ‖q 0-p‖))) *
    (Y.value c D j 1 (p,q 0-p) *
      softMarkSplit c D X r (softMarkStart F i α) j (fastTreeDaughters q p ∘ τ))
  have hChange : (∫ p, G p) = ∫ p, G (if b then q 0-p else p) := by
    cases b
    · rfl
    · exact (((volume : Measure Space3).measurePreserving_sub_left (q 0)).integral_comp
        ((Homeomorph.subLeft (q 0)).toMeasurableEquiv.measurableEmbedding) G).symm
  change (∫ p, G p) = _
  rw [hChange]
  unfold softMarkContraction
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only [G]
  rw [hτ]
  simp only [softMarkSplit,softMarkStart,crossDaughters_incident,softMarkProduct,reverseArrow_value]
  have hSub : q 0 - (q 0-p) = p := by abel
  cases a <;> cases b <;>
    simp [crossDaughters,softMarkAngle,softMarkPair,hSub,add_comm (q 1) p,
      add_comm ‖q 1‖ ‖p‖,add_comm ‖q 0-p‖ ‖p‖,mark_cis_chain]

/-- Split followed by join, with arbitrary intermediate and external permutations. -/
theorem softMark_channel_split_join (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (U : ℕ → Shell 3 → ℂ) (σ ρ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4)) :
    softMarkChannel c D r s U
      (softMarkPerm ρ (softMarkJoin c D Y s (softMarkPerm τ (softMarkSplit c D X r (softMarkPerm σ U))))) := by
  let b := ρ.symm 2
  let e := τ.symm b.succ
  by_cases h : b ≠ 0 ∧ e ≠ 0 ∧ e ≠ 1 ∧ σ 2 = parentSlot e
  · obtain ⟨hb, h0, h1, hσ⟩ := h
    let β := removeSlot ρ b 2
    let τ' := removeSlot τ e b.succ
    let α := removeSlot σ 2 (parentSlot e)
    have hReduce (j : ℕ) (q : Shell 2) (k : Space3) :
        softMarkPerm ρ (softMarkJoin c D Y s
          (softMarkPerm τ (softMarkSplit c D X r (softMarkPerm σ U)))) j (markedShell q k) =
        softMarkJoin c D Y s (softMarkPerm τ'
          (softMarkSplit c D X r (softMarkStart (channelSection U k) channelSpin α))) j (q ∘ β) := by
      have hρ := insertNth_perm ρ (a := b) (b := 2) (ρ.apply_symm_apply 2) k q
      have ht : markedShell q k ∘ ρ = Fin.insertNth b k (q ∘ β) := by
        rw [markedShell_insert]
        exact hρ
      have hhead : Fin.insertNth (α := fun _ => Space3) b k (q ∘ β) 0 = (q ∘ β) 0 := by
        rw [← Fin.succAbove_ne_zero_zero hb, Fin.insertNth_apply_succAbove]
      simp only [softMarkPerm, softMarkJoin, softMarkSplit, softMarkStart, ht, hhead]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      dsimp only
      rw [channel_daughters_insert (q ∘ β) k p hb,
        insertNth_perm τ (a := e) (b := b.succ) (τ.apply_symm_apply b.succ)]
      have hheads := channel_insert_head (fastTreeDaughters (q ∘ β) p ∘ τ') k h0 h1
      rw [hheads.1, hheads.2, channel_incident_insert _ k h0 h1,
        insertNth_perm σ hσ, ← markedShell_insert]
      rfl
    rcases channel_cross_cases τ' with hret | ⟨a,a',hc⟩
    · apply softMarkChannel_zero X Y
      intro j q k L M H _ _ _ _ _ hOff _
      rw [hReduce]
      have hOff' : channelSection U k j ((q ∘ β) ∘ α) channelSpin = 0 :=
        hOff (α.trans β)
      simp [softMarkJoin, softMarkPerm, softMarkSplit, softMarkStart, hret, hOff']
    · refine ⟨true, reverseArrow a X, reverseArrow a' Y, α, β, 1, ?_⟩
      intro j q k L M H _ _ _ _ _ _ _
      change _ = 1 * softMarkContraction true c D
        (reverseArrow a X) (reverseArrow a' Y) r s (channelSection U k) channelSpin α j (q ∘ β)
      rw [one_mul]
      exact (hReduce j q k).trans (channel_cross_formula c D X Y r s _ _ α τ' a a' hc j (q ∘ β))
  · apply softMarkChannel_zero X Y
    intro j q k L M H hLM hMH hk hq hU hOff hl
    simp only [softMarkPerm, softMarkJoin, softMarkSplit]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun p => ?_
    by_contra hn
    have hInner := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
    have hSplit := right_ne_zero_of_mul hInner
    exact h (channel_split_survives c D X Y U σ ρ τ j q k p L M H hLM hMH hk hq hU hOff hl
      (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
      (left_ne_zero_of_mul hSplit) (right_ne_zero_of_mul hSplit))

private theorem channel_join_survives (c : Constants) (D : RareGapCut)
    (X Y : SoftMarkArrow) (U : ℕ → Shell 3 → ℂ)
    (σ ρ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 2))
    (j : ℕ) (q : Shell 2) (k p : Space3) (L M H : ℝ)
    (hLM : L ≤ M) (hMH : M ≤ H) (hk : ‖k‖ ≤ L) (hq : ∀ i, H < ‖q i‖)
    (hU : ∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖)
    (hlocal : channelLocality c D j L M H)
    (hY : let t := markedShell q k ∘ ρ
      Y.value c D j 1 (t 0, t 1) ≠ 0)
    (hX : let v := fastTreeIncident (markedShell q k ∘ ρ) ∘ τ
      X.value c D j 1 (p, v 0-p) ≠ 0)
    (hn : U j (fastTreeDaughters (fastTreeIncident (markedShell q k ∘ ρ) ∘ τ) p ∘ σ) ≠ 0) :
    ρ 2 = 2 ∧ τ = Equiv.refl _ ∧ σ 2 = 2 := by
  let b := ρ.symm 2
  let t := markedShell q k ∘ ρ
  let v := fastTreeIncident t ∘ τ
  let a := fastTreeDaughters v p
  have hb2 : ρ b = 2 := ρ.apply_symm_apply 2
  have htb : t b = k := by change markedShell q k (ρ b) = k; rw [hb2]; rfl
  have htHard (i : Fin 3) (hi : i ≠ b) : H < ‖t i‖ :=
    channel_output_hard q k H hq (fun h => hi (ρ.injective (h.trans hb2.symm)))
  change Y.value c D j 1 (t 0, t 1) ≠ 0 at hY
  change X.value c D j 1 (p, v 0-p) ≠ 0 at hX
  change U j (a ∘ σ) ≠ 0 at hn
  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hb : b = 2 := by
    rcases hFin3 b with h0 | h1 | h2
    · have htk : t 0 = k := h0 ▸ htb
      have hLow : ‖t 1‖ ≤ M := (hlocal Y (t 0) (t 1) 0 1 hY).1 (by change ‖t 0‖ ≤ L; rwa [htk])
      exact ((htHard 1 (by rw [h0]; decide)).not_ge (hLow.trans hMH)).elim
    · have htk : t 1 = k := h1 ▸ htb
      have hLow : ‖t 0‖ ≤ M := (hlocal Y (t 0) (t 1) 1 0 hY).1 (by change ‖t 1‖ ≤ L; rwa [htk])
      exact ((htHard 0 (by rw [h1]; decide)).not_ge (hLow.trans hMH)).elim
    · exact h2
  have ht2 : t 2 = k := hb ▸ htb
  have hτ0 : τ 0 = 0 := by
    rcases hFin2 (τ 0) with h0 | h1
    · exact h0
    · have hv0 : v 0 = k := by change fastTreeIncident t (τ 0) = k; rw [h1]; exact ht2
      have hparts : p + (v 0-p) = v 0 := by abel
      have ha (l : Fin 3) : ‖![p,v 0-p,p + (v 0-p)] l‖ ≤ M :=
        (hlocal X p (v 0-p) 2 l hX).1 (by
          change ‖p + (v 0 - p)‖ ≤ L
          rwa [hparts, hv0])
      have h0' : σ 2 = 0 := channel_input_slot U j H hU a σ hn ((ha 0).trans hMH)
      have h1' : σ 2 = 1 := channel_input_slot U j H hU a σ hn ((ha 1).trans hMH)
      exact ((by decide : (0 : Fin 3) ≠ 1) (h0'.symm.trans h1')).elim
  have hτ1 : τ 1 = 1 := by
    have hne : τ 1 ≠ 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (τ.injective (he.trans hτ0.symm))
    exact (hFin2 (τ 1)).resolve_left hne
  have hτ : τ = Equiv.refl _ := Equiv.ext fun i => by fin_cases i; exact hτ0; exact hτ1
  have ha2 : a 2 = k := by
    change fastTreeIncident t (τ 1) = k
    rw [hτ1]
    exact ht2
  have hσ := channel_input_slot U j H hU a σ hn (i := 2)
    (show ‖a 2‖ ≤ H from ha2.symm ▸ hk.trans (hLM.trans hMH))
  exact ⟨hb ▸ hb2, hτ, hσ⟩

/-- Join followed by split, with arbitrary intermediate and external permutations. -/
theorem softMark_channel_join_split (c : Constants) (D : RareGapCut) (X Y : SoftMarkArrow)
    (r s : ℕ → ℝ) (U : ℕ → Shell 3 → ℂ) (σ ρ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 2)) :
    softMarkChannel c D r s U
      (softMarkPerm ρ (softMarkSplit c D Y s (softMarkPerm τ (softMarkJoin c D X r (softMarkPerm σ U))))) := by
  by_cases h : ρ 2 = 2 ∧ τ = Equiv.refl _ ∧ σ 2 = 2
  · obtain ⟨hρ, rfl, hσ⟩ := h
    let β := removeSlot ρ 2 2
    let α := removeSlot σ 2 2
    refine ⟨false, X, Y, α, β, 1, ?_⟩
    intro j q k L M H _ _ _ _ _ _ _
    have hOut : markedShell q k ∘ ρ = markedShell (q ∘ β) k := by
      simpa only [markedShell_insert] using insertNth_perm ρ hρ k q
    have hIn (u : Shell 2) : markedShell u k ∘ σ = markedShell (u ∘ α) k := by
      simpa only [markedShell_insert] using insertNth_perm σ hσ k u
    change softMarkSplit c D Y s (softMarkPerm (Equiv.refl _) (softMarkJoin c D X r
      (softMarkPerm σ U))) j (markedShell q k ∘ ρ) = 1 *
      softMarkContraction false c D X Y r s (channelSection U k) channelSpin α j (q ∘ β)
    rw [one_mul, hOut, ← softMark_sum c D X Y r s (channelSection U k) channelSpin α (Equiv.refl _)]
    simp only [softMarkSplit, softMarkPerm, Equiv.coe_refl, Function.comp_id, softMarkJoin, softMarkStart]
    have hD (p : Space3) : fastTreeDaughters (fastTreeIncident (markedShell (q ∘ β) k)) p =
        markedShell (fastTreeDaughters (fastTreeIncident (q ∘ β)) p) k := by
      funext i
      fin_cases i <;> rfl
    simp only [hD, hIn, channelSection]
    rfl
  · apply softMarkChannel_zero X Y
    intro j q k L M H hLM hMH hk hq hU _ hl
    simp only [softMarkPerm, softMarkSplit, softMarkJoin]
    by_cases hY : Y.value c D j 1 ((markedShell q k ∘ ρ) 0,(markedShell q k ∘ ρ) 1) = 0
    · simp only [hY, zero_mul, mul_zero]
    have hInt : (∫ p : Space3, cis (r j * (‖(fastTreeIncident (markedShell q k ∘ ρ) ∘ τ) 0‖ -
        (‖p‖ + ‖(fastTreeIncident (markedShell q k ∘ ρ) ∘ τ) 0 - p‖))) *
        (X.value c D j 1 (p, (fastTreeIncident (markedShell q k ∘ ρ) ∘ τ) 0 - p) *
          U j (fastTreeDaughters (fastTreeIncident (markedShell q k ∘ ρ) ∘ τ) p ∘ σ))) = 0 := by
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun p => ?_
      by_contra hn
      exact h (channel_join_survives c D X Y U σ ρ τ j q k p L M H hLM hMH hk hq hU hl hY
        (left_ne_zero_of_mul (right_ne_zero_of_mul hn)) (right_ne_zero_of_mul (right_ne_zero_of_mul hn)))
    simp only [hInt, mul_zero]

end QG.Scalar.Scattering
