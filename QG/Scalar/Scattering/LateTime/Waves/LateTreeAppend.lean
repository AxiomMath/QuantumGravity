import QG.Scalar.Scattering.Products.FieldPhaseAppend
import QG.Scalar.Scattering.LateTime.Waves.LateTreeOperations

/-! Appending a grouped mode to an ordered flight. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private field_append_memLp from QG.Scalar.Scattering.Products.FieldPhaseAppend

variable {n m l : ℕ} {a b δ η D E : ℝ}

private def lateTreeAppend_labels (ρ : Fin m → Fin n) : Fin (m+l) → Fin (n+1) :=
  Fin.append (Fin.castSucc ∘ ρ) (fun _ : Fin l => Fin.last n)

private theorem lateTreeAppend_group_old (ρ : Fin m → Fin n) (k : Shell (m+l)) (j : Fin n) :
    lateGrouped (lateTreeAppend_labels (l := l) ρ) k j.castSucc =
      lateGrouped ρ (k ∘ Fin.castAdd l) j := by
  simp only [lateGrouped, lateTreeAppend_labels, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, Fin.castSucc_inj, Ne.symm (Fin.castSucc_ne_last j), ite_false,
    Finset.sum_const_zero, add_zero]

private theorem lateTreeAppend_group_new (ρ : Fin m → Fin n) (k : Shell (m+l)) :
    lateGrouped (lateTreeAppend_labels (l := l) ρ) k (Fin.last n) =
      lateGrouped (fun _ => (0 : Fin 1)) (k ∘ Fin.natAdd m) 0 := by
  simp only [lateGrouped, lateTreeAppend_labels, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, Fin.castSucc_ne_last, ite_false, Finset.sum_const_zero, ite_true, zero_add]

private theorem lateTreeAppend_phase (ρ : Fin m → Fin n) (t : ℝ) (k : Shell (m+l)) :
    lateGroupPhase (lateTreeAppend_labels (l := l) ρ) t k =
      lateGroupPhase ρ t (k ∘ Fin.castAdd l) *
        lateGroupPhase (fun _ => (0 : Fin 1)) t (k ∘ Fin.natAdd m) := by
  simp only [lateGroupPhase]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_one, lateTreeAppend_group_old, lateTreeAppend_group_new,
    mul_add, cis, Complex.ofReal_add, Complex.exp_add]

private theorem lateTreeAppend_box {u : Sector m} {v : Sector l} (hu : LateTreeBox u δ D)
    (hv : LateTreeBox v δ E) (hE : 0 ≤ E) : LateTreeBox (addSlot u v) δ (D*E) := by
  constructor
  · intro k i
    rw [addSlot, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hv.size _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hu.size _ _) hE)
  · intro k i hne j
    obtain ⟨hU, hV⟩ := mul_ne_zero_iff.mp hne
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact hu.support _ _ hU j
    · exact hv.support _ _ hV j

private theorem lateTreeAppend_profile {u : Sector m} {v : Sector l} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hu : LateTreeProfile u δ D) (hv : LateTreeProfile v δ E) :
    LateTreeProfile (addSlot u v) δ (2*D*E) := by
  refine ⟨(lateTreeAppend_box hu.toLateTreeBox hv.toLateTreeBox hE).mono le_rfl ?_, ?_⟩
  · nlinarith only [mul_nonneg hD hE]
  · intro k q i
    let U (p : Shell (m+l)) := u (p ∘ Fin.castAdd l) (i ∘ Fin.castAdd l)
    let V (p : Shell (m+l)) := v (p ∘ Fin.natAdd m) (i ∘ Fin.natAdd m)
    have hLeft : ‖(k ∘ Fin.castAdd l) - (q ∘ Fin.castAdd l)‖ ≤ ‖k-q‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (k-q) (Fin.castAdd l j))
    have hRight : ‖(k ∘ Fin.natAdd m) - (q ∘ Fin.natAdd m)‖ ≤ ‖k-q‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (k-q) (Fin.natAdd m j))
    have hLipU : ‖U k-U q‖ ≤ D*‖k-q‖ :=
      (hu.lip _ _ _).trans (mul_le_mul_of_nonneg_left hLeft hD)
    have hLipV : ‖V k-V q‖ ≤ E*‖k-q‖ :=
      (hv.lip _ _ _).trans (mul_le_mul_of_nonneg_left hRight hE)
    change ‖U k * V k - U q * V q‖ ≤ 2*D*E*‖k-q‖
    rw [show U k * V k - U q * V q = (U k-U q) * V k + U q * (V k-V q) by ring]
    calc
      _ ≤ ‖(U k-U q) * V k‖ + ‖U q * (V k-V q)‖ := norm_add_le _ _
      _ ≤ (D*‖k-q‖)*E + D*(E*‖k-q‖) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hLipU (hv.size _ _) (norm_nonneg _) (by positivity))
          (mul_le_mul (hu.size _ _) hLipV (norm_nonneg _) hD)
      _ = _ := by ring

private theorem lateTreeAppend_band {ρ : Fin m → Fin n} {u : Sector m} {v : Sector l}
    (hu : LateGroupBand ρ u a b) (hv : LateGroupBand (fun _ => (0 : Fin 1)) v a b) :
    LateGroupBand (lateTreeAppend_labels ρ) (addSlot u v) a b := by
  intro k i hne j
  obtain ⟨hU, hV⟩ := mul_ne_zero_iff.mp hne
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [lateTreeAppend_group_new]
    exact hv _ _ hV 0
  · rw [lateTreeAppend_group_old]
    exact hu _ _ hU j

/-- Appending a single grouped mode preserves the leg and group cutoffs,
at a coefficient budget twice the product of the incoming budgets. -/
theorem LateTreeFlight.append {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D)
    {v : Sector l} (hE : 0 ≤ E) (hp : LateTreeProfile v δ E)
    (hb : LateGroupBand (fun _ => (0 : Fin 1)) v a b) :
    LateTreeFlight (n+1) a b δ η
      (fun t => addSlot (u t) (lateGroupMode (fun _ => (0 : Fin 1)) v t)) (2*D*E) := by
  let w := lateGroupMode (fun _ => (0 : Fin 1)) v
  have hL (t : ℝ) : FastTreeL2 (w t) := late_group_mode_l2 hE hp t
  have hBox (t : ℝ) : LateTreeBox (w t) δ E := by
    constructor
    · intro k i
      dsimp only [w, lateGroupMode]
      rw [norm_mul, lateGroupPhase_norm, one_mul]
      exact hp.size k i
    · intro k i hn j
      exact hp.support k i (right_ne_zero_of_mul hn) j
  induction h with
  | @mode ρ u D hD hu hBand =>
    have hMode := LateTreeFlight.mode (η := η) (mul_nonneg (by positivity : 0 ≤ 2*D) hE)
      (lateTreeAppend_profile hD hE hu hp) (lateTreeAppend_band hBand hb)
    refine hMode.congr fun t => Eventually.of_forall fun k => ?_
    funext i
    simp only [lateGroupMode, addSlot, lateTreeAppend_phase, Function.comp_def]
    ring
  | @error u D hD hl h₀ he =>
    have hError : LateTreeFlight (n+1) a b δ η (fun t => addSlot (u t) (w t)) (D*E) := by
      refine .error (mul_nonneg hD hE) (fun t i => field_append_memLp (hl t) (hL t) i) ?_ ?_
      · intro hn t
        rw [h₀ (by omega : n ≤ 1) t]
        funext k i
        simp only [addSlot, Pi.zero_apply, zero_mul]
      · intro t ht
        simpa only [mul_assoc, mul_comm η E] using lateTreeAppend_box (he t ht) (hBox t) hE
    exact hError.mono (by nlinarith only [mul_nonneg hD hE])
  | @add u u' D D' _ _ ih ih' =>
    have hAdd := ih.add ih'
    rw [show 2*D*E + 2*D'*E = 2*(D+D')*E by ring] at hAdd
    refine hAdd.congr fun t => Eventually.of_forall fun k => ?_
    funext i
    simp only [addSlot, Pi.add_apply, add_mul]
  | congr _ he ih =>
    let e := fieldJoinAppend m l
    have hPres := (fieldJoinAppend_preserving m l).symm e
    refine ih.congr fun t => ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp hPres.quasiMeasurePreserving).ae (he t)]
      with k hk
    have hk' : _ = _ := hk
    funext i
    exact congrArg (fun U : Spins m → ℂ => U (i ∘ Fin.castAdd l) * w t (k ∘ Fin.natAdd m)
      (i ∘ Fin.natAdd m)) hk'
  | mono _ hle ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hE)

end QG.Scalar.Scattering
