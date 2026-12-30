import QG.Scalar.Laboratory.Controls.LabTerminalRead
import QG.Scalar.Laboratory.Controls.LabGateInvolution

/-! Exact transfer of the press through occupied and vacant ports on the
ordinary comparison schedule, with the terminal occupation report. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private labExchange_spectator labExchange_on_rails from QG.Scalar.Laboratory.Controls.LabOccupationGate

variable {ι : Type}

private def labTransfer (I J : Rails ι) (a : ι → ℕ) : ι → ℕ :=
  exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)

private theorem labTransfer_swap (I J : Rails ι) (hI : live I) (hJ : live J)
    (hIJ : Disjoint (range (Function.uncurry I)) (range (Function.uncurry J)))
    {a : ι → ℕ} (ha : ∀ b, code (I b) a ∧ code (J b) a) (b k : Bool) :
    labTransfer I J a (I b k) = a (J b k) ∧ labTransfer I J a (J b k) = a (I b k) := by
  have hI' (b : Bool) : Function.Injective (I b) := fun i j hij =>
    congrArg Prod.snd (hI (a₁ := (b, i)) (a₂ := (b, j)) hij)
  have hJ' (b : Bool) : Function.Injective (J b) := fun i j hij =>
    congrArg Prod.snd (hJ (a₁ := (b, i)) (a₂ := (b, j)) hij)
  have hSep (b : Bool) : Disjoint (range (I b)) (range (J b)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i, hi⟩ ⟨j, hj⟩
    exact Set.disjoint_left.mp hIJ ⟨(b, i), hi⟩ ⟨(b, j), hj⟩
  have hApart : Disjoint (range (I false) ∪ range (J false)) (range (I true) ∪ range (J true)) := by
    apply Set.disjoint_left.mpr
    intro z h₀ h₁
    rcases h₀ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases h₁ with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Bool.false_ne_true (congrArg Prod.fst (hI (a₁ := (false, k)) (a₂ := (true, l)) (hk.trans hl.symm)))
    · exact Set.disjoint_left.mp hIJ ⟨(false, k), hk⟩ ⟨(true, l), hl⟩
    · exact Set.disjoint_left.mp hIJ ⟨(true, l), hl⟩ ⟨(false, k), hk⟩
    · exact Bool.false_ne_true (congrArg Prod.fst (hJ (a₁ := (false, k)) (a₂ := (true, l)) (hk.trans hl.symm)))
  let u := exchangeOne (I false) (J false) a
  have huI (k : Bool) : u (I true k) = a (I true k) :=
    labExchange_spectator (I false) (J false) a (fun h =>
      Set.disjoint_left.mp hApart h (.inl (mem_range_self k)))
  have huJ (k : Bool) : u (J true k) = a (J true k) :=
    labExchange_spectator (I false) (J false) a (fun h =>
      Set.disjoint_left.mp hApart h (.inr (mem_range_self k)))
  cases b
  · have hdI := labExchange_spectator (I true) (J true) u (i := I false k)
      (fun h => Set.disjoint_left.mp hApart (.inl (mem_range_self k)) h)
    have hdJ := labExchange_spectator (I true) (J true) u (i := J false k)
      (fun h => Set.disjoint_left.mp hApart (.inr (mem_range_self k)) h)
    have h := labExchange_on_rails (hI' false) (hJ' false) (hSep false) (ha false) k
    exact ⟨hdI.trans h.1, hdJ.trans h.2⟩
  · have hCode : code (I true) u ∧ code (J true) u := by simpa only [code, huI, huJ] using ha true
    have h := labExchange_on_rails (hI' true) (hJ' true) (hSep true) hCode k
    exact ⟨h.1.trans (huJ k), h.2.trans (huI k)⟩

private theorem labTransfer_spectator (I J : Rails ι) (a : ι → ℕ) {i : ι}
    (hI : i ∉ range (Function.uncurry I)) (hJ : i ∉ range (Function.uncurry J)) :
    labTransfer I J a i = a i := by
  have h (b : Bool) : i ∉ range (I b) ∪ range (J b) := by
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact hI ⟨(b, k), hk⟩
    · exact hJ ⟨(b, k), hk⟩
  exact (labExchange_spectator (I true) (J true) _ (h true)).trans
    (labExchange_spectator (I false) (J false) a (h false))

/-- One calibrated optical operation moves the two original pressed
words to a vacant port and returns the source to its old occupation.
All other modes are unchanged. -/
theorem labTransfer_pressed (I J : Rails ι) (hI : live I) (hJ : live J)
    (hIJ : Disjoint (range (Function.uncurry I)) (range (Function.uncurry J)))
    (a : ι → ℕ) (hBlankI : ∀ t k, a (I t k) = 0) (hBlankJ : ∀ t k, a (J t k) = 0)
    (l : ScalarModel.Lab.Letter) : labTransfer I J (pressed I l a) = pressed J l a := by
  have hi (t k : Bool) : pressed I l a (I t k) = bits l t k := by
    rw [labPressed_apply_rail I hI, hBlankI, mul_zero, zero_add]
  have hj (t k : Bool) : pressed J l a (J t k) = bits l t k := by
    rw [labPressed_apply_rail J hJ, hBlankJ, mul_zero, zero_add]
  have hJoff (t k : Bool) : J t k ∉ range (Function.uncurry I) :=
    fun h => Set.disjoint_left.mp hIJ h (mem_range_self (t, k))
  have hIoff (t k : Bool) : I t k ∉ range (Function.uncurry J) :=
    fun h => Set.disjoint_left.mp hIJ (mem_range_self (t, k)) h
  have hCode (t : Bool) : code (I t) (pressed I l a) ∧ code (J t) (pressed I l a) := by
    have hBits (k : Bool) : bits l t k < 2 := by
      unfold bits digit
      have hz := (if t then l.2 else l.1).isLt
      cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨⟨(hi t false).trans_lt (hBits _), (hi t true).trans_lt (hBits _)⟩, ?_⟩
    unfold code
    rw [labPressed_apply_off_rails I l a (hJoff t false), labPressed_apply_off_rails I l a (hJoff t true),
      hBlankJ t false, hBlankJ t true]
    decide
  funext i
  by_cases h₁ : i ∈ range (Function.uncurry I)
  · obtain ⟨⟨t, k⟩, rfl⟩ := h₁
    change labTransfer I J (pressed I l a) (I t k) = pressed J l a (I t k)
    rw [(labTransfer_swap I J hI hJ hIJ hCode t k).1,
      labPressed_apply_off_rails I l a (hJoff t k), labPressed_apply_off_rails J l a (hIoff t k),
      hBlankI, hBlankJ]
  · by_cases h₂ : i ∈ range (Function.uncurry J)
    · obtain ⟨⟨t, k⟩, rfl⟩ := h₂
      change labTransfer I J (pressed I l a) (J t k) = pressed J l a (J t k)
      rw [(labTransfer_swap I J hI hJ hIJ hCode t k).2, hi, hj]
    · rw [labTransfer_spectator I J _ h₁ h₂, labPressed_apply_off_rails I l a h₁,
        labPressed_apply_off_rails J l a h₂]

/-- A transfer segment transports the actual encoded column and returns
the coherent report at its new read end. -/
theorem labOrdinaryTransfer_terminal {c : Constants} {x : Realized c} {w : Field x}
    {A : OscFrame w ι} (D : Ordinary A) (V : Unitary x.H x.H) (I J : Rails ι)
    (hI : live I) (hJ : live J) (hIJ : Disjoint (range (Function.uncurry I)) (range (Function.uncurry J)))
    (hV : Canonical.Timing.does D V (.transfer I J)) (a : ι → ℕ) (v : D.rem.E)
    (hBlankI : ∀ t k, a (I t k) = 0) (hBlankJ : ∀ t k, a (J t k) = 0) (l : ScalarModel.Lab.Letter) :
    V (D.V (pressed I l a) v) = D.V (pressed J l a) v ∧
      quantumRead J (pressed J l a) = recorded .first l := by
  exact ⟨(hV _ _).trans (congrArg (fun n => D.V n v)
    (labTransfer_pressed I J hI hJ hIJ a hBlankI hBlankJ l)), labQuantumRead_pressed J hJ l a hBlankJ⟩

/-- The same original pressed occupation travels across every prefix
of a chain of vacant targets. Its old occupation is restored at each
source after the transfer. -/
theorem labOrdinaryTransfer_chain {c : Constants} {x : Realized c} {w : Field x}
    {A : OscFrame w ι} (D : Ordinary A) (L : ℕ → Rails ι)
    (V : ℕ → Unitary x.H x.H) (hL : ∀ j, live (L j))
    (hSep : ∀ j, Disjoint (range (Function.uncurry (L j))) (range (Function.uncurry (L (j + 1)))))
    (hV : ∀ j, Canonical.Timing.does D (V j) (.transfer (L j) (L (j + 1))))
    (a : ι → ℕ) (hBlank : ∀ j t k, a (L j t k) = 0) (v : D.rem.E)
    (l : ScalarModel.Lab.Letter) (u : ℕ → x.H.E) (hStart : u 0 = D.V (pressed (L 0) l a) v)
    (hNext : ∀ j, u (j + 1) = V j (u j)) :
    ∀ j, u j = D.V (pressed (L j) l a) v ∧ quantumRead (L j) (pressed (L j) l a) = recorded .first l := by
  intro j
  induction j with
  | zero => exact ⟨hStart, labQuantumRead_pressed (L 0) (hL 0) l a (hBlank 0)⟩
  | succ j ih =>
    rw [hNext, ih.1]
    exact labOrdinaryTransfer_terminal D (V j) (L j) (L (j + 1)) (hL j) (hL (j + 1))
      (hSep j) (hV j) a v (hBlank j) (hBlank (j + 1)) l

end QG.Scalar.Laboratory
