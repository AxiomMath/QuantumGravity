import QG.Scalar.BlackHoles.Binding.Receipts.AxialSymplecticSwap
import QG.Scalar.Fields.Operators.ShiftPlane
import Mathlib.Logic.Equiv.Fin.Basic

/-! The exact coordinate chart of the two skew-orthogonal five-packets. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Approximation
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.AxialExchangeCoordinates

open Fields AxialSymplecticSwap
open private synth synth_valid coord_synth coord_synth_off coord_add coord_sub skew_flip
  skew_synth skew_sum_left skew_add_left skew_real_smul
  from QG.Scalar.BlackHoles.Binding.Receipts.AxialSymplecticSwap

private def block : Coord (5+5) ≃ₗᵢ[ℝ] WithLp 2 (Coord 5 × Coord 5) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin 5 ⊕ Fin 5 => ℝ))

private def flipBlock : WithLp 2 (Coord 5 × Coord 5) ≃ₗᵢ[ℝ] WithLp 2 (Coord 5 × Coord 5) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
    ((LinearIsometryEquiv.neg ℝ).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _))

private def blockExchange : Coord (5+5) ≃ₗᵢ[ℝ] Coord (5+5) :=
  block.trans (flipBlock.trans block.symm)

/-- The same signed swap acts on the q and p coordinates. -/
def exchange : PhaseSpace (5+5) ≃ₗᵢ[ℝ] PhaseSpace (5+5) :=
  blockExchange.withLpProdCongr 2 blockExchange

theorem exchange_skew (u v : PhaseSpace (5+5)) :
    ⟪quarter (exchange u), exchange v⟫_ℝ = ⟪quarter u,v⟫_ℝ := by
  have h : quarter (exchange u) = exchange (quarter u) := by
    change WithLp.toLp 2 (-blockExchange u.snd, blockExchange u.fst) =
      WithLp.toLp 2 (blockExchange (-u.snd), blockExchange u.fst)
    rw [map_neg]
  rw [h, exchange.inner_map_map]

/-- Join the two five-mode arrays in the order standard then odd. -/
def joined (a b : Frame5) (j : Fin (5+5)) : Bool → Amp :=
  Sum.elim a b (finSumFinEquiv.symm j)

theorem joined_canonical {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) :
    Shift (fun j => joined a b j false) (fun j => joined a b j true) := by
  have hab (i j : Fin 5) (p q : Bool) : (pairAmp (a i p) (b j q)).im = 0 := by
    have h' := h i p j q
    unfold skew at h'
    linarith
  have hba (i j : Fin 5) (p q : Bool) : (pairAmp (b j q) (a i p)).im = 0 := by
    rw [← pair_conj (a i p), Complex.conj_im, hab, neg_zero]
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i => simpa [joined] using ha.1 i
    | inr i => simpa [joined] using hb.1 i
  · intro i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j
    · rename_i i j
      by_cases hij : i = j <;> simpa [joined,hij] using ha.2 i j
    · simp [joined, hab]
    · simp [joined, hba]
    · rename_i i j
      by_cases hij : i = j <;> simpa [joined,hij] using hb.2 i j

private def pack (a b : (Fin 5 → ℝ) × (Fin 5 → ℝ)) : PhaseSpace (5+5) :=
  WithLp.toLp 2 (block.symm (WithLp.toLp 2 (WithLp.toLp 2 a.1, WithLp.toLp 2 b.1)),
    block.symm (WithLp.toLp 2 (WithLp.toLp 2 a.2, WithLp.toLp 2 b.2)))

/-- The finite part of a general amplitude has the original skew coordinates. -/
def point (a b : Frame5) (u : Amp) : PhaseSpace (5+5) :=
  pack (coord a u) (coord b u)

private theorem pack_left (a b : (Fin 5 → ℝ) × (Fin 5 → ℝ)) (j : Fin 5) :
    (pack a b).fst (finSumFinEquiv (.inl j)) = a.1 j ∧
      (pack a b).snd (finSumFinEquiv (.inl j)) = a.2 j := by
  simp [pack, block, PiLp.sumPiLpEquivProdLpPiLp, LinearEquiv.sumPiEquivProdPi]
  exact ⟨rfl,rfl⟩

private theorem pack_right (a b : (Fin 5 → ℝ) × (Fin 5 → ℝ)) (j : Fin 5) :
    (pack a b).fst (finSumFinEquiv (.inr j)) = b.1 j ∧
      (pack a b).snd (finSumFinEquiv (.inr j)) = b.2 j := by
  simp [pack, block, PiLp.sumPiLpEquivProdLpPiLp, LinearEquiv.sumPiEquivProdPi]
  exact ⟨rfl,rfl⟩

private theorem exchange_pack (a b : (Fin 5 → ℝ) × (Fin 5 → ℝ)) :
    exchange (pack a b) = pack (-b) a := by
  simp [exchange, blockExchange, flipBlock, pack]

/-- Synthesize the finite part from both coordinate slots. -/
def finite (a b : Frame5) (v : PhaseSpace (5+5)) : Amp :=
  planeAmp (fun j => joined a b j false) (fun j => joined a b j true) v

private theorem finite_pack (a b : Frame5) (p q : (Fin 5 → ℝ) × (Fin 5 → ℝ)) :
    finite a b (pack p q) = synth a p.1 p.2 + synth b q.1 q.2 := by
  unfold finite planeAmp synth
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl
  · intro j _
    rw [(pack_left p q j).1, (pack_left p q j).2]
    simp [joined]
  · intro j _
    rw [(pack_right p q j).1, (pack_right p q j).2]
    simp [joined]

private theorem finite_eq_synth (a b : Frame5) (v : PhaseSpace (5+5)) :
    finite a b v =
      synth a (fun j => v.fst (finSumFinEquiv (.inl j))) (fun j => v.snd (finSumFinEquiv (.inl j))) +
      synth b (fun j => v.fst (finSumFinEquiv (.inr j))) (fun j => v.snd (finSumFinEquiv (.inr j))) := by
  unfold finite planeAmp synth
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [joined]

/-- Each amplitude has an exact symplectically perpendicular remainder. -/
def remainder (a b : Frame5) (u : Amp) : Amp :=
  u - finite a b (point a b u)

theorem remainder_valid {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u : Amp} (hu : Amplitude u) :
    Amplitude (remainder a b u) :=
  amplitude_sub hu (planeAmp_valid (joined_canonical ha hb h) _)

theorem finite_add_remainder (a b : Frame5) (u : Amp) :
    finite a b (point a b u) + remainder a b u = u := by
  simp [remainder]

/-- The remainder lies in the exact symplectic complement of both
canonical packets, before applying any Fock maps. -/
theorem remainder_coord_zero {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u : Amp} (hu : Amplitude u) :
    coord a (remainder a b u) = 0 ∧ coord b (remainder a b u) = 0 := by
  have hr (j q i p) : skew (b j q) (a i p) = 0 := by rw [skew_flip (a i p), h, neg_zero]
  have huA := synth_valid ha (coord a u).1 (coord a u).2
  have huB := synth_valid hb (coord b u).1 (coord b u).2
  unfold remainder point
  rw [finite_pack, coord_sub ha hu (amplitude_add huA huB), coord_add ha huA huB,
    coord_synth ha, coord_synth_off hb ha hr, add_zero, Prod.mk.eta, sub_self,
    coord_sub hb hu (amplitude_add huA huB), coord_add hb huA huB,
    coord_synth hb, coord_synth_off ha hb h, zero_add, Prod.mk.eta, sub_self]
  exact ⟨rfl,rfl⟩

theorem skew_finite_remainder {a b : Frame5} (ha : canonical a) (hb : canonical b)
    (h : ∀ i p j q, skew (a i p) (b j q) = 0) {u : Amp} (hu : Amplitude u)
    (v : PhaseSpace (5+5)) : skew (finite a b v) (remainder a b u) = 0 := by
  let z := remainder a b u
  have hz := remainder_valid ha hb h hu
  have h₀ := remainder_coord_zero ha hb h hu
  have hA (j : Fin 5) : skew (a j false) z = 0 ∧ skew (a j true) z = 0 := by
    refine ⟨congrFun (congrArg Prod.snd h₀.1) j, ?_⟩
    rw [skew_flip z, show skew z (a j true) = 0 from congrFun (congrArg Prod.fst h₀.1) j, neg_zero]
  have hB (j : Fin 5) : skew (b j false) z = 0 ∧ skew (b j true) z = 0 := by
    refine ⟨congrFun (congrArg Prod.snd h₀.2) j, ?_⟩
    rw [skew_flip z, show skew z (b j true) = 0 from congrFun (congrArg Prod.fst h₀.2) j, neg_zero]
  change skew (finite a b v) z = 0
  rw [finite_eq_synth, skew_add_left (synth_valid ha _ _) (synth_valid hb _ _) hz,
     skew_synth ha _ _ hz, skew_synth hb _ _ hz]
  dsimp only [z] at hA hB
  simp only [fun j => (hA j).1, fun j => (hA j).2, fun j => (hB j).1, fun j => (hB j).2,
    mul_zero, add_zero, Finset.sum_const_zero]

/-- The coordinate exchange is precisely the prescribed full symplectic
swap, with the original symplectic complement fixed pointwise. -/
theorem swap_eq (a b : Frame5) (u : Amp) :
    symplecticSwap a b u = finite a b (exchange (point a b u)) + remainder a b u := by
  rw [remainder, point, exchange_pack, finite_pack, finite_pack]
  change u + synth b (coord a u).1 (coord a u).2 - synth a (coord b u).1 (coord b u).2 -
    synth a (coord a u).1 (coord a u).2 - synth b (coord b u).1 (coord b u).2 = _
  have hneg : synth a (-coord b u).1 (-coord b u).2 =
      -synth a (coord b u).1 (coord b u).2 := by
    simp only [Prod.fst_neg, Prod.snd_neg, synth, Pi.neg_apply, neg_smul, ← neg_add,
      Finset.sum_neg_distrib]
  rw [hneg]
  abel

end QG.Scalar.Binding.AxialExchangeCoordinates
