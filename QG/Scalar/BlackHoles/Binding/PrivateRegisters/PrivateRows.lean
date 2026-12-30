import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateAddress
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateLogical
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Exact exchange on the finite high digits with quotient zero for the whole row. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateRows

open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical.Exchange
open QG.Scalar.Records (labelIso labelIso_ket)
open PrivateAddress (address address_injective)
open ReceiptPulsePath (negativePart negativePart_projection)

/-- The vacuum uses tag zero. Positive letters use the designated one of eight slots. -/
def tag {d : ℕ} (σ : Fin 8) (i : Fin d) : ℕ :=
  if i.val = 0 then 0 else 1 + 8 * (i.val - 1) + σ.val

theorem tag_injective {d : ℕ} (σ : Fin 8) : Function.Injective (@tag d σ) := by
  intro i j h
  apply Fin.ext
  unfold tag at h
  split at h <;> split at h <;> omega

theorem tag_lt {d : ℕ} (σ : Fin 8) (i : Fin d) : tag σ i < 8*d+1 := by
  have hi := i.isLt
  have hσ := σ.isLt
  unfold tag
  split <;> omega

/-- All of a row's addresses occupy the finite radix and hence have quotient zero. -/
def Full (N d : ℕ) (σ : Fin 8) (β : ℕ) : Prop :=
  ∀ i : Fin d, address β (tag σ i) < N

theorem full_of_boxD {N d n β : ℕ} (σ : Fin 8) (hβ : β < n)
    (hN : let B := n * (8*d+1); (2 : ℝ) * B * (1 + Real.log B) ≤ N) :
    Full N d σ β :=
  fun i => PrivateAddress.boxD hβ (tag_lt σ i) hN

def rowAddress {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (i : Fin d) : Fin N :=
  ⟨address β (tag σ i), h i⟩

private abbrev FullRow (N d : ℕ) (σ : Fin 8) := {β : ℕ // Full N d σ β}

private def digit {N d : ℕ} (σ : Fin 8) (w : FullRow N d σ × Fin d) : Fin N :=
  rowAddress σ w.1.property w.2

private theorem digit_injective {N d : ℕ} (σ : Fin 8) :
    Function.Injective (@digit N d σ) := by
  intro w z h
  have hPair : (w.1.val, tag σ w.2) = (z.1.val, tag σ z.2) :=
    address_injective (congrArg Fin.val h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hPair)) (tag_injective σ (congrArg Prod.snd hPair))

private def act {N d : ℕ} (σ : Fin 8) (p : Fin N × Fin d) : Fin N × Fin d := by
  classical
  exact if h : ∃ w : FullRow N d σ × Fin d, digit σ w = p.1 then
    (digit σ (h.choose.1,p.2), h.choose.2)
  else p

private theorem act_row {N d : ℕ} (σ : Fin 8) (β : FullRow N d σ) (i j : Fin d) :
    act σ (digit σ (β,i),j) = (digit σ (β,j),i) := by
  have h : ∃ w : FullRow N d σ × Fin d, digit σ w = digit σ (β,i) := ⟨(β,i), rfl⟩
  have hw : h.choose = (β,i) := digit_injective σ h.choose_spec
  unfold act
  rw [dite_eq_left h, hw]

private theorem act_fixed {N d : ℕ} (σ : Fin 8) (p : Fin N × Fin d)
    (h : ¬ ∃ w : FullRow N d σ × Fin d, digit σ w = p.1) :
    act σ p = p := by
  unfold act
  rw [dite_eq_right h]

private theorem act_involutive {N d : ℕ} (σ : Fin 8) : Function.Involutive (@act N d σ) := by
  intro p
  by_cases h : ∃ w : FullRow N d σ × Fin d, digit σ w = p.1
  · obtain ⟨⟨β,i⟩, hi⟩ := h
    have hp : p = (digit σ (β,i),p.2) := Prod.ext hi.symm rfl
    rw [hp, act_row, act_row]
  · rw [act_fixed σ p h, act_fixed σ p h]

/-- Permute the full rows and fix every other digit–letter pair. -/
def permutation (N d : ℕ) (σ : Fin 8) : Equiv.Perm (Fin N × Fin d) :=
  (act_involutive σ).toPerm (act σ)

theorem permutation_row {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (i j : Fin d) :
    permutation N d σ (rowAddress σ h i,j) = (rowAddress σ h j,i) :=
  act_row σ ⟨β,h⟩ i j

theorem permutation_fixed {N d : ℕ} (σ : Fin 8) (p : Fin N × Fin d)
    (h : ∀ β (hβ : Full N d σ β) (i : Fin d), rowAddress σ hβ i ≠ p.1) :
    permutation N d σ p = p :=
  act_fixed σ p (fun ⟨w, hw⟩ => h w.1.val w.1.property w.2 hw)

theorem permutation_involutive (N d : ℕ) (σ : Fin 8) :
    Function.Involutive (permutation N d σ) :=
  act_involutive σ

private abbrev registerBasis (N d : ℕ) := EuclideanSpace.basisFun (Fin N × Fin d) ℂ

/-- The permutation acting on the full high register and auxiliary logical input. -/
def swap (N d : ℕ) (σ : Fin 8) : Unitary (Register (Fin N × Fin d)) (Register (Fin N × Fin d)) :=
  (registerBasis N d).equiv (registerBasis N d) (permutation N d σ)

theorem swap_ket {N d : ℕ} (σ : Fin 8) (p : Fin N × Fin d) :
    swap N d σ (ket p) = ket (permutation N d σ p) :=
  OrthonormalBasis.equiv_apply_basis _ _ _ _

theorem swap_ket_row {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (i j : Fin d) :
    swap N d σ (ket (rowAddress σ h i,j)) = ket (rowAddress σ h j,i) := by
  rw [swap_ket, permutation_row]

theorem swap_ket_fixed {N d : ℕ} (σ : Fin 8) (p : Fin N × Fin d)
    (h : ∀ β (hβ : Full N d σ β) (i : Fin d), rowAddress σ hβ i ≠ p.1) :
    swap N d σ (ket p) = ket p := by
  rw [swap_ket, permutation_fixed σ p h]

theorem swap_involutive (N d : ℕ) (σ : Fin 8) : Function.Involutive (swap N d σ) := by
  have hsym : (swap N d σ).symm = swap N d σ := by
    unfold swap
    rw [OrthonormalBasis.equiv_symm,
      (permutation_involutive N d σ).symm_eq_self_of_involutive]
  intro v
  nth_rw 1 [← hsym]
  exact (swap N d σ).symm_apply_apply v

/-- The positive bounded generator of the exact high exchange. -/
def generator (N d : ℕ) (σ : Fin 8) : Op (Register (Fin N × Fin d)) :=
  Real.pi • negativePart (swap N d σ)

theorem generator_nonnegative (N d : ℕ) (σ : Fin 8) : 0 ≤ generator N d σ :=
  smul_nonneg Real.pi_pos.le (negativePart_projection _ (swap_involutive N d σ)).nonneg

theorem generator_norm_le (N d : ℕ) (σ : Fin 8) : ‖generator N d σ‖ ≤ Real.pi := by
  rw [generator, norm_smul, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  exact mul_le_of_le_one_right Real.pi_pos.le
    (negativePart_projection _ (swap_involutive N d σ)).norm_le

theorem generator_selfAdjoint (N d : ℕ) (σ : Fin 8) : IsSelfAdjoint (generator N d σ) := by
  have h := (negativePart_projection _ (swap_involutive N d σ)).isSelfAdjoint
  simp [generator, IsSelfAdjoint, star_smul, h.star_eq]

private def rowEmbedding {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) :
    (Fin d × Fin d) ↪ (Fin N × Fin d) where
  toFun p := (rowAddress σ h p.1,p.2)
  inj' p q he := by
    have hi : (⟨β,h⟩, p.1) = ((⟨β,h⟩ : FullRow N d σ),q.1) :=
      digit_injective σ (congrArg Prod.fst he)
    exact Prod.ext (congrArg Prod.snd hi) (congrArg (fun x : Fin N × Fin d => x.2) he)

/-- The logical exchange register embedded on one full row. -/
def rowIso {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) :
    Iso (ExchangeRegister d) (Register (Fin N × Fin d)) :=
  labelIso (rowEmbedding σ h)

theorem rowIso_ket {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (i j : Fin d) :
    rowIso σ h (ket (i,j)) = ket (rowAddress σ h i,j) :=
  labelIso_ket (rowEmbedding σ h) (i,j)

theorem swap_rowIso {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (v : (ExchangeRegister d).E) :
    swap N d σ (rowIso σ h v) = rowIso σ h (PrivateLogical.swap d v) := by
  let A := (swap N d σ).toLinearIsometry.toContinuousLinearMap ∘L (rowIso σ h).toContinuousLinearMap
  let B := (rowIso σ h).toContinuousLinearMap ∘L (PrivateLogical.swap d).toLinearIsometry.toContinuousLinearMap
  have he : A = B := by
    apply onTotal (basisTotal (registerBasis d d).toHilbertBasis)
    rintro ⟨i,j⟩
    rw [OrthonormalBasis.coe_toHilbertBasis]
    change swap N d σ (rowIso σ h (ket (i,j))) = rowIso σ h (PrivateLogical.swap d (ket (i,j)))
    rw [rowIso_ket, swap_ket_row, PrivateLogical.swap_ket, rowIso_ket]
  exact DFunLike.congr_fun he v

theorem generator_rowIso {N d β : ℕ} (σ : Fin 8) (h : Full N d σ β) (v : (ExchangeRegister d).E) :
    generator N d σ (rowIso σ h v) = rowIso σ h (PrivateLogical.generator d v) := by
  change Real.pi • ((1 / 2 : ℂ) • (rowIso σ h v - swap N d σ (rowIso σ h v))) =
    rowIso σ h (Real.pi • ((1 / 2 : ℂ) • (v - PrivateLogical.swap d v)))
  rw [swap_rowIso]
  simp only [← Complex.coe_smul, map_smul, map_sub]

end QG.Scalar.Binding.PrivateRows
