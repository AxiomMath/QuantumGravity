import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellApart
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement
import Mathlib.Data.Nat.Pairing

/-! Cell-indexed hard shapes on the original physical recoil fibres. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Binding.PrivateCellHard

open MovingComplement (Index Filling FillingSupported fillingWave recoilProfile_ae)
open MovingCellApart (Partition Chart hardTuple)
open MovingHardSpinProfiles (SignedBands ofHanded)
open private basisProfile_orthonormal basisProfile_read
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement
open private MovingComplement.basisProfile MovingComplement.profiles
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingComplement
open private MovingCellApart.hardSlots from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellApart

/-- Encode the clock dyad and cell index along with the unrestricted quotient. -/
def quotient (a : Cell) (q : ℕ) : ℕ :=
  Nat.pair (Nat.pair a.dyad a.index) q

@[simp] theorem quotient_mate (a : Cell) (q : ℕ) : quotient a.mate q = quotient a q := rfl

theorem quotient_eq_iff {a b : Cell} {q r : ℕ} :
    quotient a q = quotient b r ↔ (a.dyad = b.dyad ∧ a.index = b.index) ∧ q = r := by
  simp only [quotient, Nat.pair_eq_pair]

/-- The canonical hard profile on the signed band of the clock cell and quotient. -/
def hard (c : Constants) (a : Cell) (q J m : ℕ) : Shell a.hardCount → ℂ :=
  MovingComplement.hard c a (quotient a q) J m

theorem hard_measurable (c : Constants) (a : Cell) (q J m : ℕ) :
    Measurable (hard c a q J m) :=
  MovingComplement.hard_measurable c a _ J m

theorem hard_perm (c : Constants) (a : Cell) (q J m : ℕ)
    (π : Equiv.Perm (Fin a.hardCount)) (y : Shell a.hardCount) :
    hard c a q J m (y ∘ π) = hard c a q J m y :=
  MovingComplement.hard_perm c a _ J m π y

theorem hard_rotate (c : Constants) (a : Cell) (g : Rotation) (q J m : ℕ)
    (y : Shell a.hardCount) (hm : m < 2 * J + 1) :
    hard c a q J m (fun j => g.momentum (y j)) =
      ∑ l : Fin (2 * J + 1), (if a.positive then spinEntry g J m l else conj (spinEntry g J m l)) *
        hard c a q J l y :=
  MovingComplement.hard_rotate c a g _ J m y hm

theorem hard_mate (c : Constants) (a : Cell) (q J m : ℕ) (y : Shell a.hardCount) :
    hard c a.mate q J m (-y) = conj (hard c a q J m y) :=
  MovingComplement.hard_mate c a _ J m y

private theorem signedLabel_ne {a b : Cell} {q r : ℕ}
    (hp : a.parity = b.parity) (h : a ≠ b ∨ q ≠ r) :
    (quotient a q, a.positive) ≠ (quotient b r, b.positive) := by
  intro eq
  obtain ⟨hquot, hsign⟩ := Prod.mk.inj eq
  obtain ⟨⟨hdyad, hindex⟩, hr⟩ := quotient_eq_iff.mp hquot
  have hab : a = b := by
    cases a
    cases b
    dsimp only at hdyad hsign hp hindex
    subst_vars
    rfl
  exact h.elim (fun hn => hn hab) (fun hn => hn hr)

private theorem signedHard_apart {n : ℕ} {μ : Measure (Shell n)} (D : SignedBands μ)
    {q r J K i j : ℕ} {s t : Bool} {y : Shell n} (h : (q, s) ≠ (r, t))
    (ha : D.hard s q J i y ≠ 0) (hb : D.hard t r K j y ≠ 0) : False :=
  Set.disjoint_left.mp (D.side_disjoint h) (D.hard_mem_side ha) (D.hard_mem_side hb)

/-- At one hard occupation, distinct signed cells or quotients cannot
contribute to a common shape, for any rotation and magnetic labels. -/
theorem hard_apart (c : Constants) {a b : Cell} (hcount : a.hardCount = b.hardCount)
    {q r J K i j : ℕ} (h : a ≠ b ∨ q ≠ r) {y : Shell a.hardCount}
    (ha : hard c a q J i y ≠ 0)
    (hb : hard c b r K j (fun s => y (Fin.cast hcount.symm s)) ≠ 0) : False := by
  have hp : a.parity = b.parity := by
    have hc : (if a.parity then 8 else 9) = (if b.parity then 8 else 9) := hcount
    cases hap : a.parity <;> cases hbp : b.parity <;> simp [hap, hbp] at hc ⊢
  have hlabel := signedLabel_ne hp h
  rcases a with ⟨ad, as, ap, ai⟩
  rcases b with ⟨bd, bs, bp, bi⟩
  change ap = bp at hp
  subst bp
  cases ap
  · exact signedHard_apart (MovingComplement.profiles c (m := 7) (Or.inr rfl)) hlabel ha hb
  · exact signedHard_apart (MovingComplement.profiles c (m := 6) (Or.inl rfl)) hlabel ha hb

/-- Two charts at the same scale read the same set of hard slots. Distinct
cells or quotients therefore cannot have nonzero profiles in both charts. -/
theorem chart_apart (c : Constants) {a b : Cell} (hscale : a.scale = b.scale)
    {q r J K i j n l n' l' L : ℕ} (h : a ≠ b ∨ q ≠ r)
    {k : Shell L} {σ ρ : Spins L}
    {parts : Partition n a.hardCount l L} {other : Partition n' b.hardCount l' L}
    (A : Chart c a.scale parts k σ) (B : Chart c b.scale other k ρ)
    (ha : hard c a q J i (shape (hardTuple parts k)) ≠ 0)
    (hb : hard c b r K j (shape (hardTuple other k)) ≠ 0) : False := by
  have B' : Chart c a.scale other k ρ := hscale.symm ▸ B
  have hcount : a.hardCount = b.hardCount := by
    simpa only [Fintype.card_fin] using
      Fintype.card_congr ((MovingCellApart.hardSlots A).trans (MovingCellApart.hardSlots B').symm)
  rcases a with ⟨ad, as, ap, ai⟩
  rcases b with ⟨bd, bs, bp, bi⟩
  cases ap <;> cases bp
  all_goals try simp [Cell.hardCount] at hcount
  all_goals
    obtain ⟨π, hπ⟩ := A.hard_perm B'
    erw [hπ, vacancyShape_perm, hard_perm] at hb
    exact hard_apart c (by rfl) h ha hb

/-- Chart support for the hard constituent, allowing any quotient and spin
multiplet and the full travelling and filling occupations. -/
def event (c : Constants) (a : Cell) (L : ℕ) : Set (Shell L × Spins L) := {z |
  ∃ (n l : ℕ) (parts : Partition n a.hardCount l L),
    Chart c a.scale parts z.1 z.2 ∧ ∃ q J i, hard c a q J i (shape (hardTuple parts z.1)) ≠ 0}

theorem event_disjoint (c : Constants) {a b : Cell} (hscale : a.scale = b.scale)
    (hne : a ≠ b) (L : ℕ) : Disjoint (event c a L) (event c b L) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_, _, _, A, _, _, _, ha⟩ ⟨_, _, _, B, _, _, _, hb⟩
  exact chart_apart c hscale (Or.inl hne) A B ha hb

/-- Keep the digit, rotation type and magnetic index, reindexing only the quotient. -/
def reindexInternal (a : Cell) (i : Internal) : Internal :=
  (i.1, quotient a i.2.1, i.2.2.1, i.2.2.2)

theorem reindexInternal_injective (a : Cell) : Function.Injective (reindexInternal a) := by
  rintro ⟨d, q, J, i⟩ ⟨d', q', J', i'⟩ h
  simpa only [reindexInternal, Prod.mk.injEq, quotient_eq_iff, true_and] using h

def reindex (a : Cell) {N : ℕ} (i : Index N) : Index N :=
  ⟨reindexInternal a i.val, i.property⟩

theorem reindex_injective (a : Cell) {N : ℕ} : Function.Injective (reindex a (N := N)) :=
  fun _ _ h => Subtype.ext (reindexInternal_injective a (congrArg Subtype.val h))

private theorem reindexed_orthonormal (c : Constants) (a : Cell) (d : ℝ) (p : Space3)
    {N : ℕ} {fill : ∀ l, ℕ → Sector l} (F : Filling N fill)
    (hF : FillingSupported c d p N fill) :
    Orthonormal ℂ (MovingComplement.basisProfile c a d p F ∘ reindex a) :=
  (basisProfile_orthonormal c a d p F hF).comp (reindex a) (reindex_injective a)

/-- The canonical full fibre embedding using one cell's reindexed hard profiles. -/
def fibre {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) :
    FibreEmbedding X (MovingHardGeometry.hardMeasure c a) d p :=
  MovingFibreEmbedding.fibre (MovingFibreEmbedding.complementRead
    (reindexed_orthonormal c a d p F hF))

theorem complementRead {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) (i : Index X.digits) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c a).recoiling d p,
      let K := fibre X d p F hF
      K.remainingRead (K.complement (X.basis i)) q =
        if hardShape (a := a) (shape q.1) ∧
            (∀ k, frequency c (q.1 k) / d ∈ Ioo (1/10 : ℝ) (15/100)) ∧
            ‖Body.momentum c q.1‖ < d / 100 then
          ((MovingHardGeometry.hardMeasure c a).halfDensity q.1 : ℂ) *
            fill q.2.1 i.1.1 q.2.2.1 q.2.2.2 *
            hard c a i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)
        else 0 := by
  dsimp only
  change (fun q => MovingFibreEmbedding.complementRead
    (reindexed_orthonormal c a d p F hF) (X.basis i) q) =ᵐ[_] _
  rw [MovingFibreEmbedding.complementRead_basis]
  exact basisProfile_read c a d p F (reindex a i)

theorem complementRead_raw {c : Constants} {x : Realized c} {first : ℕ} {a : Cell}
    (X : ProductCoordinates x first a) (d : ℝ) (p : Space3)
    {fill : ∀ l, ℕ → Sector l} (F : Filling X.digits fill)
    (hF : FillingSupported c d p X.digits fill) (i : Index X.digits) :
    ∀ᵐ q ∂(MovingHardGeometry.hardMeasure c a).recoiling d p,
      let K := fibre X d p F hF
      K.remainingRead (K.complement (X.basis i)) q =
        ((MovingHardGeometry.hardMeasure c a).halfDensity q.1 : ℂ) *
          fillingWave fill i.1.1 q.2 * hard c a i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1) := by
  dsimp only
  change (fun q => MovingFibreEmbedding.complementRead
    (reindexed_orthonormal c a d p F hF) (X.basis i) q) =ᵐ[_] _
  rw [MovingFibreEmbedding.complementRead_basis]
  rcases a with ⟨dyad, s, parity, k⟩
  cases parity
  · exact recoilProfile_ae c (m := 7) (Or.inr rfl) s d p F (reindex ⟨dyad, s, false, k⟩ i)
  · exact recoilProfile_ae c (m := 6) (Or.inl rfl) s d p F (reindex ⟨dyad, s, true, k⟩ i)

end QG.Scalar.Binding.PrivateCellHard
