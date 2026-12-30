import QG.Approximation.FiniteNets.LetterPrice
import QG.Approximation.FiniteNets.SignedResolution

/-! One Fourier order for all words through a fixed length. Higher powers at successive suffixes are fixed before choosing the radius of the test set. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {x : H.E}
    {p q l n : ℕ} {R C M : ℝ} {K : Set Label}

theorem Price.single (a : Price D p q l R C) (hR : 1 ≤ R)
    (hx : x ∈ regularSet D.energy) (e : Pulse) (he : ‖gauge l e.label‖ ≤ R) :
    grade D.energy p (now (current D) e x) ≤ C*R * grade D.energy q x := by
  have hc := zero_le_one.trans a.one
  cases e with
  | move z =>
    rw [now_move]
    exact (a.move z he x hx).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc hR) (grade_nonneg ..))
  | field z =>
    exact (a.field z x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hc) (grade_nonneg ..))

theorem Variation.small (a : Variation D q l R M) (hx : x ∈ regularSet D.energy)
    (hK : TotallyBounded (gauge l '' K)) (h : ∀ z ∈ K, ‖gauge l z‖ ≤ R) :
    TotallyBounded ((fun e => now (current D) e x) '' PulseIn K) := by
  let B := M * grade D.energy q x + 1
  have hm := a.positive
  have hg := grade_nonneg D.energy q x
  have hb : 0 < B := by unfold B; positivity
  have he (z w : Label) : M * dist (gauge l z) (gauge l w) * grade D.energy q x ≤
      B * dist (gauge l z) (gauge l w) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
  have hs := tb_lipschitz (g := fun z => pushLabel D z x) hK hb
    fun z _ w hw => (a.move x hx z w (h w hw)).trans (he z w)
  have ht := tb_lipschitz (g := fun z => readLabel D z x) hK hb
    fun z _ w _ => (a.read x hx z w).trans (he z w)
  apply (hs.union ht).subset
  rintro _ ⟨e,he,rfl⟩
  cases e with
  | move z => exact Or.inl ⟨z,he,(now_move ..).symm⟩
  | field z => exact Or.inr ⟨z,he,rfl⟩

inductive WordPrices (D : Dynamics H hbar) (l : ℕ) : ℕ → ℕ → Prop
  | nil (p : ℕ) : WordPrices D l p 0
  | cons {p q n : ℕ} : p+1 ≤ q →
      (∀ R : ℝ, 1 ≤ R → ∃ C M, Price D p q l R C ∧ Variation D q l R M) →
      WordPrices D l (2*q) n → WordPrices D l p (n+1)

theorem Priced.word (a : Priced D) (hw : Cutoffs.HalfStep D) (p n : ℕ) :
    ∃ l, ∀ l' ≥ l, WordPrices D l' p n := by
  induction n generalizing p with
  | zero => exact ⟨0,fun _ _ => .nil p⟩
  | succ n ih =>
    obtain ⟨q,m,hq,hm⟩ := a.letter hw p
    obtain ⟨l,hl⟩ := ih (2*q)
    exact ⟨max m l,fun l' h => .cons hq
      (hm l' (le_of_max_le_left h)) (hl l' (le_of_max_le_right h))⟩

theorem WordPrices.controlled (a : WordPrices D l p n)
    (hs : Preserved (current D) (regularSet D.energy)) (hK : TotallyBounded (gauge l '' K)) :
    Controlled D K p n := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  have hb : ∀ z ∈ K, ‖gauge l z‖ ≤ max 1 R :=
    fun _ hz => le_max_of_le_right (hR _ (mem_image_of_mem _ hz))
  induction a with
  | nil => exact .nil _
  | @cons p q n hq hc _ ih =>
    obtain ⟨C,M,hC,hM⟩ := hc _ (le_max_left 1 R)
    exact .cons ⟨hq,le_max_left _ (C * max 1 R),hs,fun e he x hx =>
      (hC.single (le_max_left ..) hx e (hb _ he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (grade_nonneg ..)),
      fun x hx => hM.small hx hK hb⟩ ih

end QG.Approximation
