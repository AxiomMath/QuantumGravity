import QG.Approximation.GramKernels.ReflectedWords
import QG.Approximation.GramKernels.ReflectedPair
import QG.Approximation.GramKernels.FullPairingStage

/-! Reflection of the actual mixed Gram matrix and the virtual expansion with the same scalar isometry. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


namespace Mirror

variable {ι : Type} {H : Hilbert} {h : ℝ} {D : Dynamics H h} {S : Sectors H}
    {L : LabelLists} {j : ℕ} {K : Set Label} {s t : ℂ} {x y : H.E}

variable (m : Mirror)

def adjust (s t : ℂ) (w : List Pulse) (r : ℂ) :=
  conj (m.parity s) * m.parity t * m.weight w * m.val r

theorem squared (hs : s = 1 ∨ s = -1) : m.parity s * m.parity s = 1 := by
  rcases hs with rfl|rfl <;> cases hm : m.1 <;> simp [parity,hm]

theorem mod_one (hs : s = 1 ∨ s = -1) : ‖m.parity s‖ = 1 := by
  rcases hs with rfl|rfl <;> cases hm : m.1 <;> simp [parity,hm]

theorem dist_eq (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (w : List Pulse) (r q : ℂ) : dist (m.adjust s t w r) (m.adjust s t w q) = dist r q := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,adjust,adjust,← mul_sub,← map_sub,norm_mul,
    norm_mul,norm_mul,Complex.norm_conj,m.mod_one hs,m.mod_one ht,m.weight_norm,m.val_norm]
  simp

theorem gram {c : Constants} {C : Continuum c.hbar} {S : Sectors C.H}
    (ha : LetterSymmetries S C.D.S) {x y : C.H.E}
    (hx : (current C.D).ReadyAt x) (hy : (current C.D).ReadyAt y)
    (px : S.mate x = x) (qx : S.sign x = s • x)
    (py : S.mate y = y) (qy : S.sign y = t • y)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (u w : List Pulse) :
    m.adjust s t (foldPair u w)
      ⟪(current C.D).act (m.change u) x,(current C.D).act (m.change w) y⟫_ℂ =
      ⟪(current C.D).act u x,(current C.D).act w y⟫_ℂ := by
  have law := full_law (D := C.D) C.skew
  have hm : (current C.D).ReadyAt (m.onSpace S y) := by
    rw [m.on_line py qy]
    exact (hy.scale _).1
  have he := m.on_word ha law hy hm (foldPair u w) x
  rw [m.on_line px qx,m.on_line py qy,(hy.scale _).2,inner_smul_left,inner_smul_right,
    m.fold] at he
  rw [adjust,law.fold hx hy,law.fold hx hy,mul_assoc _ (m.weight _),← he]
  calc
    _ = conj (m.parity s * m.parity s) * (m.parity t * m.parity t) *
        ⟪x,(current C.D).act (foldPair u w) y⟫_ℂ := by rw [map_mul]; ring
    _ = _ := by rw [m.squared hs,m.squared ht,map_one,one_mul,one_mul]

end Mirror

variable {ι : Type} {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar}
    {C : Continuum c.hbar} {k j : ℕ} {V : ActivePlane} {L : LabelLists} {B δ ε : ℝ}


theorem Responds.reflected {S : Sectors C.H} {l : ℕ → ℕ} {d : Levels k}
    {v : Fin k → C.H.E} {E : Expansion (c := c) V C.D k}
    (hr : Responds (c := c) C.D L j v E ε) (a : PricedLists (c := c) C.D L l)
    (hm : Mirrors L) (ha : LetterSymmetries S C.D.S)
    (hv : ∀ i, v i ∈ admissible C.D S (d.sign i))
    (m : Mirror) (i t : Fin k) (u w) (hu : L.tested j u) (hw : L.tested j w) :
    dist (m.adjust (d.sign i) (d.sign t) (foldPair u w)
      (E.answer i t (m.change (foldPair u w))))
      ⟪(current C.D).act u (v i),(current C.D).act w (v t)⟫_ℂ ≤ ε := by
  obtain ⟨h₁,p₁,q₁⟩ := hv i
  obtain ⟨h₂,p₂,q₂⟩ := hv t
  rw [← m.gram (C := C) ha (a.stable.ready h₁) (a.stable.ready h₂) p₁ q₁ p₂ q₂
    (d.parity i) (d.parity t),m.dist_eq (d.parity i) (d.parity t),m.fold]
  exact hr i t _ _ (m.test hm hu) (m.test hm hw)

end QG.Approximation
