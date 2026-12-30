import QG.Approximation.Symbols.ResizeSlots
import QG.Approximation.Symbols.BoxPolynomial

/-! Polynomial restriction and extension before quantization. Each map deletes missing pairs and preserves degree on the retained words. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s G S a b d : ℕ}

def transferLetter (G S : ℕ) (i : Slot g s) : PhasePoly (G+S) :=
  match i.change G S with
  | some j => X j.coord
  | none => 0

def resize (g s G S : ℕ) : PhasePoly (g+s) →ₐ[ℂ] PhasePoly (G+S) :=
  aeval (fun v => transferLetter G S (Slot.decode (g := g) (s := s) v))

theorem resize_slot (i : Slot g s) :
    resize g s G S (X i.coord) = transferLetter G S i := by simp [resize]

theorem resize_up (hg : g ≤ G) (hs : s ≤ S) (i : Slot g s) :
    resize g s G S (X i.coord) = X (i.up hg hs).coord := by
  rw [resize_slot,transferLetter,Slot.change_of_le hg hs]

theorem resize_down (hg : g ≤ G) (hs : s ≤ S) (i : Slot g s) :
    resize G S g s (X (i.up hg hs).coord) = X i.coord := by
  rw [resize_slot,transferLetter,Slot.change_up]

theorem resize_missing {i : Slot g s} (h : i.change G S = none) :
    resize g s G S (X i.coord) = 0 := by rw [resize_slot,transferLetter,h]

theorem resize_letter (v : Variable (g+s)) :
    resize g s G S (X v) = 0 ∨ ∃ w, resize g s G S (X v) = X w := by
  let i := Slot.decode (g := g) (s := s) v
  rw [← show i.coord = v from Slot.coord_decode _,resize_slot,transferLetter]
  cases i.change G S with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨_,rfl⟩

theorem resize_up_down (hg : g ≤ G) (hs : s ≤ S) (A : PhasePoly (g+s)) :
    resize G S g s (resize g s G S A) = A := by
  have he : (resize G S g s).comp (resize g s G S) = AlgHom.id ℂ (PhasePoly (g+s)) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨i,rfl⟩ := (Slot.coordinates g s).surjective v
    change resize G S g s (resize g s G S (X i.coord)) = X i.coord
    rw [resize_up hg hs,resize_down hg hs]
  exact DFunLike.congr_fun he A

theorem resize_homogeneous {A : PhasePoly (g+s)} (h : A.IsHomogeneous d) :
    (resize g s G S A).IsHomogeneous d := by
  have ht (v : Variable (g+s)) : (transferLetter G S (Slot.decode (g := g) (s := s) v)).IsHomogeneous 1 := by
    unfold transferLetter
    split
    · exact isHomogeneous_X ..
    exact isHomogeneous_zero ..
  unfold resize
  simpa only [one_mul] using h.aeval _ ht

theorem resize_component (A : PhasePoly (g+s)) (d : ℕ) :
    resize g s G S (homogeneousComponent d A) =
      homogeneousComponent d (resize g s G S A) := by
  rw [← A.sum_homogeneousComponent]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := homogeneousComponent_isHomogeneous i A
  rw [homogeneousComponent_of_mem hi,
    homogeneousComponent_of_mem (resize_homogeneous (G := G) (S := S) hi)]
  split <;> simp

theorem resize_degree (A : PhasePoly (g+s)) :
    (resize g s G S A).totalDegree ≤ A.totalDegree := by
  conv_lhs => rw [← A.sum_homogeneousComponent,map_sum]
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i hi => ?_)
  exact (resize_homogeneous (homogeneousComponent_isHomogeneous i A)).totalDegree_le.trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem resize_radius (hg : g ≤ G) (hs : s ≤ S) :
    resize G S g s (radiusSq (G+S)) = radiusSq (g+s) := by
  rw [radiusSq,radiusSq,map_sum,← Slot.sum_slot,← Slot.sum_slot (g := g) (s := s)]
  apply Slot.sum_down hg hs
  · intro i
    rw [map_pow,resize_down]
  intro i hi
  rw [map_pow,resize_missing hi,zero_pow (by decide)]

theorem resize_radial (hg : g ≤ G) (hs : s ≤ S) (d : ℕ) :
    resize G S g s (symbol (radialLayer (G+S) d)) = symbol (radialLayer (g+s) d) := by
  unfold radialLayer
  split
  · rw [radial_symbol,radial_symbol,map_smul,map_pow,resize_radius hg hs]
  simp [symbol]

end QG.Approximation
