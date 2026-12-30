import QG.Approximation.Regulators.EvenSymbols
import QG.Approximation.Regulators.PairIdeal
import QG.Approximation.Symbols.Rectangles

/-! One step in the induction on rectangles (`sp:I:ct:one-action`). The replacement uses
the full inherited polynomial. Restrict only after extending the difference back to the
envelope. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {a b G S J K : ℕ} {hbar : ℝ} {A B : Counts}

theorem Counts.both (A : Counts) : 0 < A.g+A.s := Nat.add_pos_left A.hg _

theorem Counts.bounds {t : ℕ} (h : A.index ≤ t) : A.g ≤ t ∧ A.s ≤ t :=
  ⟨(le_countIndex _ _ A.hg).1.trans h,(le_countIndex _ _ A.hg).2.trans h⟩

abbrev AtCounts (a b : ℕ) (A : Counts) := Box a b → PhasePoly (A.g+A.s)

def onCount (A : Counts) (P : Box a b → PhasePoly (G+S)) : AtCounts a b A :=
  fun θ => resize G S A.g A.s (P θ)

def extendCount (G S : ℕ) (A : Counts) (P : AtCounts a b A) (θ : Box a b) :=
  resize A.g A.s G S (P θ)

variable {P U V : Box a b → PhasePoly (G+S)}

structure Adjustment (G S J : ℕ) (U : Box a b → PhasePoly (G+S)) : Prop where
  box : BoxPolynomial G S U
  high : ∀ θ, Above J (U θ)
  both : ∀ q θ, diagonalMap (keep G S q) (U θ) = 0

namespace Adjustment

theorem zero : Adjustment (a := a) (b := b) G S J (fun _ => 0) :=
  ⟨.zero,fun _ => Above.zero _ _,by simp⟩

theorem add (h : Adjustment G S J U) (h' : Adjustment G S J V) :
    Adjustment G S J (fun θ => U θ + V θ) :=
  ⟨h.box.add h'.box,fun θ => (h.high θ).add (h'.high θ),by simp [h.both,h'.both]⟩

theorem scale (h : Adjustment G S J U) {χ : Box a b → ℝ} (hc : Continuous χ) :
    Adjustment G S J (fun θ => (χ θ : ℂ) • U θ) :=
  ⟨h.box.smul hc (fun q θ _ _ => Or.inr (h.both q θ)),fun θ => (h.high θ).smul _,
    fun q θ => by rw [map_smul,h.both,smul_zero]⟩

theorem of_ideal {W : AtCounts a b A} (h : SymbolFamily W)
    (he : ∀ θ, RealEven (scalarSigns A.g A.s) (W θ))
    (hd : ∀ θ, PairIdeal hbar K (W θ)) (hJ : J ≤ K) :
    Adjustment G S J (extendCount G S A W) := by
  have hp (q θ) := (hd θ).pure A.hg A.hs q
  refine ⟨(box_of_realEven h he hp).resize G S,fun θ =>
    (((hd θ).above A.both).mono hJ).resize,?_⟩
  intro q θ
  exact (resize_diagonal (g := A.g) (s := A.s) (G := G) (S := S)
    (fun j => if scalarField j = q then 1 else 0) (W θ)).symm.trans
      ((congrArg (resize A.g A.s G S) (hp q θ)).trans (map_zero _))

end Adjustment

/-- Request the desired test on the output family, with arbitrary input and jet order. -/
def Replaceable (hbar : ℝ) (A : Counts) (Win : AtCounts a b A → Prop) :=
  ∀ (V : AtCounts a b A), BoxPolynomial A.g A.s V → ∀ K : ℕ,
    (∀ θ, (V θ).totalDegree ≤ K) → ∃ M : AtCounts a b A,
    SymbolFamily M ∧ (∀ θ, RealEven (scalarSigns A.g A.s) (M θ)) ∧
    (∀ θ, PairIdeal hbar K (M θ - V θ)) ∧ Win M

theorem Replaceable.update {Win : AtCounts a b A → Prop} (h : Replaceable hbar A Win)
    (hg : A.g ≤ G) (hs : A.s ≤ S) (hP : BoxPolynomial G S P) (hU : Adjustment G S J U) :
    ∃ V : Box a b → PhasePoly (G+S), Adjustment G S J V ∧
      Win (onCount A (fun θ => P θ + V θ)) ∧
      ∀ B : Counts, B.index < A.index → onCount B V = onCount B U := by
  let R := onCount A (fun θ => P θ + U θ)
  have hr : BoxPolynomial A.g A.s R := (hP.add hU.box).resize A.g A.s
  obtain ⟨k,hk⟩ := hr.family.degree
  obtain ⟨M,hm,he,hd,hw⟩ := h R hr (max J k)
    (fun θ => (hk θ).trans (le_max_right _ _))
  let W := extendCount G S A (fun θ => M θ - R θ)
  have hv : Adjustment G S J W := .of_ideal (hm.sub hr.family)
    (fun θ => (he θ).sub (hr.parities θ)) hd (le_max_left _ _)
  have heq : onCount A (fun θ => P θ + (U θ + W θ)) = M := by
    funext θ
    change resize G S A.g A.s (P θ + (U θ + W θ)) = M θ
    rw [← add_assoc,map_add,show W θ = resize A.g A.s G S (M θ - R θ) from rfl,
      resize_up_down hg hs]
    change R θ + (M θ - R θ) = _
    abel
  refine ⟨_,hU.add hv,heq.symm ▸ hw,?_⟩
  intro B hb
  funext θ
  change resize G S B.g B.s (U θ + W θ) = resize G S B.g B.s (U θ)
  have hz : resize G S B.g B.s (W θ) = 0 :=
    (hd θ).earlier hg hs (earlier_misses hb)
  rw [map_add,hz,add_zero]

end QG.Approximation
