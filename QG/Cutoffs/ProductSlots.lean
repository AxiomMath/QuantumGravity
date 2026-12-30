import QG.Cutoffs.BoxLabels
import QG.Cutoffs.MovingField
import QG.Oscillator.ProductAction

/-! Represent every product of the finite comparisons in a single sample. The resolution
used for the projected labels can vary. The conversion works at every level on the same
carrier. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {c : Constants} {g s n : ℕ} (r : Regulator c) (a : Site)

private def productMark (i : Fin n) : ProductLetter → Mark n
  | .generator => .energy
  | .time _ => .heat i
  | .displacement _ => .disp i
  | .field _ => .gen i

private def productSlot (B D : Resolution g s) : ProductLetter → Label × Label × Date
  | .generator => (0,0,⟨0,le_rfl⟩)
  | .time ζ => (0,0,ζ)
  | .displacement z | .field z => (inFrame B D z,0,⟨0,le_rfl⟩)

private theorem productAction (B : Resolution a.g a.s) (l : Level) (i : Fin n)
    (q : ProductLetter) (z : Sample n) (hp : z.1 i = productSlot (r.basis a) B q)
    (ht : z.2 i = 0) {x y : (r.H a).E}
    (h : Graph (action (r.law a l).dyn z (productMark i q)) x y) :
    productStep c.quantum B (r.coordinates a) (r.law a l).dyn.energy q x y := by
  cases q with
  | generator => exact h
  | time ζ =>
    simp only [productMark,action,Recognition.everywhereGraph,hp,productSlot,ht] at h
    have he : flight (r.law a l).dyn ζ 0 = Oscillator.flight (r.law a l).dyn.energy ζ := by
      unfold flight flightFactor
      simp only [zero_div,Complex.ofReal_zero,mul_zero,add_zero]
      rfl
    rw [he] at h
    exact h
  | displacement u =>
    have he : disp c.quantum (r.basis a) (r.coordinates a) (inFrame (r.basis a) B u) =
        disp c.quantum B (r.coordinates a) u := by
      simpa only [one_smul] using frameDisp c.quantum (r.coordinates a) (r.basis a) B u 1
    simp only [productMark,action,Recognition.everywhereGraph,siteDisp,labelAt,hp,productSlot,
      ht,zero_smul,add_zero,he] at h
    exact h
  | field u =>
    simp only [productMark,action,siteField,labelAt,hp,productSlot,ht,zero_smul,add_zero,
      frameField] at h
    exact h

theorem productSlots (B : Resolution a.g a.s) (p : List ProductLetter) :
    ∃ w : Mixed p.length, ∃ z : Sample p.length, ∀ l X v,
      Runs (r.law a l).dyn X v →
      productGraph c.quantum B (r.coordinates a) (r.law a l).dyn.energy p v (X p.length w z) := by
  let f (i : Fin p.length) := productMark i (p.get i)
  let z : Sample p.length := (fun i => productSlot (r.basis a) B (p.get i),0)
  refine ⟨(List.finRange p.length).map f,z,fun l X v h => ?_⟩
  have hg (u : List (Fin p.length)) :
      productGraph c.quantum B (r.coordinates a) (r.law a l).dyn.energy (u.map p.get)
        v (X p.length (u.map f) z) := by
    induction u with
    | nil => exact (h.start _ z).symm
    | cons i u ih =>
      exact ⟨_,ih,productAction r a B l i (p.get i) z rfl rfl (h.step _ _ _ _)⟩
  simpa only [List.map_get_finRange] using hg (List.finRange p.length)

/-- Also identify the values at the given resolution, without any
choice of a Stone spectrum in the definition of the laws. -/
theorem computedAtSite (l : Level) {X : Values (r.H a)} {v : (r.H a).E}
    (h : Runs (r.law a l).dyn X v) (w : Mixed n) (z : Sample n) :
    productGraph c.quantum (r.basis a) (r.coordinates a) (r.law a l).dyn.energy
      (w.map (sampleLetter c.hbar z)) v (X n w z) := by
  induction w with
  | nil => exact (h.start _ _).symm
  | cons m w ih =>
    refine ⟨_,ih,?_⟩
    have hg := h.step n m w z
    cases m with
    | energy => exact hg
    | heat j => exact (Recognition.everywhereGraph _).mp hg
    | disp j =>
      have hd : (r.law a l).dyn.S.act (.disp (labelAt z j)) (X n w z) =
          X n (.disp j :: w) z := (Recognition.everywhereGraph _).mp hg
      rw [siteDisp] at hd
      exact hd
    | gen j =>
      change Graph ((r.law a l).dyn.field (labelAt z j)).operator _ _ at hg
      rw [siteField] at hg
      exact hg
    | dir j =>
      change Graph ((r.law a l).dyn.field (z.1 j).2.1).operator _ _ at hg
      rw [siteField] at hg
      exact hg

end QG.Cutoffs
