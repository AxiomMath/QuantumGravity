import QG.Cutoffs.Identification
import QG.Cutoffs.Moving
import QG.Recognition.Products
import QG.Recognition.TimeAverage

/-! Fixed-site consequence of the induction in `sp:I:ct:one-action`. All levels act on the
same carrier. Use the actual subtracted energies and the common Stone fields. Dates may
vary with the degree and the wall. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.AtDegree
open ScalarModel Recognition

variable {c : Constants} {r : Regulator c} {a : Site} (h : FixedDegreeLimit r a)

abbrev finite (r : Regulator c) (a : Site) (m : ℕ × Wall) := (r.law a (some m)).dyn
abbrev entire (r : Regulator c) (a : Site) := (r.law a none).dyn

include h in
theorem shifted (v : (r.H a).E) :
    Tendsto (fun m => (finite r a m).energy.bounded (inverseShift id) v)
      (degreeTail a r.series) (𝓝 ((entire r a).energy.bounded (inverseShift id) v)) :=
  Spectral.subtractedStrong _ h.2.1 h.2.2.1 v

include h in
theorem energy {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f) (v : (r.H a).E) :
    Tendsto (fun m => (finite r a m).energy.bounded f v)
      (degreeTail a r.series) (𝓝 ((entire r a).energy.bounded f v)) :=
  Spectral.boundedContinuousLimits (shifted h) hf hb v

theorem field (z : Label) {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f)
    (v : (r.H a).E) :
    Tendsto (fun m => ((finite r a m).field z).bounded f v)
      (degreeTail a r.series) (𝓝 (((entire r a).field z).bounded f v)) := by
  apply Spectral.boundedContinuousLimits _ hf hb
  intro x
  apply tendsto_const_nhds.congr
  intro m
  have hg := (Spectral.inverseAtI ((finite r a m).field z)).graph x
  rw [show ((finite r a m).field z).operator = ((entire r a).field z).operator from
    sameField r a _ _] at hg
  have hr := (Spectral.inverseAtI _ _ _).mp hg
  rwa [add_sub_cancel_right] at hr

variable {Y : Type} [TopologicalSpace Y] {T : Set Y} {n : ℕ}
    (hT : IsCompact T)

include h hT in
private theorem date {f : Y → ℝ} (hf : Continuous f) (v : (r.H a).E) :
    MovingLimit (degreeTail a r.series)
      (fun m (x : T) => (finite r a m).S.act (.wait (f x)) v)
      (fun x => (entire r a).S.act (.wait (f x)) v) := by
  intro x
  simp only [Dynamics.wait]
  have hc : Continuous (Function.uncurry (fun y => forward c.hbar (f y))) := by
    unfold Function.uncurry forward
    fun_prop
  exact Spectral.boundedContinuousMoving
    (l := degreeTail a r.series ×ˢ 𝓝 x)
    (A := fun z : (ℕ × Wall) × T => (finite r a z.1).energy) (B := (entire r a).energy)
    (f := fun y => forward c.hbar (f y)) (p := Prod.snd) (t := x) (u := fun _ => v) (v := v)
    (fun u => (shifted h u).comp tendsto_fst) hT hc zero_le_one
    (fun _ _ _ => (forwardNorm _ _ _).le) tendsto_snd tendsto_const_nhds

include h in
private theorem fixed (e : Letter Label) (v : (r.H a).E) :
    Tendsto (fun m => letterOp (finite r a m) e v) (degreeTail a r.series)
      (𝓝 (letterOp (entire r a) e v)) := by
  cases e with
  | disp z => exact tendsto_const_nhds.congr fun m => (sameDisplacement r a (some m) z v).symm
  | wait t =>
    change Tendsto (fun m => (finite r a m).S.act (.wait t) v) _
      (𝓝 ((entire r a).S.act (.wait t) v))
    simp only [Dynamics.wait]
    exact energy h (by unfold forward; fun_prop) (forwardBB _ _) v

def LetterAt (r : Regulator c) (a : Site) (T : Set Y) (t : Y → Fin n → ℝ)
    (e : BoundedLetter n) : Prop :=
  ∀ v, MovingLimit (degreeTail a r.series)
    (fun m (x : T) => e.eval (finite r a m) (t x) v)
    (fun x => e.eval (entire r a) (t x) v)

include h hT in
theorem letters {t : Y → Fin n → ℝ} (ht : Continuous t) (e : BoundedLetter n) :
    LetterAt r a T t e ∧ LetterAt r a T t (.adj e) := by
  induction e with
  | fixed e =>
    refine ⟨fun v _ => (fixed h e v).comp tendsto_fst,fun v x => ?_⟩
    have he (D : Dynamics (r.H a) c.hbar) (u : Fin n → ℝ) :
        (BoundedLetter.adj (.fixed e)).eval D u = letterOp D (-e) := adjLetter D e
    simp only [he]
    exact (fixed h (-e) v).comp tendsto_fst
  | date i =>
    have hc := (continuous_apply i).comp ht
    refine ⟨fun v => date h hT hc v,fun v x => ?_⟩
    simp only [BoundedLetter.eval.eq_5,dateAdj]
    exact date h hT hc.neg v x
  | energy f hf hb =>
    refine ⟨fun v _ => (energy h hf hb v).comp tendsto_fst,fun v x => ?_⟩
    simp only [BoundedLetter.eval,boundedAdj _ hb]
    exact (energy h (f := star f) hf.star (bbStar hb) v).comp tendsto_fst
  | field z f hf hb =>
    refine ⟨fun v _ => (field z hf hb v).comp tendsto_fst,fun v x => ?_⟩
    simp only [BoundedLetter.eval,boundedAdj _ hb]
    exact (field z (f := star f) hf.star (bbStar hb) v).comp tendsto_fst
  | adj e ih =>
    refine ⟨ih.2,fun v x => ?_⟩
    simp only [BoundedLetter.eval,ContinuousLinearMap.adjoint_adjoint]
    exact ih.1 v x

end QG.Cutoffs.AtDegree
