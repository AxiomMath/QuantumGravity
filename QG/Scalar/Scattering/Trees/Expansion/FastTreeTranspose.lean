import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDual
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.PhaseSpace.Invariance

/-! Reverse a finite ordered word inside the Cartesian pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
open private sectorInner_add_left_of_memLp sectorInner_add_right_of_memLp
  from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

variable {ι κ : Type} {n m r d e : ℕ}

theorem fastTreePerm_dual (σ : Equiv.Perm (Fin m)) (v w : Sector m) :
    sectorInner w (fastTreePerm σ v) = sectorInner (fastTreePerm σ.symm w) v := by
  have hσ : MeasurePreserving (shellPermHomeomorph σ) volume volume := by
    rw [show ⇑(shellPermHomeomorph σ) = fun k : Shell m => k ∘ σ from
      funext (shellPermHomeomorph_apply σ)]
    exact shell_perm_preserving σ
  have he := hσ.integral_comp (shellPermHomeomorph σ).measurableEmbedding
    (fun k => ∑ i, conj (fastTreePerm σ.symm w k i) * v k i)
  rw [sectorInner,sectorInner,← he]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  let p : Spins m ≃ Spins m := Equiv.arrowCongr σ.symm (Equiv.refl _)
  dsimp only
  rw [← Equiv.sum_comp p (fun i => conj (fastTreePerm σ.symm w (shellPermHomeomorph σ k) i) *
    v (shellPermHomeomorph σ k) i)]
  have hp (i) : p i = i ∘ σ := rfl
  simp only [hp,shellPermHomeomorph_apply,fastTreePerm,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id]

theorem fastTreeSpin_dual (b : Spins m → ℂ) (v w : Sector m) :
    sectorInner w (fastTreeSpin b v) = sectorInner (fastTreeSpin (conj ∘ b) w) v := by
  simp only [sectorInner,fastTreeSpin,Function.comp_apply,map_mul,starRingEnd_self_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => Finset.sum_congr rfl fun _ _ => by ring

namespace FastTreeWalk

variable {c : Constants} {D : RareGapCut} {u : ℕ → ι → Sector n}
    {v : ℕ → ι → Sector m} {w : ℕ → κ → Sector r} {z : ℕ → κ → Sector m}

/-- Transfer every arrow of the right word to the left. The resulting
walk acts on the whole test family independently of the input packet. -/
theorem transpose (h : FastTreeWalk c D u d v) (hu : ∀ j a, FastTreeL2 (u j a))
    (hw : ∀ j b, FastTreeL2 (w j b)) (g : FastTreeWalk c D w e z) :
    ∃ y, FastTreeWalk c D w (e+d) y ∧ ∀ j a b,
      sectorInner (z j b) (v j a) = sectorInner (y j b) (u j a) := by
  induction h generalizing e with
  | start => exact ⟨_,g,fun _ _ _ => rfl⟩
  | zero =>
    exact ⟨_,.zero,fun _ _ _ => by simp [sectorInner]⟩
  | add h h' ih ih' =>
    obtain ⟨_,hp,ep⟩ := ih g
    obtain ⟨_,hq,eq⟩ := ih' g
    refine ⟨_,hp.add hq,fun j a b => ?_⟩
    rw [sectorInner_add_right_of_memLp (g.l2 hw j b) (h.l2 hu j a) (h'.l2 hu j a),
      sectorInner_add_left_of_memLp (hp.l2 hw j b) (hq.l2 hw j b) (hu j a),ep,eq]
  | spin _ b ih =>
    obtain ⟨_,hp,ep⟩ := ih (g.spin (conj ∘ b))
    exact ⟨_,hp,fun j a t => (fastTreeSpin_dual b _ _).trans (ep j a t)⟩
  | perm _ σ ih =>
    obtain ⟨_,hp,ep⟩ := ih (g.perm σ.symm)
    exact ⟨_,hp,fun j a t => (fastTreePerm_dual σ _ _).trans (ep j a t)⟩
  | split h V ih =>
    obtain ⟨_,hp,ep⟩ := ih (g.join V)
    refine ⟨_,by convert hp using 1; omega,fun j a b => ?_⟩
    exact ((V.regular c (lateShear c) D j).dual (h.l2 hu j a) (g.l2 hw j b)).trans (ep j a b)
  | join h V ih =>
    obtain ⟨_,hp,ep⟩ := ih (g.split V)
    refine ⟨_,by convert hp using 1; omega,fun j a b => ?_⟩
    refine Eq.trans ?_ (ep j a b)
    rw [← sectorInner_swap,← (V.regular c (lateShear c) D j).dual (g.l2 hw j b) (h.l2 hu j a),
      sectorInner_swap]
  | congr _ he ih =>
    obtain ⟨_,hp,ep⟩ := ih g
    exact ⟨_,hp,fun j a b => (sectorInner_congr (ae_eq_refl _) (he j a).symm).trans (ep j a b)⟩

end FastTreeWalk

end QG.Scalar.Scattering
