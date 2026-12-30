import QG.Foundations.WordKernel
import QG.Foundations.Removal
import Mathlib.Topology.UniformSpace.UniformConvergence

/- Theorem 1(i). The label topology and the cutoff systems are parameters. A coordinate may
occur several times, including on both sides of a Gram entry. -/
noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG

inductive Slot (Z : Type*) (d n : ℕ) where
  | fixed (b : Letter Z)
  | disp (i : Fin d)
  | wait (i : Fin n)

variable {Z : Type*} {d n : ℕ}

def fill (p : List (Slot Z d n)) (z : Fin d → Z) (t : Fin n → ℝ) : Word Z :=
  p.map fun
    | .fixed b => b
    | .disp i => .disp (z i)
    | .wait i => .wait (t i)

@[simp] theorem fill_fixed (w : Word Z) (z : Fin d → Z) (t : Fin n → ℝ) :
    fill (w.map Slot.fixed) z t = w := by
  simp [fill, Function.comp_def]

variable [AddCommGroup Z] [TopologicalSpace Z] {hbar : ℝ}
    {ι : Type*} {l : Filter ι} {E : ι → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    {S : ∀ a, System Z (E a) hbar} {k : Matrix (Word Z) (Word Z) ℂ}

/-- Use the Schwartz topology on Z in the scalar application. Uniformity on
    compact time sets holds at fixed labels. Only the limit is jointly continuous. -/
structure WordContinuity (S : ∀ a, System Z (E a) hbar) (l : Filter ι)
    (k : Matrix (Word Z) (Word Z) ℂ) : Prop where
  uniform : ∀ {d n : ℕ} (p q : List (Slot Z d n)) (z : Fin d → Z)
      (K : Set (Fin n → ℝ)), IsCompact K →
      TendstoUniformlyOn
        (fun a t => ⟪(S a).column (fill p z t), (S a).column (fill q z t)⟫_ℂ)
        (fun t => k (fill p z t) (fill q z t)) l K
  joint : ∀ {d n : ℕ} (p q : List (Slot Z d n)),
      Continuous fun x : (Fin d → Z) × (Fin n → ℝ) =>
        k (fill p x.1 x.2) (fill q x.1 x.2)

namespace WordContinuity

variable (h : WordContinuity S l k)

include h in
theorem pointwise (u v : Word Z) :
    Tendsto (fun a => ⟪(S a).column u, (S a).column v⟫_ℂ) l (𝓝 (k u v)) := by
  have hu := h.uniform (u.map Slot.fixed) (v.map Slot.fixed) (0 : Fin 0 → Z)
    {(0 : Fin 0 → ℝ)} isCompact_singleton
  simpa using hu.tendsto_at (Set.mem_singleton (0 : Fin 0 → ℝ))

variable {σ : Z → Z → ℝ}
    (pairing : ∀ z w, Tendsto (fun a => (S a).sigma z w) l (𝓝 (σ z w)))

/-- The convergence of the projected symplectic pairings is an array hypothesis. -/
def gram (h : WordContinuity S l k)
    (pairing : ∀ z w, Tendsto (fun a => (S a).sigma z w) l (𝓝 (σ z w))) :
    GramLimit S l := ⟨k, h.pointwise, σ, pairing⟩

variable [l.NeBot]

theorem displacement (x : (h.gram pairing).Space) :
    Continuous fun z => (h.gram pairing).act (.disp z) x := by
  apply (h.gram pairing).strongly_continuous Letter.disp _ x
  intro w z
  have hc := h.joint (.disp 0 :: w.map Slot.fixed : List (Slot Z 1 0))
    ((Letter.disp z :: w).map Slot.fixed)
  have hm : Continuous (fun y : Z => ((fun _ : Fin 1 => y), (0 : Fin 0 → ℝ))) := by
    fun_prop
  simpa [gram, Function.comp_def, fill] using hc.comp hm

theorem wait (x : (h.gram pairing).Space) :
    Continuous fun t => (h.gram pairing).act (.wait t) x := by
  apply (h.gram pairing).strongly_continuous Letter.wait _ x
  intro w t
  have hc := h.joint (.wait 0 :: w.map Slot.fixed : List (Slot Z 0 1))
    ((Letter.wait t :: w).map Slot.fixed)
  have hm : Continuous (fun s : ℝ => ((0 : Fin 0 → Z), (fun _ : Fin 1 => s))) := by
    fun_prop
  simpa [gram, Function.comp_def, fill] using hc.comp hm

/-- On the pilot's two-cutoff family the threshold works for all permitted
    shapes, degrees and walls at once, even for very unequal mode counts. -/
theorem rectangle {bg bs : ℕ} {J : ℕ → ℕ → ℕ}
    {H : Setting bg bs J → Type*}
    [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℂ (H a)]
    {A : ∀ a, System Z (H a) hbar}
    (hc : WordContinuity A (Setting.removal bg bs J) k)
    (p q : List (Slot Z d n)) (z : Fin d → Z)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ m, ∀ a : Setting bg bs J, m ≤ a.g → m ≤ a.s → ∀ t ∈ K,
      dist (k (fill p z t) (fill q z t))
        ⟪(A a).column (fill p z t), (A a).column (fill q z t)⟫_ℂ < ε :=
  Setting.eventually_removal.mp (Metric.tendstoUniformlyOn_iff.mp
    (hc.uniform p q z K hK) ε hε)

end WordContinuity
end QG
