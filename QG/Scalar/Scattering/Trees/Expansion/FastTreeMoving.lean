import QG.Scalar.Scattering.Clustering.FastCubicTrial
import QG.Scalar.Scattering.Trees.Expansion.FastTreeFilter

/-! Moving factors on the four independent momenta. Successive
subsequence choices let each vertex use its own chronological prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

structure FastTreeMoving (f : ℕ → Shell 4 → ℂ) : Prop where
  measurable : ∀ j, AEMeasurable (f j) volume
  subseq : ∀ s : ℕ → ℕ, StrictMono s → ∃ a : ℕ → ℕ, StrictMono a ∧
    ∃ g : Shell 4 → ℂ, ∀ᵐ k ∂volume, Tendsto (fun j => f (s (a j)) k) atTop (𝓝 (g k))

namespace FastTreeMoving
variable {f g : ℕ → Shell 4 → ℂ}

theorem mul (h : FastTreeMoving f) (h' : FastTreeMoving g) :
    FastTreeMoving (fun j k => f j k * g j k) := by
  refine ⟨fun j => (h.measurable j).mul (h'.measurable j), fun s hs => ?_⟩
  obtain ⟨a,ha,u,hu⟩ := h.subseq s hs
  obtain ⟨b,hb,v,hv⟩ := h'.subseq (s ∘ a) (hs.comp ha)
  refine ⟨a ∘ b,ha.comp hb,fun k => u k * v k,?_⟩
  filter_upwards [hu,hv] with k hk hk'
  exact (hk.comp hb.tendsto_atTop).mul hk'

theorem star (h : FastTreeMoving f) : FastTreeMoving (fun j k => conj (f j k)) := by
  refine ⟨fun j => Complex.continuous_conj.measurable.comp_aemeasurable (h.measurable j),?_⟩
  intro s hs
  obtain ⟨a,ha,u,hu⟩ := h.subseq s hs
  exact ⟨a,ha,fun k => conj (u k),hu.mono fun k hk => Complex.continuous_conj.continuousAt.tendsto.comp hk⟩

theorem trial {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF : SmoothPackets c F P) {δ R : ℝ} (hδ : 0 < δ)
    (hp : ∀ p ∈ P, ∀ j, ‖p j‖ ∈ Icc (c.hbar * δ) (c.hbar * R))
    (u : ℕ → Sector n) (hu : ∀ l, u l ∈ F)
    (σ : Equiv.Perm (Fin n)) {X : Shell 4 → Shell n} (hX : Measurable X) (i : Spins n) :
    let q := fun j k => fastCubicTrial c σ (u j) (X k) i
    FastTreeMoving q ∧ (∃ B > 0, ∀ j k, ‖q j k‖ ≤ B) ∧
      ∀ j k, q j k ≠ 0 → ∀ b, ‖X k b‖ ∈ Icc δ R := by
  intro q
  obtain ⟨B,hB,h⟩ := fastCubic_trial hP hF hδ hp u hu
  obtain ⟨hm,hb,hs,hsub⟩ := h σ
  refine ⟨⟨fun j => ((hm j i).comp hX).aemeasurable,?_⟩,⟨B,hB,fun j k => hb j (X k) i⟩,
    fun j k => hs j (X k) i⟩
  intro s hmono
  obtain ⟨r,hr,v,hv⟩ := hsub s hmono
  exact ⟨r,hr,fun k => v (X k) i,ae_of_all _ fun k => hv (X k) i⟩

end FastTreeMoving

end QG.Scalar.Scattering
