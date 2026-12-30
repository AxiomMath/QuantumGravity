import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourFiniteGraph
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows

/-! The count-cut defect of the installed finite colour generators. -/

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {c : Constants} {N : ℕ} {H : Hilbert}

/-- The reference uses the same finite colour prefix and full energy
compression, replacing only its occupation profile by the auxiliary plateau. -/
def idealColourCutReferencePrefix (w : SplittingWindows N c) (S : Sectors H)
    (V : ℕ → ℕ → Op H) (i : Fin 2) (M k : ℕ) : Op H :=
  ∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, idealColourCutShell w S n (V k n)

/-- The literal finite colour generators agree with their uncut references
on the joint laboratory window, uniformly over both finite indices.
On the full energy window the applied defect has polynomial norm. -/
theorem idealColourCut_installed_prefix
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (S : Sectors H)
    (U : Fin 2 → ℕ → ℕ → Op H)
    (hRows : ∀ (i : Fin 2) (k n : ℕ), IdealColourCutRow P R ρ w S ((2*w.C₁+1)*((k : ℝ)+1))
      n (w.cap n) (w.F n) (U i k n)) :
    ∃ (V : ℕ → ℕ → Op H) (C : ℝ), 0 ≤ C ∧
      (∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
        IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V k n)) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ i M k,
        ‖(idealColourFinitePrefix w S U i M k - idealColourCutReferencePrefix w S V i M k).comp
          ((S.fock c.hbar).energy.P (Iic D))‖ ≤ C*(1+D)^250) ∧
      ∀ᶠ L : ℝ in atTop, ∀ i M k v,
        (S.fock c.hbar).energy.P (Iic (L^(1/1000 : ℝ))) v = v →
        ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8 : ℝ))) v = v →
        idealColourFinitePrefix w S U i M k v = idealColourCutReferencePrefix w S V i M k v := by
  have hCap (n : ℕ) : w.cap n ≤ 2*idealColourCutCount w n := (hw.cap n).le
  have hOne (n a : ℕ) (ha : (a : ℝ) < idealColourCutCount w n) : w.F n a = 1 := by
    have ha' : a < idealColourCutCount w n := Nat.cast_lt.mp ha
    have hm : 0 < idealColourCutCount w n := (Nat.zero_le a).trans_lt ha'
    rw [hw.value]
    exact (occupation_spec c hm a).2.1 ha'.le
  let d (k : ℕ) := (2*w.C₁+1)*((k : ℝ)+1)
  have hd (k : ℕ) : 0 ≤ d k := by
    have hC : 0 ≤ w.C₁ := by linarith [w.energy, c.quantum]
    dsimp only [d]
    positivity
  choose V hV using fun k => idealColourCut_reference_rows P R hρ hρ₀ hρ₁ w S (d k) (hd k)
  obtain ⟨C, hC, hNorm⟩ := idealColourCut_finite_norm P R hρ hρ₀ hρ₁ w S hCap hOne
  refine ⟨V, C, hC, hV, ?_, ?_⟩
  · intro D hD i M k
    have h := hNorm (d k) D (hd k) hD (U i k) (V k) (hRows i k) (hV k)
      (wickVertexDyadic_colourBlockPrefix w.d i M)
    rw [Finset.sum_sub_distrib] at h
    exact h
  · filter_upwards [idealColourCut_shell_agrees P R ρ w S hOne] with L hL
    intro i M k v he hs
    let ev := ContinuousLinearMap.apply ℂ H.E v
    change ev (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, idealColourCutShell w S n (U i k n)) =
      ev (∑ n ∈ wickVertexDyadic_colourBlockPrefix w.d i M, idealColourCutShell w S n (V k n))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun n _ => hL (d k) n (U i k n) (V k n)
      (hRows i k n) (hV k n) v he hs)

end QG.Scalar.Dynamics.Radiation
