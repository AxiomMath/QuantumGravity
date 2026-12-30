import QG.Scalar.Laboratory.Communication.Probes.SymbolPrice

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

theorem SymbolPrice.congr {A D : SplitSymbol} (hA : SymbolPrice c S R A)
    (he : ∀ (n : ℕ) (f g : Amp), Amplitude f → Amplitude g →
      ∀ᵐ p ∂volume, A n p f g = D n p f g) : SymbolPrice c S R D := by
  obtain ⟨B, hB, hA⟩ := hA
  refine ⟨B, hB, ?_⟩
  intro ρ hρ
  obtain ⟨M, hM, hA⟩ := hA ρ hρ
  refine ⟨M, hM, ?_⟩
  intro r
  obtain ⟨W, hE, hN, hL⟩ := hA r
  refine ⟨W, ?_, hN, hL⟩
  intro n f g hf hg y z hy hz
  obtain ⟨hI, hEntry⟩ := hE n f g hf hg y z hy hz
  have hEq : symbolEntry R ρ r A n f g =ᵐ[volume] symbolEntry R ρ r D n f g := by
    filter_upwards [he n f g hf hg] with p hp
    simp only [symbolEntry, hp]
  exact ⟨hI.congr hEq, hEntry.trans (congrArg (fun v => v * Complex.exp (pairAmp f g))
    (integral_congr_ae hEq))⟩

theorem SymbolPrice.zero (c : Constants) (S : Sectors H) (R : Smoothing) :
    SymbolPrice c S R 0 := by
  refine ⟨0, le_rfl, fun ρ _ => ⟨0, le_rfl, fun r => ⟨fun _ => 0, ?_, ?_, ?_⟩⟩⟩
  · intro n f g _ _ y z _ _
    have hEntry : symbolEntry R ρ r 0 n f g = 0 := by
      funext p
      simp [symbolEntry]
    simp [hEntry]
  · intro n
    simp
  · intro v y z _ _
    refine ⟨0, ?_, by simp⟩
    simpa only [zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H.E)) atTop (𝓝 0))

theorem SymbolPrice.sum {ι : Type} (s : Finset ι) (F : ι → SplitSymbol)
    (h : ∀ i ∈ s, SymbolPrice c S R (F i)) :
    SymbolPrice c S R (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using SymbolPrice.zero c S R
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QG.Scalar.Measurements.Laboratory
