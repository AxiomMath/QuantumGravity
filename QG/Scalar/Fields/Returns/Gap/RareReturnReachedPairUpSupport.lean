import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private cutDyad cutDyad_pos from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private orderedPlaneCoefficient orderedRow_contract reachedPairWave_odd reachedPairOrderedRow from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

variable {H : Hilbert}

private theorem zeroPlaneCoefficient (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) {z : Space3 × Space3} (hz : rareReturn_gapShell cut D n z = 0)
    (a b t : Component) : orderedPlaneCoefficient c cut D n z a b t = 0 := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨x,y⟩ | ⟨⟩ <;> rcases t with ⟨u,v⟩ | ⟨⟩ <;>
    simp [orderedPlaneCoefficient, rareReturn_gapMixedCoefficient, rareReturn_gapVertexCoefficient, rareReturn_openingPairKernel, hz]

private theorem aggregateEnergy_perm (c : Constants) {n : ℕ}
    (k : Shell n) (σ : Equiv.Perm (Fin n)) :
    (freeTotal c.hbar (k ∘ σ)).1 = (freeTotal c.hbar k).1 := by
  simp only [freeTotal_time, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun j => c.hbar * ‖k j‖)]

private theorem energySupport_symmetrize {n : ℕ} (c : Constants) (B : ℝ) {f : Sector n}
    (hf : ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → f k = 0) :
    ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → symmetrize f k = 0 := by
  have hAll := ae_all_iff.mpr fun σ : Equiv.Perm (Fin n) =>
    (shell_perm_preserving σ).quasiMeasurePreserving.ae hf
  filter_upwards [hAll] with k hk hE
  funext s
  have hZero (σ : Equiv.Perm (Fin n)) : f (k ∘ σ) = 0 :=
    hk σ (by rwa [aggregateEnergy_perm])
  simp only [symmetrize, hZero, Pi.zero_apply, Finset.sum_const_zero, zero_div]

private theorem pairWave_energySupport (S : Sectors H) (c : Constants) {B : ℝ}
    {v : H.E} (hv : (S.fock c.hbar).energy.P (Iic B) v = v) :
    ∀ᵐ k ∂volume, S.wave 2 v k ≠ 0 → (freeTotal c.hbar k).1 ≤ B := by
  have hE := (ShellObservable.charge c.hbar).spectral_event S (Prod.fst ⁻¹' Iic B)
    (measurable_fst measurableSet_Iic) 2 v
  change S.wave 2 ((S.fock c.hbar).energy.P (Iic B) v) =ᵐ[volume] _ at hE
  rw [hv] at hE
  filter_upwards [hE] with k hk hn
  by_contra! h
  apply hn
  simpa only [mem_preimage, ShellObservable.charge, mem_Iic, ite_eq_right (not_le_of_gt h)] using hk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem reachedPairOrderedRow_energySupport (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) {v : H.E} (hv : S.sign v = -v)
    {B₀ B : ℝ} (hClip : (S.fock c.hbar).energy.P (Iic B₀) v = v)
    (hB : B₀+2*c.hbar/cutDyad D.first n ≤ B) :
    ∀ᵐ k ∂volume, B < (freeTotal c.hbar k).1 → reachedPairOrderedRow S c cut D n v k = 0 := by
  let p (k : Shell 3) : Shell 2 := ![k 0+k 1,k 2]
  let hQ := physicalTensorPair_qmp
  filter_upwards [hQ.ae (reachedPairWave_odd S hv), hQ.ae (pairWave_energySupport S c hClip),
    hQ.ae ((S.valid 2 v).2.1 (Equiv.swap 0 1))] with k ho hIn hSwap hLarge
  have hBose (a : Spins 2) : S.wave 2 v ![k 2,k 0+k 1] (a ∘ Equiv.swap 0 1) =
      S.wave 2 v ![k 0+k 1,k 2] a := by
    have hp : p k ∘ Equiv.swap 0 1 = ![k 2,k 0+k 1] := by
      funext i
      fin_cases i <;> rfl
    have he := hSwap a
    change S.wave 2 v (p k ∘ Equiv.swap 0 1) (a ∘ Equiv.swap 0 1) = _ at he
    rwa [hp] at he
  funext s
  rw [← orderedRow_contract S c cut D n v k s ho.1 ho.2 hBose, Pi.zero_apply]
  by_cases hz : rareReturn_gapShell cut D n (k 0,k 1) = 0
  · simp only [zeroPlaneCoefficient c cut D n hz, zero_mul, Finset.sum_const_zero, mul_zero]
  by_cases hin : S.wave 2 v (p k) = 0
  · simp only [p] at hin
    rw [hin]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have he : (freeTotal c.hbar (p k)).1 ≤ B₀ := hIn hin
  have hspec : c.hbar * ‖k 2‖ ≤ B₀ := by
    rw [freeTotal_time, Fin.sum_univ_two] at he
    change c.hbar * ‖k 0+k 1‖ + c.hbar * ‖k 2‖ ≤ B₀ at he
    linarith only [he, mul_nonneg c.quantum.le (norm_nonneg (k 0+k 1))]
  have hN := (rareReturn_gapShell_support cut D n (k 0,k 1) hz).2.2.1
  have h₀ : ‖k 0‖ ≤ (cutDyad D.first n)⁻¹ := (hN 0).2.le
  have h₁ : ‖k 1‖ ≤ (cutDyad D.first n)⁻¹ := (hN 1).2.le
  have hUp : (freeTotal c.hbar k).1 ≤ B := by
    rw [freeTotal_time, Fin.sum_univ_three]
    rw [div_eq_mul_inv] at hB
    linarith only [hB, hspec, mul_le_mul_of_nonneg_left h₀ c.quantum.le,
      mul_le_mul_of_nonneg_left h₁ c.quantum.le]
  exact (not_le_of_gt hLarge hUp).elim

/-- The first two legs of the canonical output are in the matched dyad.
The spectator retains its original energy, so a window with the input
energy plus the two daughter energies fixes this output. -/
theorem rareReturn_reachedPair_canonicalUp_energyFixed (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) {v : H.E} (hv : S.sign v = -v)
    {B₀ B : ℝ} (hClip : (S.fock c.hbar).energy.P (Iic B₀) v = v)
    (hB : B₀+2*c.hbar/cutDyad D.first n ≤ B) :
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    (S.fock c.hbar).energy.P (Iic B) (T v) = T v := by
  intro T
  obtain ⟨hWave, hZero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n v
  have hs := energySupport_symmetrize c B (reachedPairOrderedRow_energySupport S c cut D n hv hClip hB)
  apply S.ext
  intro m
  have he := (ShellObservable.charge c.hbar).spectral_event S (Prod.fst ⁻¹' Iic B)
    (measurable_fst measurableSet_Iic) m (T v)
  change S.wave m ((S.fock c.hbar).energy.P (Iic B) (T v)) =ᵐ[volume] _ at he
  by_cases hm : m = 3
  · subst m
    filter_upwards [he, hWave, hs] with k hk hF hS
    rw [hk]
    by_cases h : (freeTotal c.hbar k).1 ≤ B
    · simp only [mem_preimage, ShellObservable.charge, mem_Iic, h, ite_true]
    · simp only [mem_preimage, ShellObservable.charge, mem_Iic, h, ite_false]
      rw [hF, hS (lt_of_not_ge h)]
  · filter_upwards [he, hZero m hm] with k hk hZ
    rw [hk, hZ, Pi.zero_apply, ite_self]

end QG.Scalar.Fields
