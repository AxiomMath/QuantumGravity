import QG.ScalarModel.Fock

/-! Coordinate data for a completed symmetric Fock space, before choosing
the charge, displacements or any coupling constants. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel

structure Sectors (H : Hilbert) where
  wave : ∀ n, H.E → Sector n
  valid : ∀ n v, SymmetricSector (wave n v)
  inner : ∀ v w, HasSum (fun n => sectorInner (wave n v) (wave n w)) ⟪v,w⟫_ℂ
  full : ∀ f : ∀ n, Sector n, (∀ n, SymmetricSector (f n)) →
    Summable (fun n => (sectorInner (f n) (f n)).re) →
    ∃ v, ∀ n, wave n v =ᵐ[volume] f n

def productSector {n : ℕ} (f : Fin n → Amp) : Sector n :=
  fun k i => ∏ j, f j (k j) (i j)

theorem shell_perm_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun k : Shell n => k ∘ σ) volume volume := by
  have h : (fun k : Shell n => k ∘ σ) = MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm := by
    funext k i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [h]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space3) σ.symm

theorem screen_zero (k : Space3) : Screen k 0 := by
  simp [Screen]

theorem screen_add {k : Space3} {f g : Fibre} (hf : Screen k f) (hg : Screen k g) :
    Screen k (f + g) := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := hf
  obtain ⟨hg₁, hg₂, hg₃⟩ := hg
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, hf₁ i j, hg₁ i j]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hf₂, hg₂, add_zero]
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf₃ j, hg₃ j, add_zero]

theorem screen_smul {k : Space3} {f : Fibre} (c : ℂ) (hf : Screen k f) :
    Screen k (c • f) := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := hf
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · simp only [Pi.smul_apply, hf₁ i j]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf₂, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hf₃ j, mul_zero]

theorem sectorInner_congr {n : ℕ} {f f' g g' : Sector n}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : sectorInner f g = sectorInner f' g' := by
  apply integral_congr_ae
  filter_upwards [hf, hg] with k hfk hgk
  simp only [hfk, hgk]

end QG.Boson
