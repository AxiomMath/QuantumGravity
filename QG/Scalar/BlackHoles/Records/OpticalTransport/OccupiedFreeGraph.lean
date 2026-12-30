import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedWaveDifferential
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! The additive free frequency on the original occupied flight columns. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel Boson Recognition
open QG.Scalar.Geometry (amplitudeSpace)
open private productSector_update_apply from QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedWaveDifferential

variable {c : Constants} {n : ℕ}

private theorem occupiedProduct_frequencies (v w : Fin n → amplitudeSpace)
    (h : ∀ j, ∀ᵐ k ∂volume, frameRep (w j) k =
      ((c.hbar * ‖k‖ : ℝ) : ℂ) • frameRep (v j) k) :
    ∀ᵐ k : Shell n ∂volume,
      (∑ j, symmetrize (productSector fun l => frameRep (Function.update v j (w j) l)) k) =
        ((freeTotal c.hbar k).1 : ℂ) • symmetrize (productSector fun l => frameRep (v l)) k := by
  let f := fun l => frameRep (v l)
  let g := fun l => frameRep (w l)
  have hae : ∀ᵐ k : Shell n ∂volume, ∀ (σ : Equiv.Perm (Fin n)) (j : Fin n),
      g j (k (σ j)) = ((c.hbar * ‖k (σ j)‖ : ℝ) : ℂ) • f j (k (σ j)) := by
    refine ae_all_iff.mpr fun σ => ae_all_iff.mpr fun j => ?_
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) (σ j)).ae (h j)
  filter_upwards [hae] with k hk
  funext a
  have hup (j : Fin n) :
      (fun l => frameRep (Function.update v j (w j) l)) = Function.update f j (g j) := by
    funext l
    by_cases hj : l = j
    · subst l
      simp [f, g]
    · simp [f, g, Function.update_of_ne hj]
  have hp (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      productSector (Function.update f j (g j)) (k ∘ σ) (a ∘ σ) =
        ((c.hbar * ‖k (σ j)‖ : ℝ) : ℂ) * productSector f (k ∘ σ) (a ∘ σ) := by
    rw [productSector_update_apply, Function.comp_apply, hk σ j]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [show productSector f = productSector (Function.update f j (f j)) by simp,
      productSector_update_apply]
    simp only [Function.comp_apply]
    ring
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symmetrize, hup]
  rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [hp, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [freeTotal_time, Equiv.sum_comp σ (fun j => c.hbar * ‖k j‖)]

/-- The true free Fock frequency graph is the sum of the leg frequency
images, including the vacuum sector. It holds on the actual realized
Hilbert space whenever the individual Lebesgue frequency images exist. -/
theorem occupiedProduct_energy_graph (x : Realized c) (v w : Fin n → amplitudeSpace)
    (h : ∀ j, ∀ᵐ k ∂volume, frameRep (w j) k =
      ((c.hbar * ‖k‖ : ℝ) : ℂ) • frameRep (v j) k) :
    Graph x.F.energy.operator (occupiedProduct x n v)
      (∑ j, occupiedProduct x n (Function.update v j (w j))) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  let u := occupiedProduct x n v
  let z := fun j => occupiedProduct x n (Function.update v j (w j))
  apply (QG.Scalar.Scattering.fock_energy_graph_wave x.F freqMeas _ _).mpr
  intro m
  have hsum := QG.Scalar.Fields.wave_sum S Finset.univ z m
  change x.F.wave m (∑ j, z j) =ᵐ[volume] ∑ j, x.F.wave m (z j) at hsum
  by_cases hm : m = n
  · subst m
    have hn : (∑ j, x.F.wave n (z j)) =ᵐ[volume]
        ∑ j, symmetrize (productSector fun l => frameRep (Function.update v j (w j) l)) :=
      eventuallyEq_sum fun j _ => (occupiedProduct_wave x _).1
    have hi := (occupiedProduct_wave x v).1
    filter_upwards [hsum, hn, hi, occupiedProduct_frequencies (c := c) v w h] with k hs hz hu he
    change x.F.wave n (∑ j, z j) k = _ • x.F.wave n u k
    rw [hs, hz, hu]
    simpa only [freq, Finset.sum_apply] using he
  · have hn : (∑ j, x.F.wave m (z j)) =ᵐ[volume] ∑ _ : Fin n, (0 : Sector m) :=
      eventuallyEq_sum fun j _ => (occupiedProduct_wave x _).2 m (Ne.symm hm)
    have hu := (occupiedProduct_wave x v).2 m (Ne.symm hm)
    filter_upwards [hsum, hn, hu] with k hs hz hu
    change x.F.wave m (∑ j, z j) k = _ • x.F.wave m u k
    change x.F.wave m u k = (0 : Sector m) k at hu
    simp only [hs, hz, hu, Finset.sum_const_zero, Pi.zero_apply, smul_zero]

end QG.Scalar.Records
