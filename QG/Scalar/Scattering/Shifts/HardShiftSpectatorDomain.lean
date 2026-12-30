import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.Shifts.HardShiftDomain

/-! The hard-shift pairing is defined on the actual active slices of
symmetric bosonic Fock vectors with arbitrary spectators. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator

private def activePermutation {r : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (r+n)) :=
  (finSumFinEquiv (m := r) (n := n)).symm.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin n))).trans finSumFinEquiv)

private theorem append_comp_activePermutation {Y : Type*} {r n : ℕ}
    (f : Fin r → Y) (g : Fin n → Y) (σ : Equiv.Perm (Fin r)) :
    Fin.append f g ∘ activePermutation n σ = Fin.append (f ∘ σ) g := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [activePermutation]
  · simp [activePermutation]

theorem spectator_cartesian_symmetric {c : Constants} {x : Realized c} (r n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume, SymmetricSector (cartesian c (spectator (r := r) x v k a)) := by
  let f (k : Shell n) : Sector r :=
    fun p i => x.F.wave (r+n) v (Fin.append p k) (Fin.append i a)
  have hperm (σ : Equiv.Perm (Fin r)) :
      ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell r ∂volume, ∀ i,
        f k (p ∘ σ) (i ∘ σ) = f k p i := by
    apply Measure.ae_ae_of_ae_prod
      (p := fun z : Shell n × Shell r => ∀ i, f z.1 (z.2 ∘ σ) (i ∘ σ) = f z.1 z.2 i)
    filter_upwards [(append_swap_volume_preserving r n).quasiMeasurePreserving.ae
      ((x.F.valid (r+n) v).2.1 (activePermutation n σ))] with z hz i
    simpa only [f, append_comp_activePermutation] using hz (Fin.append i a)
  filter_upwards [spectator_cartesian_ordered r n v a, ae_all_iff.mpr hperm] with k hO hperm
  have h : cartesian c (spectator (r := r) x v k a) =ᵐ[volume] f k :=
    ae_cartesian_invariant c (f k)
  refine ⟨hO.1, fun σ => ?_, hO.2⟩
  filter_upwards [h, (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae h, hperm σ]
    with p h₁ h₂ hp i
  rw [h₂, h₁, hp i]

theorem lowerClock_shiftDomain {c : Constants} {x : Realized c} {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (n : ℕ) (u v : x.H.E) (a : Spins n) :
    ∀ᵐ k : Shell n ∂volume,
      Canonical.HardShift.Domain (hardShiftData c hB hsmall) (spectator (r := 2) x u k a) ∧
      SymmetricSector (cartesian c (spectator (r := 3) x v k a)) := by
  filter_upwards [spectator_cartesian_symmetric 2 n u a, spectator_cartesian_symmetric 3 n v a]
    with k hu hv
  exact ⟨hardShiftData_domain c hB hsmall hu, hv⟩

end QG.Scalar.Scattering
