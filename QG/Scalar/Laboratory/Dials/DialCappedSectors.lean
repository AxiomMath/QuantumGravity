import QG.Scalar.Laboratory.Dials.DialPacketDensity
import QG.Scalar.Laboratory.Dials.DialRadialPackets
import QG.Scalar.Laboratory.Controls.LabPacketEnergy
import QG.Scalar.Fields.Occupation.FockSector

/-! Isolated packet sectors and their exact cap on radial products. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private dial_wave_count_iff from QG.Scalar.Laboratory.Dials.DialPacketDensity

variable {c : Constants} (x : Realized c)

/-- The original coherent vector on just its indicated number sector. -/
def dialCoherentSector (n : ℕ) (f : Amp) : x.H.E :=
  x.F.number.P ({(n : ℝ)} : Set ℝ) ((visitSectors x).expVec f)

theorem dialCoherentSector_wave (n m : ℕ) {f : Amp} (hf : Amplitude f) :
    x.F.wave m (dialCoherentSector x n f) =ᵐ[volume]
      if m = n then exponentialSector f m else 0 := by
  filter_upwards [x.F.count ({(n : ℝ)} : Set ℝ) (measurableSet_singleton _) m
    ((visitSectors x).expVec f), (visitSectors x).exponential hf m] with k hk h
  change x.F.wave m ((visitSectors x).expVec f) k = exponentialSector f m k at h
  unfold dialCoherentSector
  rw [hk, h, mem_singleton_iff, Nat.cast_inj]
  split_ifs <;> rfl

private theorem dialCoherentSector_eq_sub (n : ℕ) {f : Amp} (hf : Amplitude f) :
    dialCoherentSector x (n + 1) f =
      dialTruncatedCoherent x (n + 1) f - dialTruncatedCoherent x n f := by
  let S := visitSectors x
  let u := dialTruncatedCoherent x (n + 1) f
  let v := dialTruncatedCoherent x n f
  apply S.ext
  intro m
  change x.F.wave m (dialCoherentSector x (n + 1) f) =ᵐ[volume] S.wave m (u - v)
  have hneg : S.wave m (-v) =ᵐ[volume] -S.wave m v := by
    simpa only [neg_one_smul] using S.wave_smul m (-1 : ℂ) v
  have hsub : S.wave m (u - v) =ᵐ[volume] S.wave m u - S.wave m v := by
    simpa only [sub_eq_add_neg] using (S.wave_add m u (-v)).trans (EventuallyEq.rfl.add hneg)
  filter_upwards [dialCoherentSector_wave x (n + 1) m hf,
    dialTruncatedCoherent_wave x (n + 1) m hf, dialTruncatedCoherent_wave x n m hf, hsub]
    with k hM hU hV hSub
  change S.wave m u k = (if m ≤ n + 1 then exponentialSector f m else 0) k at hU
  change S.wave m v k = (if m ≤ n then exponentialSector f m else 0) k at hV
  rw [hM, hSub, Pi.sub_apply, hU, hV]
  by_cases hm : m = n + 1
  · subst m
    simp
  by_cases hl : m ≤ n
  · simp [hm, hl, hl.trans (Nat.le_succ _)]
  · have hr : ¬ m ≤ n + 1 := by omega
    simp [hm, hl, hr]

/-- Isolating a single sector of an annular orthogonal coherent amplitude
stays in the exact original truncated-coherent packet span. -/
theorem dialCoherentSector_mem {ι : Type} (e : ι → Amp) (n : ℕ)
    (f : RemainderAmplitude e) (hf : Annular f.val.val) :
    dialCoherentSector x n f.val.val ∈ dialPhysicalPacketSpace x e := by
  have hg (m : ℕ) : dialTruncatedCoherent x m f.val.val ∈ dialPhysicalPacketSpace x e :=
    Submodule.subset_span ⟨m, f, hf, rfl⟩
  cases n with
  | zero =>
    have h : dialCoherentSector x 0 f.val.val = dialTruncatedCoherent x 0 f.val.val := by
      apply (visitSectors x).ext
      intro m
      change x.F.wave m (dialCoherentSector x 0 f.val.val) =ᵐ[volume]
        x.F.wave m (dialTruncatedCoherent x 0 f.val.val)
      exact (dialCoherentSector_wave x 0 m f.val.property).trans
        (by simpa only [Nat.le_zero] using (dialTruncatedCoherent_wave x 0 m f.val.property).symm)
    exact h ▸ hg 0
  | succ n =>
    rw [dialCoherentSector_eq_sub x n f.val.property]
    exact (dialPhysicalPacketSpace x e).sub_mem (hg (n + 1)) (hg n)

/-- Support in radial products whose lower energies are at most the
input cap gives the sharp output cap on the same Fock carrier. -/
theorem dialEnergyCutoff_of_radialProducts {ι : Type*} (a b : ι → ℝ)
    {d δ D : ℝ} {N : ℕ} {v : x.H.E} (hδ : 0 ≤ δ)
    (hD : d + c.hbar * N * δ ≤ D) (hWidth : ∀ i, b i - a i ≤ δ)
    (hCount : x.F.number.P (Iic (N : ℝ)) v = v)
    (hSupport : ∀ n ≤ N, ∀ᵐ k : Shell n ∂volume, x.F.wave n v k ≠ 0 →
      ∃ p : Fin n → ι, (∀ j, k j ∈ dialRadialBand (a (p j)) (b (p j))) ∧
        ∑ j, c.hbar * a (p j) ≤ d) :
    x.F.energy.P (Iic D) v = v := by
  apply (labEnergyCutoff_iff_wave x D v).mpr
  intro n
  by_cases hn : n ≤ N
  · filter_upwards [hSupport n hn] with k hk hOutside
    by_contra hne
    obtain ⟨p, hp, hLow⟩ := hk hne
    have hLeg (j : Fin n) : c.hbar * ‖k j‖ ≤ c.hbar * a (p j) + c.hbar * δ := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ c.quantum.le
      have h := (hp j).2
      linarith [hWidth (p j)]
    have hEnergy : (freeTotal c.hbar k).1 ≤ d + c.hbar * N * δ := by
      rw [freeTotal_time]
      calc
        _ ≤ ∑ j : Fin n, (c.hbar * a (p j) + c.hbar * δ) :=
          Finset.sum_le_sum fun j _ => hLeg j
        _ = (∑ j : Fin n, c.hbar * a (p j)) + c.hbar * n * δ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ d + c.hbar * N * δ := by
          apply add_le_add hLow
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) c.quantum.le) hδ
    exact hOutside.not_ge (hEnergy.trans hD)
  · filter_upwards [(dial_wave_count_iff x v N).mp hCount n (Nat.lt_of_not_ge hn)]
      with _ hk _
    exact hk

end QG.Scalar.Laboratory
