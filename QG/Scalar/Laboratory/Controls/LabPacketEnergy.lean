import QG.Canonical.Controller
import QG.Boson.Cone
import QG.Boson.Coherent

/-! The original free-energy projection of a smooth finite-number packet. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson

variable {c : Constants} (x : Realized c)

private theorem labEnergyProjection_wave {E : Set ℝ} (hE : MeasurableSet E)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.energy.P E v) k =
      if (freeTotal c.hbar k).1 ∈ E then x.F.wave n v k else 0 := by
  rw [x.F.totalEnergy E hE]
  exact x.F.particles _ (measurable_fst hE) n v

/-- The closed energy cut is equivalent to the vanishing of every sector
wave off its total-energy band, with the original Lebesgue laws. -/
theorem labEnergyCutoff_iff_wave (D : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic D) v = v ↔
      ∀ n, ∀ᵐ k : Shell n ∂volume,
        D < (freeTotal c.hbar k).1 → x.F.wave n v k = 0 := by
  constructor
  · intro hv n
    filter_upwards [labEnergyProjection_wave x (measurableSet_Iic (a := D)) n v] with k hk hD
    simpa only [hv, mem_Iic, ite_eq_right hD.not_ge] using hk
  · intro hv
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply S.ext
    intro n
    change x.F.wave n (x.F.energy.P (Iic D) v) =ᵐ[volume] x.F.wave n v
    filter_upwards [labEnergyProjection_wave x (measurableSet_Iic (a := D)) n v, hv n]
      with k hk hv
    rw [hk]
    by_cases hD : (freeTotal c.hbar k).1 ≤ D
    · exact ite_eq_left hD
    · exact (ite_eq_right hD).trans (hv (lt_of_not_ge hD)).symm

/-- A finite packet is fixed by a sharp, finite closed energy cut. The
cap can be taken to be the maximum of zero and upper bounds on the
original total energy over the compact supports of sectors zero through
the packet's number bound. -/
theorem labFinitePacket_energyCutoff {v : x.H.E} (hv : finitePacket x v) :
    ∃ D : ℝ, 0 ≤ D ∧ x.F.energy.P (Iic D) v = v := by
  obtain ⟨N, hN, hsector⟩ := hv
  choose f hf _ hcompact _ using hsector
  have sectorBound (n : ℕ) : ∃ D : ℝ, ∀ k ∈ tsupport (f n), (freeTotal c.hbar k).1 ≤ D := by
    have hcont : Continuous (fun k : Shell n => (freeTotal c.hbar k).1) := by
      simp only [freeTotal_time]
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (((continuous_apply i) : Continuous (fun k : Shell n => k i)).norm)
    obtain ⟨D, hD⟩ := ((hcompact n).image hcont).bddAbove
    exact ⟨D, fun k hk => hD (mem_image_of_mem _ hk)⟩
  choose R hR using sectorBound
  let I := Finset.range (N + 1)
  have hI : I.Nonempty := Finset.nonempty_range_add_one
  let D := max 0 (I.sup' hI R)
  refine ⟨D, le_max_left _ _, (labEnergyCutoff_iff_wave x D v).mpr fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hle : R n ≤ D := (Finset.le_sup' R (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
      (le_max_right _ _)
    filter_upwards [hf n] with k hk hD
    rw [hk]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hD.not_ge ((hR n k hmem).trans hle))
  · have hn' : ¬ (n : ℝ) ≤ N := by exact_mod_cast hn
    filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with k hk _
    simpa only [hN, mem_Iic, ite_eq_right hn'] using hk

end QG.Scalar.Laboratory
