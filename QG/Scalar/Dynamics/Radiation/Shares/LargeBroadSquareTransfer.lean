import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

/-! Exact shell support transfer for the additive square and laboratory energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private datedShell_energy_band from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

private theorem broad_square_value (c : Constants) (m : ℕ) (k : Shell m) :
    (relativeEntry_countSquareEnergy c.hbar).value m k =
      c.mass^2 * ∑ l, frequency c (k l)^2 := by
  simp only [relativeEntry_countSquareEnergy, ← mass_mul_frequency c, mul_pow, Finset.mul_sum]

private theorem broad_square_floor (c : Constants) (a : ℝ) (v : completedHilbert.E) :
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    Sq.P (Ioi (c.mass^2*a)) v = v ↔
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 → a < ∑ l, frequency c (k l)^2 := by
  intro Sq
  let O := relativeEntry_countSquareEnergy c.hbar
  let I := Ioi (c.mass^2*a)
  have hMass : 0 < c.mass^2 := sq_pos_of_pos reached_prefix_mass_pos
  have hMem (m : ℕ) (k : Shell m) : O.value m k ∈ I ↔ a < ∑ l, frequency c (k l)^2 := by
    change O.value m k ∈ Ioi (c.mass^2*a) ↔ _
    rw [mem_Ioi, broad_square_value c m k]
    exact mul_lt_mul_iff_right₀ hMass
  have hEvent (m : ℕ) : ∀ᵐ k ∂volume,
      completedSectors.wave m (Sq.P I v) k =
        if O.value m k ∈ I then completedSectors.wave m v k else 0 :=
    O.spectral_event completedSectors I measurableSet_Ioi m v
  constructor
  · intro hFixed m
    have hWave := hEvent m
    rw [show Sq.P I v = v from hFixed] at hWave
    filter_upwards [hWave] with k hk hNonzero
    apply (hMem m k).mp
    by_contra hOutside
    exact hNonzero (hk.trans (ite_eq_right hOutside))
  · intro hSupport
    apply completedSectors.ext
    intro m
    filter_upwards [hEvent m, hSupport m] with k hk hFloor
    by_cases hZero : completedSectors.wave m v k = 0
    · simpa only [hZero, ite_self] using hk
    · exact hk.trans (ite_eq_left ((hMem m k).mpr (hFloor hZero)))

private theorem broad_shell_square_projection {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    (U : ℕ → Op completedHilbert) (i : ℕ) {v : completedHilbert.E} {q : ℝ}
    (hcost : 2 * (w.C₂ / (r (w.d+i))^2) ≤ c.mass^2 * (4*q)) :
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let T := w.datedShell completedSectors U i
    Sq.P (Ioi (c.mass^2 * (8*q))) v = v →
      Sq.P (Ioi (c.mass^2 * (4*q))) (T v) = T v := by
  intro Sq T hInput
  let s := r (w.d+i)
  have hs : 0 < s := pow_pos (by norm_num) _
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  let A := Iic (c.mass^2 * (4*q))
  let B := Ioi (c.mass^2 * (8*q))
  have hSep (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ∈ B) :
      2 * (w.C₂ / s^2) ≤ |x-y| := by
    refine hcost.trans ((show c.mass^2 * (4*q) ≤ -(x-y) by
      linarith only [mem_Iic.mp hx, mem_Ioi.mp hy]).trans (neg_le_abs _))
  have hTransfer : (Sq.P A).comp (T.comp (Sq.P B)) = 0 :=
    (wickVertexShellOrdered_transfer completedSectors c.hbar
      (div_pos hC₁ hs) (div_pos hC₂ (sq_pos_of_pos hs))
      (wickVertexDyadic_physicalSymmetry completedSectors (U i + (U i).adjoint))).2
      measurableSet_Iic measurableSet_Ioi hSep
  have hZero := DFunLike.congr_fun hTransfer v
  change Sq.P A (T (Sq.P B v)) = 0 at hZero
  rw [show Sq.P B v = v from hInput] at hZero
  simpa only [compl_Ioi, show Sq.P (Iic (c.mass^2 * (4*q))) (T v) = 0 from hZero, add_zero]
    using outer_projection_compl Sq (show MeasurableSet (Ioi (c.mass^2 * (4*q))) from measurableSet_Ioi) (T v)

/-- The square-energy transfer width keeps the dated shell strictly above
the lower square floor. -/
theorem broad_shell_square {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    (U : ℕ → Op completedHilbert) (i : ℕ) {v : completedHilbert.E} {q : ℝ}
    (hcost : 2 * (w.C₂ / (r (w.d+i))^2) ≤ c.mass^2 * (4*q))
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      8*q < ∑ l, frequency c (k l)^2) :
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (w.datedShell completedSectors U i v) k ≠ 0 →
      4*q < ∑ l, frequency c (k l)^2 :=
  (broad_square_floor c (4*q) _).mp
    (broad_shell_square_projection w U i hcost ((broad_square_floor c (8*q) v).mpr h))

/-- Energy support in band three transfers to band four on each dated shell. -/
theorem broad_shell_energy {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    (U : ℕ → Op completedHilbert) (i : ℕ) {v : completedHilbert.E} {d : ℝ}
    (hd : 2*w.C₁*1000 ≤ d)
    (h : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      (freeTotal c.hbar k).1 ∈ newtonColourBand d 3) :
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (w.datedShell completedSectors U i v) k ≠ 0 →
      (freeTotal c.hbar k).1 ∈ newtonColourBand d 4 := by
  have hInput : (base c).F.energy.P (newtonColourBand d 3) v = v := by
    apply completedSectors.ext
    intro m
    filter_upwards [(broad_wave_energy c
      (show MeasurableSet (newtonColourBand d 3) from measurableSet_Icc)).2 v m, h m]
      with k hk hBand
    by_cases hZero : completedSectors.wave m v k = 0
    · by_cases hIn : (freeTotal c.hbar k).1 ∈ newtonColourBand d 3
      · exact hk.1 hIn
      · exact (hk.2 hIn).trans hZero.symm
    · exact hk.1 (hBand hZero)
  exact broad_wave_band_fixed c measurableSet_Icc (datedShell_energy_band w hd U i hInput)

end QG.Scalar.Dynamics.Radiation
