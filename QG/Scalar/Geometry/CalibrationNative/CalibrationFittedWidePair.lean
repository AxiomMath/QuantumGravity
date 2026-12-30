import QG.Scalar.Geometry.CalibrationNative.PhysicalFitOrdinaryOrbit
import QG.Scalar.Geometry.CalibrationNative.CalibrationFittedActiveOrdinary

/-! The wide physical probe analysis is the uncut divided removal
applied to the wide-tested input, with exactly the same spatial fibre. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Integration
open ScalarModel.BH
open NativeCountPair NativeTranslatedPairFit QG.Boson.Removal
open private activeObservable_le_ordinary from
  QG.Scalar.Geometry.CalibrationNative.CalibrationFittedActiveOrdinary
open private mass_pos scale_pos from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private energy_wave from QG.Scalar.Integration.Propagation.RegisteredQuietBand
open private shell_graph from QG.Scalar.Geometry.CalibrationNative.PhysicalFitOrdinaryOrbit
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

set_option autoImplicit false

private theorem countPair_cut_input_eq {H : Hilbert} {ι : Type*}
    (S : Sectors H) (T U : Op H) {ρ : ℝ} (probe : ι → Amp)
    {A B : RegularCutPairAnalysis H ι} (hA : CountPairRealizes S T ρ probe A)
    (hB : CountPairRealizes S U ρ probe B) {v w : H.E} (hEq : T v = U w) (i k : ι) :
    A i k v = B i k w := by
  apply Lp.ext
  filter_upwards [hA i k v, hB i k w] with y ha hb
  apply S.ext
  intro n
  have haₙ := ha n
  rw [hEq] at haₙ
  exact haₙ.trans (hb n).symm

private theorem regularWide_countPair {H : Hilbert} {ι : Type*}
    (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes S c s j wide probe A) :
    CountPairRealizes S (wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1)
      (r j) probe A := by
  intro i k v
  filter_upwards [hA i k v] with y hy
  intro n
  filter_upwards [hy n] with q hq
  exact funext hq

/-- Both original spatial probe legs agree with the uncut realizations
when their preimages represent the wide-tested entering vectors.
The equality is in the physical spatial (L²) fibres. -/
theorem fittedWidePair_eq_uncut_preimage {H : Hilbert} {ι : Type*}
    (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A B : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes S c s j wide probe A)
    (hB : CountPairRealizes S (graphInverse (S.fock c.hbar).number 1) (r j) probe B)
    {v w : H.E}
    (hPre : graphInverse (S.fock c.hbar).number 1 w =
      wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 v)
    (i k : ι) : A i k v = B i k w :=
  countPair_cut_input_eq S _ _ probe (regularWide_countPair S c s j wide probe A hA) hB hPre.symm i k

/-- This replacement is exact on the full translated spatial pairing.
The same Hilbert vector is used in each surviving spectator fibre. -/
theorem fittedWidePair_entries_eq_uncut_preimages {H : Hilbert} {ι : Type*} [Fintype ι]
    (S : Sectors H) (c : Constants) (s : Schedule) (j : ℕ)
    (wide : Plateau) (probe : ι → Amp) (A B : RegularCutPairAnalysis H ι)
    (hA : RegularCutPairRealizes S c s j wide probe A)
    (hB : CountPairRealizes S (graphInverse (S.fock c.hbar).number 1) (r j) probe B)
    (M : Op H) {u v u' v' : H.E}
    (hu : graphInverse (S.fock c.hbar).number 1 u' =
      wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 u)
    (hv : graphInverse (S.fock c.hbar).number 1 v' =
      wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1 v) :
    ⟪u, fractionPairOperator M (spatialTranslation S c.hbar)
        (spatialTranslation_cont S c.hbar) A v⟫_ℂ =
      ⟪u', fractionPairOperator M (spatialTranslation S c.hbar)
        (spatialTranslation_cont S c.hbar) B v'⟫_ℂ := by
  rw [fractionPairOperator_entry, fractionPairOperator_entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [fittedWidePair_eq_uncut_preimage S c s j wide probe A B hA hB hu i k,
    fittedWidePair_eq_uncut_preimage S c s j wide probe A B hA hB hv i k]

/-- The wide test commutes with the original number graph. Applying
it to the original graph image constructs the uncut-removal preimage
for the tested column. -/
theorem fittedWidePair_number_preimage {H : Hilbert} (S : Sectors H)
    (c : Constants) (s : Schedule) (j : ℕ) (wide : Plateau) {v w : H.E}
    (hv : Graph ((S.fock c.hbar).number.power 1) v w) :
    let T := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    graphInverse (S.fock c.hbar).number 1 (T w) = T v := by
  intro T
  apply ((graphInverse_iff (number_nonnegative (S.fock c.hbar)) 1 _ _).mp ?_).symm
  rw [Nat.cast_one]
  change Graph ((S.fock c.hbar).number.mult (powerSymbol 1)) (T v) (T w)
  exact shell_graph (S.fock c.hbar) (activeObservable c (s.band j) (r j))
    (plateauWindow_borel wide j 1) (powerMeas 1) hv

/-- The actual wide test is already the identity on the ordinary
energy projection below its native edge, including the endpoint. -/
theorem fittedWidePair_plateau_fixed {c : Constants} {x : Realized c} {s : Schedule}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j : ℕ) (wide : Plateau)
    (v : x.H.E) :
    let T := wide.window ((activeObservable c (s.band j) (r j)).spectral S) j 1
    let V := x.F.energy.P (Iic (c.mass * r j * wide.edge j))
    T (V v) = V v := by
  intro T V
  apply S.ext
  intro n
  filter_upwards [(activeObservable c (s.band j) (r j)).spectral_bounded S
    (plateauWindow_borel wide j 1) n (V v),
    energy_wave S hF (measurableSet_Iic (a := c.mass * r j * wide.edge j)) n v] with k ht hv
  change S.wave n (T (V v)) k = _ at ht
  by_cases hk : c.mass * Body.energy c k ≤ c.mass * r j * wide.edge j
  · have hE : Body.energy c k / r j ≤ wide.edge j := by
      apply (div_le_iff₀ (scale_pos j)).2
      exact (mul_le_mul_iff_right₀ (mass_pos c)).mp (by simpa only [mul_assoc, mul_comm (wide.edge j) (r j)] using hk)
    have hT := (wide.smooth j).2.2.2.2.1 _ ((activeObservable_le_ordinary (s := s) j k).trans hE)
    simpa only [div_one, hT, sub_zero, Complex.ofReal_one, one_smul] using ht
  · have hZero : S.wave n (V v) k = 0 := by simpa only [mem_Iic, ite_eq_right hk] using hv
    rw [hZero, smul_zero] at ht
    exact ht.trans hZero.symm

end QG.Scalar.Geometry
