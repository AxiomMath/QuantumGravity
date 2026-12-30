import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression
import QG.Boson.JointFlight

/-! Compatibility of the total count cutoff with physical shell operations. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open private countDiagonal_commute from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage
open private energy_bounded_wave from QG.Boson.JointFlight

set_option autoImplicit false

/-- Count compression passes through the physical symmetry and both ordered averages. -/
theorem newton_hit_projectedShell_countCompression (n : ℕ) (ħ wE wSq : ℝ)
    (T : Op completedHilbert) :
    newtonHitQ n * wickVertexDyadic_projectedShell completedSectors ħ wE wSq T * newtonHitQ n =
      wickVertexDyadic_projectedShell completedSectors ħ wE wSq (newtonHitQ n * T * newtonHitQ n) := by
  let S := completedSectors
  let Q := (ShellObservable.number.spectral S).P (Iic (n : ℝ))
  have hSym := wickVertexDyadic_physicalSymmetry_compression S
    ShellObservable.number ShellObservable.number
    (p := Iic (n : ℝ)) (q := Iic (n : ℝ)) measurableSet_Iic measurableSet_Iic
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) T
  have hEnergy := countDiagonal_commute S ShellObservable.number
    (d := Iic (n : ℝ)) measurableSet_Iic
    (fun t k v => energy_bounded_wave S (h := ħ) (waveBB t) k v)
  have hSquare := countDiagonal_commute S ShellObservable.number
    (d := Iic (n : ℝ)) measurableSet_Iic
    (fun t k v => (relativeEntry_countSquareEnergy ħ).spectral_bounded S (waveBB t) k v)
  change Q.comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp Q) =
    wickVertexDyadic_projectedShell S ħ wE wSq (Q.comp (T.comp Q))
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  rw [relativeEntry_countAverage_compression _ _ _ _ _ wickVertexPlateauWindow_integrable
    hSquare hSquare, relativeEntry_countAverage_compression _ _ _ _ _
    wickVertexPlateauWindow_integrable hEnergy hEnergy, hSym]

/-- A total count cutoff commutes with every measurable physical energy event. -/
theorem newton_hit_count_energy_commute (n : ℕ) (ħ : ℝ) {p : Set ℝ}
    (hp : MeasurableSet p) :
    Commute (newtonHitQ n) ((completedSectors.fock ħ).energy.P p) := by
  let S := completedSectors
  let Q := particleCut S n
  let P := (S.fock ħ).energy.P p
  have hEvent (k : ℕ) (v : completedHilbert.E) :
      ∀ᵐ z ∂volume, S.wave k (P v) z =
        if (freeTotal ħ z).1 ∈ p then S.wave k v z else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' p) (measurable_fst hp) k v
  show Q * P = P * Q
  ext v
  change Q (P v) = P (Q v)
  apply S.ext
  intro k
  filter_upwards [particleCut_wave S n k (P v), particleCut_wave S n k v,
    hEvent k (Q v), hEvent k v] with z hQP hQ hPQ hP
  rw [hQP, hPQ, hQ]
  by_cases hk : k ≤ n <;> simp [hk, hP]

end QG.Scalar.Laboratory
