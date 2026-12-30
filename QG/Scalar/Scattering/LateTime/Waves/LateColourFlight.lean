import QG.Scalar.Scattering.LateTime.Waves.LateTreeOperations
import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Fields.Occupation.FockSector

/-! A common price, for all occupation sectors, on a finite sum of
dated group terms. The family at each date is an actual Fock vector. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {S : Sectors H} {n : ℕ} {a b δ η D E : ℝ} {u v : ℝ → H.E}

/-- The same regularity bound in each occupation, with n original groups. -/
def LateColourFlight (S : Sectors H) (n : ℕ) (a b δ η : ℝ) (u : ℝ → H.E) (D : ℝ) : Prop :=
  ∀ m, LateTreeFlight n a b δ η (fun t => S.wave m (u t)) D

theorem LateColourFlight.nonneg (h : LateColourFlight S n a b δ η u D) : 0 ≤ D :=
  (h 0).nonneg

theorem LateColourFlight.mono {δ' : ℝ} (h : LateColourFlight S n a b δ η u D)
    (hδ : δ' ≤ δ) (hle : D ≤ E) : LateColourFlight S n a b δ' η u E :=
  fun m => ((h m).lower hδ).mono hle

theorem LateColourFlight.add (h : LateColourFlight S n a b δ η u D)
    (g : LateColourFlight S n a b δ η v E) :
    LateColourFlight S n a b δ η (fun t => u t + v t) (D+E) :=
  fun m => ((h m).add (g m)).congr fun _ => (S.wave_add _ _ _).symm

theorem LateColourFlight.smul (h : LateColourFlight S n a b δ η u D) (z : ℂ) :
    LateColourFlight S n a b δ η (fun t => z • u t) (‖z‖*D) :=
  fun m => ((h m).smul z).congr fun _ => (S.wave_smul _ _ _).symm

theorem LateColourFlight.sum {ι : Type} (I : Finset ι) {f : ι → ℝ → H.E} {C : ι → ℝ}
    (h : ∀ i ∈ I, LateColourFlight S n a b δ η (f i) (C i)) :
    LateColourFlight S n a b δ η (fun t => ∑ i ∈ I, f i t) (∑ i ∈ I, C i) :=
  fun m => (LateTreeFlight.sum I (u := fun i t => S.wave m (f i t))
    (fun i hi => h i hi m)).congr fun t => (Fields.wave_sum S I (fun i => f i t) m).symm

end QG.Scalar.Scattering
