import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk
import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Fields.Occupation.FockSector

/-! Linear combinations of physical amplitudes in a single count. -/

noncomputable section
open Finset Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

namespace FastTreeWalk

variable {ι : Type} {n m d : ℕ} {H : Hilbert} {S : Sectors H} {c : Constants}
    {D : RareGapCut} {u : ℕ → ι → Sector n} {v w : ℕ → ι → H.E}

theorem wave_zero (S : Sectors H) (m : ℕ) :
    FastTreeWalk c D u d (fun _ _ => S.wave m 0) :=
  zero.congr fun _ _ => (Fields.wave_zero S m).symm

theorem wave_add (hv : FastTreeWalk c D u d (fun j a => S.wave m (v j a)))
    (hw : FastTreeWalk c D u d (fun j a => S.wave m (w j a))) :
    FastTreeWalk c D u d (fun j a => S.wave m (v j a + w j a)) :=
  (hv.add hw).congr fun _ _ => (S.wave_add _ _ _).symm

theorem wave_smul (hv : FastTreeWalk c D u d (fun j a => S.wave m (v j a))) (z : ℂ) :
    FastTreeWalk c D u d (fun j a => S.wave m (z • v j a)) :=
  (hv.smul z).congr fun _ _ => (S.wave_smul _ _ _).symm

theorem wave_neg (hv : FastTreeWalk c D u d (fun j a => S.wave m (v j a))) :
    FastTreeWalk c D u d (fun j a => S.wave m (-v j a)) := by
  simpa only [neg_one_smul] using hv.wave_smul (-1)

theorem wave_sub (hv : FastTreeWalk c D u d (fun j a => S.wave m (v j a)))
    (hw : FastTreeWalk c D u d (fun j a => S.wave m (w j a))) :
    FastTreeWalk c D u d (fun j a => S.wave m (v j a - w j a)) := by
  simp only [sub_eq_add_neg]
  exact hv.wave_add hw.wave_neg

theorem wave_sum {α : Type} (I : Finset α) {f : α → ℕ → ι → H.E}
    (h : ∀ i ∈ I, FastTreeWalk c D u d (fun j a => S.wave m (f i j a))) :
    FastTreeWalk c D u d (fun j a => S.wave m (∑ i ∈ I, f i j a)) :=
  (sum I (w := fun i j a => S.wave m (f i j a)) h).congr fun j a =>
    (Fields.wave_sum S I (fun i => f i j a) m).symm

theorem of_count {z : ℂ} (hz : z ≠ 0)
    (hv : FastTreeWalk c D u d (fun j a => S.wave m (z • orderedCount S m (v j a)))) :
    FastTreeWalk c D u d (fun j a => S.wave m (v j a)) := by
  have h := hv.wave_smul z⁻¹
  simp only [inv_smul_smul₀ hz] at h
  exact h.congr fun _ _ => orderedCount_wave_same _ _ _

end FastTreeWalk

end QG.Scalar.Scattering
