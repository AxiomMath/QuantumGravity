import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerBody
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalDoubleMarkerInterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingParityDigits

/-! The original compressed digit isometry supplies both branches of the stationary body. -/

noncomputable section
open Filter
open QG.ScalarModel (Constants Realized Dits ket)
open QG.ScalarModel.BH (r)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalDoubleMarkerMount

open QG.Canonical.BodyPlacement (InteriorGraph nearestScale)
open PhysicalFillingLevelReads (Input)
open PhysicalSecondaryMarker (Triple)
open PhysicalStationaryLevelFilling (Level)
open PhysicalFillingParityRank (Compression)
open QG.ScalarModel.BH.IdleLaw (Mesh mass dimension)
open QG.Scalar.Records (ket_inner)
open private norm_sum_sq from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled

variable {c : Constants} {x : Realized c}
  {b : QG.ScalarModel.BH.Radius} {p : QG.ScalarModel.BH.Body.Calibration b}
  {τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- Every digit of the original compressed level, including coherent sums,
has even physical scalar parity after using its required number of triples. -/
theorem compressed_level_fixed {s : QG.ScalarModel.BH.IdleLaw.Setting} {i : ℕ} {d : Mesh s}
    {L : Level (x := x) p (mass s i) τ rate count ext bound (dimension d i)}
    (C : Compression L.input.shell) {rate' : ℝ}
    (hm : 0 < mass s i) (hMesh : d.rate ≤ rate')
    (hRate : rate' * mass s i ^ 2 + Real.log 2 ≤ rate * mass s i ^ 2)
    (hDim : 0 < Module.finrank ℂ L.input.shell.coefficients)
    (hBound : ∀ j, 0 ≤ bound j)
    (R : Room (C.toLevel hm hMesh hRate hDim hBound).input)
    (S : Triple x (nearestScale (mass s i)) τ) (u : (Dits (dimension d i)).E) :
    let L' := C.toLevel hm hMesh hRate hDim hBound
    x.θ.boundary.symmetry.sign (parityColumn L'.input R S C.even (L'.coefficients u)) =
      parityColumn L'.input R S C.even (L'.coefficients u) :=
  parityColumn_fixed _ R S C.even _ (C.level_digits_phase hm hMesh hRate hDim hBound u)

/-- The six-leg comparison holds on the complete coherent unit ball of
any digit isometry into the selected shell, at the old aperture. -/
theorem eventually_double_digits_graph {M β N : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hCount : 0 ≤ count) (hExt : 0 < ext) (hM : 0 < M) (hAperture : ext*M < β)
    (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ A : Input x p m τ rate count ext bound, ∀ R : Room A,
      ∀ S : Triple x (nearestScale m) τ, ‖A.marker‖ = 1 →
      ∀ {d : ℕ} (J : (Dits d).E →ₗᵢ[ℂ] A.shell.coefficients),
      ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, QG.ScalarModel.BH.IdleLaw.threshold s ≤ m → m ≤ M * r s.1 →
        InteriorGraph x (fun j => column A R S (J (ket j))) (β*r s.1)
          ((r s.1)^(1/4:ℝ)) ((r s.1)^(-N)) l := by
  filter_upwards [eventually_double_number_graph (x := x) (p := p) (rate := rate)
    (bound := bound) hτ hτ' hCount hExt hM hAperture hN l] with m hGraph
  intro A R S hUnit d J s hThreshold hMass X hX a ha
  have hOrth : Orthonormal ℂ (fun j : Fin d => J (ket j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [J.inner_map_map, ket_inner]
    by_cases h : i = j <;> simp [h]
  let u := ∑ j, a j • J (ket j)
  have hu : ‖u‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [u, norm_sum_sq hOrth, one_pow] using ha
  have hSum : (∑ j, a j • column A R S (J (ket j))) = column A R S u := by
    simp only [u, ← columnIso_apply, map_sum, map_smul]
  simpa only [hSum, PhysicalFillingExterior.exteriorShell] using
    hGraph A R S hUnit u hu s hThreshold hMass X hX

end QG.Scalar.Microscopic.PhysicalDoubleMarkerMount
