import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingCentreCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGraph
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOrbit

/-! The exact total cut passes through the Cartesian exterior and its number graph. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalMaskedFillingCutGraph

open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test test_norm)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (translation)
open PhysicalFillingCentreCut (cut cut_read)
open PhysicalFillingGraph (graph_witness)
open PhysicalFillingOrbit (translation_eq_restore_neg)
open PhysicalFillingRestored (integrable_of_energy restored_exteriorMass_le)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalFillingExterior (exteriorShell exteriorMass positionCoefficient test_exteriorMass)

variable {c : Constants} (x : Realized c)

theorem length_pos (_x : Realized c) : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)

private theorem physical_radius (x : Realized c) (R : ℝ) : c.length * R / c.length = R := by
  rw [mul_comm, mul_div_cancel_right₀ _ (length_pos x).ne']

/-- The collar is a physical common displacement. Both tests use the
Cartesian chart with the physical radius itself as test argument. -/
theorem cut_exterior {v : x.H.E} {n : ℕ} {E A σ ρ R₀ R₁ ε : ℝ}
    (hSupport : Supported x v (fun m k _ => m = n ∧ Body.energy c k ≤ E))
    (hA : 0 < A) (hσ : 0 < σ) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hMargin : R₀ + A * ρ ≤ R₁)
    (hPre : ‖test x (length_pos x) R₀ n v‖ ≤ ε * ‖v‖) (j : ℕ) :
    ‖test x (length_pos x) R₁ n (cut x σ v)‖ ≤
      ((∫ z, ‖PhysicalFillingCentreCut.kernel z‖) * ε + (2 * Real.pi / (ρ * (A * σ))) ^ j *
        (∫ z, ‖z‖ ^ j * ‖PhysicalFillingCentreCut.kernel z‖)) * ‖v‖ := by
  let L := test x (length_pos x) R₁ n
  have hInt (s : Spins n) : Integrable (fun k => x.F.wave n v k s) :=
    integrable_of_energy x ((hSupport n).mono fun _ hk i hi => (hk i hi).2) s
  have hLocal (y : Space3) (hy : ‖y‖ < ρ) : ‖L (translation x (A • y) v)‖ ≤ ε * ‖v‖ := by
    rw [translation_eq_restore_neg]
    let X := -(A • y)
    have hShift : ‖X‖ ≤ A * ρ := by
      simpa only [X, norm_neg, norm_smul, Real.norm_of_nonneg hA.le] using
        mul_le_mul_of_nonneg_left hy.le hA.le
    have hRad : c.length * R₀ / c.length + ‖X‖ ≤ R₁ := by
      rw [physical_radius x]
      exact (add_le_add le_rfl hShift).trans hMargin
    have hM := restored_exteriorMass_le x (length_pos x) n R₀ R₁ v hInt X hRad
    have hRes := restore_supported x hSupport X
    have hIntR (s : Spins n) : Integrable (fun k => x.F.wave n (restore x 0 X v) k s) :=
      integrable_of_energy x ((hRes n).mono fun _ hk i hi => (hk i hi).2) s
    have hId := test_exteriorMass x (length_pos x) n R₁ _ hIntR
    rw [physical_radius x] at hId
    rw [← hId] at hM
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hM)).trans hPre
  have hCut := cut_read x hA hσ hρ j L v hε hLocal
  refine hCut.trans ?_
  gcongr
  exact mul_le_of_le_one_left (by positivity) (test_norm x (length_pos x) R₁ n)

private theorem scalar_support {v : x.H.E} {P : ∀ n, Shell n → Spins n → Prop}
    (h : Supported x v P) (z : ℂ) : Supported x (z • v) P := by
  let S : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  intro n
  filter_upwards [h n, S.wave_smul n z v] with k hk hw σ hne
  apply hk σ
  intro hz
  apply hne
  change S.wave n (z • v) k σ = 0
  rw [hw]
  simp [show S.wave n v k σ = 0 from hz]

/-- A common restoration of the scaled cut has the original graph weight
in its one occupied sector. The normalization factor is retained explicitly. -/
theorem graph_of_test {v : x.H.E} {n : ℕ} {E R₀ R₁ δ : ℝ}
    (hSupport : Supported x v (fun m k _ => m = n ∧ Body.energy c k ≤ E))
    (l : ℕ) (z : ℂ) (X : Space3) (hRadius : R₀ + ‖X‖ ≤ R₁)
    (hTest : (1+(n:ℝ))^l * ‖z‖ * ‖test x (length_pos x) R₀ n v‖ ≤ δ) :
    let u := restore x 0 X (z • v)
    ∃ w : ∀ m, Spins m → Shell m → ℂ,
      (∀ m σ, positionWave c (fun k => x.F.wave m u k σ) (w m σ)) ∧
      (∑' m, ∫⁻ y in exteriorShell m R₁,
        ∑ σ, ENNReal.ofReal ((1+(m:ℝ))^(2*l)*‖w m σ y‖^2)) ≤ ENNReal.ofReal (δ^2) := by
  let v' := z • v
  let u := restore x 0 X v'
  have hs := scalar_support x hSupport z
  have hInt (s : Spins n) : Integrable (fun k => x.F.wave n v' k s) :=
    integrable_of_energy x ((hs n).mono fun _ hk i hi => (hk i hi).2) s
  obtain ⟨w, hw, hTotal⟩ := graph_witness x u (restore_supported x hs X) R₁ l
  refine ⟨w, hw, ?_⟩
  rw [hTotal]
  have hM := restored_exteriorMass_le x (length_pos x) n R₀ R₁ v' hInt X
    (by rwa [physical_radius x])
  have hMul :
      ENNReal.ofReal ((1+(n:ℝ))^(2*l)) * exteriorMass R₁ (positionCoefficient x n u) ≤
      ENNReal.ofReal ((1+(n:ℝ))^(2*l)) * ENNReal.ofReal (‖test x (length_pos x) R₀ n v'‖^2) := by
    gcongr
  refine hMul.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), Nat.mul_comm 2 l, pow_mul, ← mul_pow]
  have hTest' : (1+(n:ℝ))^l * ‖test x (length_pos x) R₀ n v'‖ ≤ δ := by
    simpa only [v', map_smul, norm_smul, ← mul_assoc] using hTest
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hTest' 2)

end QG.Scalar.Microscopic.PhysicalMaskedFillingCutGraph
