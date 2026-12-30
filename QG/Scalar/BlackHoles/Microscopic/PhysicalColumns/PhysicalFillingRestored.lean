import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingExterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingWindowTransfer
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeFilling

/-! Exterior localization of the literal common restoration of the
coherent filling shell. -/

noncomputable section

set_option maxHeartbeats 1100000

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingRestored

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open QG.Scalar.Binding.PressureFillingFinalWindow (windowOp)
open QG.Scalar.Binding.PressureFillingWindowFourier (windowKernel)
open PhysicalFillingExterior (exteriorShell exteriorMass positionCoefficient
  fillingPositionWave test_exteriorMass)
open PhysicalFillingWindowTransfer (ShortFlight shell_test restore_supported wave_off_of_supported)
open PhysicalFourierRepresentative (radiusScale physicalPosition_integral)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine

variable {c : Constants} (x : Realized c)

/-- Bounded ordinary energy gives absolute integrability in the sector's
original Cartesian momentum measure. -/
theorem integrable_of_energy {v : x.H.E} {n : ℕ} {E : ℝ}
    (hv : ∀ᵐ k : Shell n ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → Body.energy c k ≤ E)
    (σ : Spins n) : Integrable (fun k => x.F.wave n v k σ) := by
  let L := c.length
  have hL : 0 < L := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let D := max E 0 / L
  have hD : 0 ≤ D := div_nonneg (le_max_right ..) hL.le
  let B := Metric.closedBall (0 : Shell n) D
  have h₂ := (x.F.valid n v).1 σ
  have hOn : IntegrableOn (fun k => x.F.wave n v k σ) B :=
    (h₂.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)
  apply hOn.integrable_of_ae_notMem_eq_zero
  filter_upwards [hv] with k hk hOutside
  by_contra hz
  apply hOutside
  rw [show B = Metric.closedBall (0 : Shell n) D from rfl,
    Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hD]
  intro j
  apply (le_div_iff₀ hL).mpr
  rw [mul_comm]
  change frequency c (k j) ≤ max E 0
  have hEnergy : frequency c (k j) ≤ Body.energy c k :=
    Finset.single_le_sum (f := fun i => frequency c (k i))
      (fun i _ => mul_nonneg hL.le (norm_nonneg _)) (Finset.mem_univ j)
  exact hEnergy.trans ((hk σ hz).trans (le_max_left _ _))

def displacement {n : ℕ} (X : Space3) : Shell n := fun _ => X

/-- The restoration phase in the original four-charge convention shifts
each Cartesian position leg by the same physical vector. -/
theorem positionCoefficient_restore (n : ℕ) (v : x.H.E) (X : Space3) (σ : Spins n)
    (y : Shell n) :
    positionCoefficient x n (restore x 0 X v) σ y =
      positionCoefficient x n v σ (y - displacement X) := by
  change PhysicalFourierRepresentative.physicalPosition c
    (𝓕⁻ ((fun k => x.F.wave n (restore x 0 X v) k σ) ∘ toShell)) y =
      PhysicalFourierRepresentative.physicalPosition c
        (𝓕⁻ ((fun k => x.F.wave n v k σ) ∘ toShell)) (y - displacement X)
  rw [physicalPosition_integral, physicalPosition_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [PhysicalRecoilMomentum.restore_wave_momentum X v n] with k hk
  have hPhase :
      c.length * ∑ j : Fin n, ⟪k j,(y - displacement (n := n) X) j⟫_ℝ =
        c.length * (∑ j, ⟪k j,y j⟫_ℝ) + -⟪X, Body.momentum c k⟫_ℝ := by
    simp only [Pi.sub_apply, displacement, inner_sub_right, Finset.sum_sub_distrib,
      Body.momentum, real_inner_smul_right, inner_sum]
    rw [show (∑ j : Fin n, ⟪X,k j⟫_ℝ) = ∑ j, ⟪k j,X⟫_ℝ from
      Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)]
    ring
  rw [hk, hPhase, cis_add, mul_assoc]

private theorem shiftedMass_le {n : ℕ} {r₀ aperture : ℝ} {X : Space3}
    (hRadius : r₀ + ‖X‖ ≤ aperture) (f : Spins n → Shell n → ℂ) :
    exteriorMass aperture (fun σ y => f σ (y - displacement X)) ≤ exteriorMass r₀ f := by
  let T (y : Shell n) := y - displacement X
  have hSub : exteriorShell n aperture ⊆ T ⁻¹' exteriorShell n r₀ := by
    intro y hy
    obtain ⟨j, hj⟩ := hy
    refine ⟨j, ?_⟩
    have hTri := norm_add_le (y j - X) X
    rw [sub_add_cancel] at hTri
    change r₀ ≤ ‖y j - X‖
    linarith
  have hPres : MeasurePreserving T volume volume := by
    simpa only [T, sub_eq_add_neg] using measurePreserving_add_right volume (-displacement X : Shell n)
  have hEmb : MeasurableEmbedding T := by
    simp only [T, sub_eq_add_neg]
    exact (Homeomorph.addRight (-displacement X : Shell n)).toMeasurableEquiv.measurableEmbedding
  apply Finset.sum_le_sum
  intro σ _
  exact (lintegral_mono_set hSub).trans_eq
    (hPres.setLIntegral_comp_preimage_emb hEmb (fun y => ENNReal.ofReal (‖f σ y‖ ^ 2)) _)

/-- One common translation spends at most its physical displacement in the
collar. The bound concerns the exact coherent restored coefficient. -/
theorem restored_exteriorMass_le {a : ℝ} (ha : 0 < a) (n : ℕ) (r aperture : ℝ)
    (v : x.H.E) (hf : ∀ σ, Integrable (fun k => x.F.wave n v k σ))
    (X : Space3) (hRadius : a * r / c.length + ‖X‖ ≤ aperture) :
    exteriorMass aperture (positionCoefficient x n (restore x 0 X v)) ≤
      ENNReal.ofReal (‖test x ha r n v‖ ^ 2) := by
  have hPos : positionCoefficient x n (restore x 0 X v) =
      fun σ y => positionCoefficient x n v σ (y - displacement X) :=
    funext fun σ => funext (positionCoefficient_restore x n v X σ)
  rw [test_exteriorMass x ha n r v hf, hPos]
  exact shiftedMass_le hRadius _

/-- The actual smooth energy-momentum shell on the original high filling
window has a coefficient-uniform bound in Cartesian exterior mass after an
allowed common translation. The input uses the same fixed degree. -/
theorem attained_restored_exterior {H : Hilbert} {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C₀ ≥ 0, ∀ {R A a : ℝ}, 1 ≤ R → 0 < A →
      ∀ {b : Radius} (calibration : Body.Calibration b) {m τ C : ℝ},
      let e := PhysicalLargeFilling.target calibration m
      let σ := PhysicalLargeFilling.width m τ C
      0 < σ → R ^ δ ≤ A * σ →
      ∀ (ha : 0 < a) (n : ℕ) (profile : ∀ n, Shell n → Spins n → Prop)
        (r aperture : ℝ) (V W : Iso H x.H) (P : Op H) {B ε : ℝ},
        ‖P‖ ≤ B → 0 ≤ ε →
        (∀ u, W u = windowOp x e σ (V (P u))) →
        (∀ u, Supported x (V u) (fun m k j => m = n ∧ profile m k j)) →
        ShortFlight x V ha n r A ρ ε →
        ∀ u (X : Space3), a * r / c.length + ‖X‖ ≤ aperture →
          let v := restore x 0 X (W u)
          Supported x v (fun m k j => (m = n ∧ profile m k j) ∧ |Body.energy c k - e| < σ ∧
            ‖Body.momentum c k‖ < σ) ∧
          (∀ σ', IdleLaw.positionWave c (fun k => x.F.wave n v k σ')
            (positionCoefficient x n v σ')) ∧
          exteriorMass aperture (positionCoefficient x n v) ≤
            ENNReal.ofReal ((((∫ z, ‖windowKernel z‖) * ε + C₀ / R ^ p) * B * ‖u‖) ^ 2) := by
  obtain ⟨C₀, hC₀, hRead⟩ := shell_test (H := H) x hδ hρ p
  refine ⟨C₀, hC₀, ?_⟩
  intro R A a hR hA b calibration m τ C e σ hσ hWidth ha n profile r aperture V W P B ε
    hP hε hW hDegree hShort u X hRadius v
  have hBal := QG.Scalar.Binding.PressureFillingFinalWindow.windowOp_supported x (e := e) hσ (hDegree (P u))
  rw [← hW] at hBal
  have hRest := restore_supported x hBal X
  have hInt {w : x.H.E}
      (hw : Supported x w (fun m k j => (m = n ∧ profile m k j) ∧ |Body.energy c k - e| < σ ∧
        ‖Body.momentum c k‖ < σ)) :
      ∀ σ', Integrable (fun k => x.F.wave n w k σ') :=
    integrable_of_energy x (E := e + σ) ((hw n).mono fun k hk σ' hNZ => by
      have hE := (abs_lt.mp (hk σ' hNZ).2.1).2
      linarith)
  refine ⟨hRest, fun σ' => fillingPositionWave x n v σ' (hInt hRest σ'), ?_⟩
  apply (restored_exteriorMass_le x ha n r aperture (W u) (hInt hBal) X hRadius).trans
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (hRead hR hA hσ hWidth ha n r e V W P hP hε hW hShort u) _

end QG.Scalar.Microscopic.PhysicalFillingRestored
