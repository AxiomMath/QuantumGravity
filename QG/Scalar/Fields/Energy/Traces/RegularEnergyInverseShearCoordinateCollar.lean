import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCoordinatePrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearNumeratorPrice

/-! The bandwidth price on the installed closed projected collar. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Nat

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule units)

open private scheduled_amplitude_norm scheduled_amplitude_norm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry

open private compactScale_pos compactScale_inv
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

/-- The physical Fourier cap persists on the full closed projected collar.
The coefficient sup norm is also bounded by that cap. -/
theorem regularEnergyInverseShear_closed_collar_caps (S : Stage s j)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a R : ℝ} (ha : 0 ≤ a) (hCap : ∀ w ∈ U, ‖w‖ ≤ R) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    let Q := R + (4 * a) * (S.modes.d : ℝ)
    ∀ p ∈ cthickening (4 * a) V, ‖p‖ ≤ Q ∧ normAmp (amplitude S p) ≤ Q := by
  intro active V Q p hp
  have hIm : IsCompact (projectCoefficients S '' U) :=
    hU.image (projectCoefficients_contDiff S 0).continuous
  have hV : IsCompact V := hIm.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono (fun _ h => h.1)) hIm.isClosed)
  have hCont : Continuous (fun p : Coeff S => normAmp (amplitude S p)) := by
    simp_rw [scheduled_amplitude_norm S]
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)).symm.continuous).norm
  have hClosure : V ⊆ {q | normAmp (amplitude S q) ≤ R} := by
    apply closure_minimal _ (isClosed_Iic.preimage hCont)
    rintro _ ⟨w, hw, rfl⟩
    exact (regularHeatScheduled_projected_amplitude_le S w).trans (hCap w hw.1)
  rw [hV.cthickening_eq_biUnion_closedBall (mul_nonneg (by norm_num) ha)] at hp
  obtain ⟨q, hq, hDist⟩ := mem_iUnion₂.mp hp
  have hqp : ‖p - q‖ ≤ 4 * a := by
    simpa only [mem_closedBall, dist_eq_norm] using hDist
  have hSum : amplitude S p = amplitude S (p - q) + amplitude S q := by
    rw [show amplitude S (p - q) = amplitude S p - amplitude S q by
      simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]]
    exact (sub_add_cancel _ _).symm
  have hR : normAmp (amplitude S p) ≤ Q := by
    calc
      _ ≤ normAmp (amplitude S (p - q)) + normAmp (amplitude S q) := by
        rw [hSum, ← ampLp_norm (amplitude_valid S (p - q)), ← ampLp_norm (amplitude_valid S q),
          ← ampLp_norm (amplitude_add (amplitude_valid S (p - q)) (amplitude_valid S q)),
          ampLp_add (amplitude_valid S (p - q)) (amplitude_valid S q)]
        exact norm_add_le _ _
      _ ≤ (S.modes.d : ℝ) * ‖p - q‖ + R :=
        add_le_add (scheduled_amplitude_norm_le S _) (hClosure hq)
      _ ≤ Q := (add_le_add (mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg _)) le_rfl).trans_eq (by
        dsimp [Q]; ring)
  refine ⟨?_, hR⟩
  apply le_trans _ hR
  rw [scheduled_amplitude_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 p : MeshSpace S.modes) i)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On each admitted installed germ, the literal action numerator inherits
the explicit bandwidth price for all nonzero prepared-coordinate derivatives.
The same physical cap controls the native free term in the coefficient norm. -/
theorem regularEnergyInverseShear_numerator_jet_bound_on_collar_on_compact_scales (S : Stage s j)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a R : ℝ} (ha : 0 ≤ a) (hCap : ∀ w ∈ U, ‖w‖ ≤ R)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    {K : ℝ} (hK : 1 ≤ K) (hL : L⁻¹ ∈ Icc K⁻¹ K) {k : ℕ} {ε C : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ) (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    let Q := R + (4 * a) * (S.modes.d : ℝ)
    let B := regularEnergyInverseShearCoordinatePrice S D 6 Q K
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    let η (q : Coeff S) := coordinates 6 (y q) - coordinates 6 (A.y t)
    p ∈ cthickening (4 * a) V →
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    (∀ n ≤ k, ‖iteratedFDeriv ℝ n H (η p)‖ ≤ C) →
    ∀ n ≤ k, ‖iteratedFDeriv ℝ n (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p‖ ≤
        K * ((n ! : ℝ) * C * B ^ n) +
          (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
            (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 Q ^ 2 := by
  intro active V Q B prepare y η hp hNear hMatch hPrice
  obtain ⟨hpCoeff, hpAmp⟩ := regularEnergyInverseShear_closed_collar_caps S hU ha hCap p hp
  obtain ⟨_, hJet, _⟩ :=
    regularEnergyAnnularInverse_coeff_jet_bound_on_compact_scales S D hK hL x 6 (coordinates 6 (A.y t)) hpAmp
  have hL' : L ∈ Icc K⁻¹ K := by simpa only [inv_inv] using compactScale_inv hK hL
  exact regularEnergyInverseShear_numerator_jet_bound_of_pos S D (compactScale_pos hK hL') hL'.2 A t hH hSelected x F p hpCoeff
    hNear hMatch hPrice (fun n hn _ => hJet n hn)

theorem regularEnergyInverseShear_numerator_jet_bound_on_collar (S : Stage s j)
    {U : Set (MeshSpace S.modes)} (hU : IsCompact U)
    {a R : ℝ} (ha : 0 ≤ a) (hCap : ∀ w ∈ U, ‖w‖ ≤ R)
    {lo hi L : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hL : L⁻¹ ∈ Icc (1 / 4 : ℝ) 4) {k : ℕ} {ε C : ℝ} {H : Phase → ℝ}
    (A : Continuation g J) (t : ℝ) (hH : ContDiffOn ℝ k H (ball 0 ε))
    (hSelected : ∀ y : Amp, SmoothEnergy y → xNorm 6 (y - A.y t) < ε →
      H (coordinates 6 y - coordinates 6 (A.y t)) = Energy.action units y 0 (A.solve t y))
    (x : Space3) (F : Amp → ℝ) (p : Coeff S) :
    let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
    let V := closure (projectCoefficients S '' active)
    let Q := R + (4 * a) * (S.modes.d : ℝ)
    let B := regularEnergyInverseShearCoordinatePrice S D 6 Q
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let y (q : Coeff S) := DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
    let η (q : Coeff S) := coordinates 6 (y q) - coordinates 6 (A.y t)
    p ∈ cthickening (4 * a) V →
    xNorm 6 (y p - A.y t) < ε →
    (∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L (fun Y => shiftAuxFields x (A.solve t (DS.translate x Y)))
        (prepare (amplitude S q)))) →
    (∀ n ≤ k, ‖iteratedFDeriv ℝ n H (η p)‖ ≤ C) →
    ∀ n ≤ k, ‖iteratedFDeriv ℝ n (fun q : Coeff S =>
      F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)) p‖ ≤
        4 * ((n ! : ℝ) * C * B ^ n) +
          (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
            (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 Q ^ 2 := by
  exact regularEnergyInverseShear_numerator_jet_bound_on_collar_on_compact_scales S hU ha hCap D (K := 4) (by norm_num)
    (by simpa only [one_div] using hL) A t hH hSelected x F p

end QG.Scalar.Fields
