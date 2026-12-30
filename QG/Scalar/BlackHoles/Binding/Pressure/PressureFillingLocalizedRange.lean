import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingAttainedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCalibratedRank
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowedBoseRead

/-! The exact retained shell and its localization through both coefficient inverses. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral QG.Scalar.Laboratory
open scoped Classical FourierTransform SchwartzMap

namespace QG.Scalar.Binding.PressureFillingLocalizedRange

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingAttainedRange (exists_attained_range_positive)
open PressureFillingCalibratedRank (KineticSelection BoseKineticOutcome boseSynthesis
  menuSynthesis_apply)
open PressureFillingCentreClamp (clipCentre)
open PressureFillingDilation (momentumDilation)
open PressureFillingEnergyFilter (energyFilter)
open PressureFillingFinalWindow (windowOp)
open PressureFillingMomentumBump (momentumBump)
open PressureFillingNeutralFilter (filtered)
open PressureFillingNeutralOperators (neutralBound)
open PressureFillingOccupationLocalization (test)
open PressureFillingPhysicalBoseMenu (physicalMenu)
open PressureFillingWindowFourier (windowKernel)
open PressureFillingWindowedBoseRead (windowed_menu_read)
open private chart_pos from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBoseMenu

variable {c : Constants} {x : Realized c}

section Kinetic

variable {ι : Type} [Fintype ι] {r A lo hi penalty target σ : ℝ} {η : 𝓢(ℝ, ℂ)}
variable {raw : EuclideanSpace ℂ ι →ₗᵢ[ℂ] x.H.E} {profile : ∀ n, Shell n → Spins n → Prop}

/-- A common contracted and normalized shell on the same kinetic coefficient
space. The formula identifies its action through the original Bose menu. -/
structure AttainedSelection (S : KineticSelection x r η A lo hi penalty raw profile)
    (target σ : ℝ) where
  scale : ℝ
  scale_positive : 0 < scale
  scale_mem : scale ∈ Icc (target / hi) (target / lo)
  centre : scale * clipCentre lo hi S.centre = target
  polar : S.range →L[ℂ] S.range
  install : S.range →ₗᵢ[ℂ] x.H.E
  polar_norm : ‖polar‖ ≤ (1 - 2 * Real.sqrt ((target / lo) ^ 2 * penalty⁻¹) / (A * σ))⁻¹
  install_eq : ∀ u, install u =
    windowOp x target σ (momentumDilation x scale (energyFilter x η A S.centre
      (filtered x r A (raw (S.pullback (polar u) : EuclideanSpace ℂ ι)))))
  supported : ∀ u, RotationSinglet x (install u) ∧ Supported x (install u) (fun n k j =>
    profile n (scale⁻¹ • k) j ∧ |Body.energy c k - target| < σ ∧ ‖Body.momentum c k‖ < σ)

theorem exists_attainedSelection (S : KineticSelection x r η A lo hi penalty raw profile)
    (hA : 0 < A) (hσ : 0 < σ) (hlo : 0 < lo) (hInterval : lo ≤ hi) (hTarget : 0 < target)
    (hPenalty : 0 < penalty)
    (hSmall : 2 * (2 * Real.sqrt ((target / lo) ^ 2 * penalty⁻¹) / (A * σ)) < 1) :
    Nonempty (AttainedSelection S target σ) := by
  let : FiniteDimensional ℂ S.range := S.finite
  let H : Hilbert := { E := S.range }
  let U : Iso H x.H := S.range.subtypeₗᵢ
  have hTest (u : H.E) : Supported x (U u) profile :=
    fun n => ((S.output u).2.2.1 n).mono fun _ hk j hj => (hk j hj).1
  have hSpin (u : H.E) : RotationSinglet x (U u) := (S.output u).2.1
  have hEnergy (u : H.E) : Supported x (U u) (fun _ k _ => Body.energy c k ∈ Icc lo hi) :=
    fun n => ((S.output u).2.2.1 n).mono fun _ hk j hj => (hk j hj).2
  obtain ⟨s, hs, hc, R, V, hR, hV, _, hSupport⟩ :=
    exists_attained_range_positive x (e := S.centre) U hA hσ hlo hInterval hTarget
      (inv_nonneg.mpr hPenalty.le) hSmall hTest hSpin hEnergy (fun u => by
        obtain ⟨_, _, _, hD, hP, hNorm⟩ := S.output u
        exact ⟨_, _, hD, hP, hNorm⟩)
  refine ⟨⟨s, (div_pos hTarget (hlo.trans_le hInterval)).trans_le hs.1, hs, hc, R, V, hR, ?_, hSupport⟩⟩
  intro u
  rw [hV u]
  exact congrArg (fun v => windowOp x target σ (momentumDilation x s v)) ((S.output (R u)).1.symm)

/-- The final isometry preserves every dimension from the kinetic selection. -/
theorem AttainedSelection.finrank {S : KineticSelection x r η A lo hi penalty raw profile}
    (V : AttainedSelection S target σ) :
    Module.finrank ℂ V.install.toLinearMap.range = Module.finrank ℂ S.range :=
  LinearMap.finrank_range_of_inj V.install.injective

end Kinetic

section Calibrated

variable {radius : Radius} {p : Body.Calibration radius}
variable {b lower entropy ξ A r penalty q pull rate target σ : ℝ} {z g : ℝ → ℝ}
variable {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy}
variable {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ}
variable {η : 𝓢(ℝ, ℂ)}

/-- The calibrated count is inherited by the literal final shell range. -/
theorem attained_calibrated_rank (O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull rate)
    (V : AttainedSelection O.selection target σ) :
    rate * A ^ 2 ≤ Real.log (Module.finrank ℂ V.install.toLinearMap.range : ℝ) := by
  rw [V.finrank]
  exact O.rank_count

/-- Both normalization maps act on the same input before the final window.
The collar constant is uniform in the physical bank, chart scale and rank. -/
theorem attained_calibrated_exterior {δ collar : ℝ} (hδ : 0 < δ) (hCollar : 0 < collar) (m : ℕ) :
    ∃ C ≥ 0, ∀ {radius : Radius} {p : Body.Calibration radius}
      {b lower entropy ξ A r penalty q pull rate target σ R B : ℝ} {z g : ℝ → ℝ}
      {D : OneDateFillingBinDesign (b ^ 3 / Real.pi) z g lower 1 entropy}
      {τ ρ M : Fin D.size → ℝ} {tail : Fin D.size → ℕ → ℝ} {η : 𝓢(ℝ, ℂ)}
      (O : BoseKineticOutcome x p D ξ τ ρ M tail A r η penalty q pull rate)
      (V : AttainedSelection O.selection target σ),
      1 ≤ R → 0 < σ → R ^ δ ≤ A * σ → 0 ≤ B → ‖V.polar‖ ≤ B →
      ∀ {S time exteriorRadius : ℝ}, V.scale ≤ S → ∀ (hr : 0 < r), 0 ≤ time →
        (∀ i, 2 * Real.pi * time + S * collar ≤ τ i) →
        b + (r + S * collar) ≤ exteriorRadius →
        tsupport η ⊆ Icc (-time) time →
        (∀ u, ‖(𝓕 η : 𝓢(ℝ, ℂ)) u‖ ≤ (neutralBound hr)⁻¹) →
        ∀ (N : ℕ), (∀ i, 0 ≤ tail i N) → ∀ u : O.selection.range,
          let K := oneDatePrefilterScale p A
          let degree := 2 * ∑ i, oneDatePrefilterPopulation D ξ K i
          let L := (∫ z, ‖windowKernel z‖) * ((∫ t, ‖η t‖) * (∫ z, momentumBump r z))
          ‖test x (div_pos (chart_pos c O.chart_pos) V.scale_positive)
            exteriorRadius degree (V.install u)‖ ≤
            (L * ((degree : ℝ) * (Fintype.card Component : ℝ) * ((∑ i, tail i N) * (K ^ N)⁻¹))
              + C / R ^ m) * (pull * K ^ (40 : ℕ) * B) * ‖u‖ := by
  obtain ⟨C, hC, hRead⟩ := windowed_menu_read (x := x) hδ hCollar m
  refine ⟨C, hC, ?_⟩
  intro radius p b lower entropy ξ A r penalty q pull rate target σ R B z g D τ ρ M tail η O V hR hσ
    hWidth hB hPolar S time exteriorRadius hS hr hTime hTimes hRadius hη hNorm N hTail u K degree L
  let raw := boseSynthesis O.banks O.scale_pos O.floor_fit
  let v := raw (O.selection.pullback (V.polar u))
  have hv : v ∈ Submodule.span ℂ (range (physicalMenu O.banks O.scale_pos O.floor_fit)) := by
    unfold v raw boseSynthesis
    rw [menuSynthesis_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i))
  rw [V.install_eq]
  have h := hRead O.chart_pos O.banks O.scale_pos O.floor_fit hR hσ hWidth
    (centre := O.selection.centre) (target := target) V.scale_positive
    hS hr hTime hTimes hRadius η hη hNorm N hTail hv
  have hvNorm : ‖v‖ ≤ (pull * K ^ (40 : ℕ) * B) * ‖u‖ := by
    have hPull : 0 ≤ pull * K ^ (40 : ℕ) :=
      (norm_nonneg O.selection.pullback.toContinuousLinearMap).trans O.pullback_norm
    calc
      _ ≤ (pull * K ^ (40 : ℕ)) * ‖V.polar u‖ := O.selection.raw_le O.pullback_norm (V.polar u)
      _ ≤ (pull * K ^ (40 : ℕ)) * (B * ‖u‖) :=
        mul_le_mul_of_nonneg_left (V.polar.le_of_opNorm_le hPolar u) hPull
      _ = _ := (mul_assoc _ _ _).symm
  have hL : 0 ≤ L := mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg
      (PressureFillingMomentumBump.momentumBump_nonneg r)))
  have hTailSum : 0 ≤ ∑ i, tail i N := Finset.sum_nonneg fun i _ => hTail i
  have hK : 0 ≤ K := O.scale_pos.le
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hCoefficient : 0 ≤ L * ((degree : ℝ) * (Fintype.card Component : ℝ) *
      ((∑ i, tail i N) * (K ^ N)⁻¹)) + C / R ^ m := by
    exact add_nonneg (mul_nonneg hL (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg hTailSum (inv_nonneg.mpr (pow_nonneg hK _))))) (div_nonneg hC (pow_nonneg hR₀ _))
  exact h.trans ((mul_le_mul_of_nonneg_left hvNorm hCoefficient).trans_eq (mul_assoc _ _ _).symm)

end Calibrated

end QG.Scalar.Binding.PressureFillingLocalizedRange
