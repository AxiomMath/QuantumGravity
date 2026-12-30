import QG.Scalar.Integration.Calibration.RegisteredScalarAntiWick
import QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingTransported

/-! The transported pair uses the registered physical anti-Wick middle
on the dilated native mesh. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson
open QG.Scalar.Fields
open QG.Scalar.Geometry.NativeAntiWickCoherent (MeshSpace label)

private theorem antiWick_eq_of_entries {H : Hilbert} (F : ScalarModel.Fock H 1)
    (P : DS.Modes) (symbol : Amp → ℝ) {A B : Op H}
    (hA : DS.antiWick F P symbol A) (hB : DS.antiWick F P symbol B) :
    A = B := by
  have hColumn (g : Amp) (hg : Amplitude g) : A (F.expVec g) = B (F.expVec g) := by
    apply F.total.eq_of_inner_right ℂ
    intro t ht
    induction ht using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, hf, rfl⟩ := hu
      exact (hA.2 f g hf hg).2.trans (hB.2 f g hf hg).2.symm
    | zero => simp only [inner_zero_left]
    | add u v _ _ hu hv => rw [inner_add_left, inner_add_left, hu, hv]
    | smul a u _ hu => rw [inner_smul_left, inner_smul_left, hu]
  apply ContinuousLinearMap.ext_on F.total
  rintro _ ⟨g, hg, rfl⟩
  exact hColumn g hg

/-- Both constructions have the same matrix entries on the full coherent
span, using Lebesgue measure on the same physical mesh. -/
theorem registeredNativeMiddle_eq_coherentIntegral {c : Constants} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (j : ℕ) (P : DS.Modes)
    (b : MeshSpace P → ℝ) (hb : ContDiff ℝ 3 b) (hc : HasCompactSupport b) :
    let Q := registeredAntiWickModes c j P
    let h := regularFitLocalSymbol_integrable Q (by unfold r; positivity : r j ≠ 0)
      (show ContDiff ℝ 2 b from hb.of_le (by norm_num)) hc
    registeredNativeAntiWickMiddle x j P (nativeScalarHeatSymbol P j b)
      (nativeScalarHeatSymbol_continuous j hb) (nativeScalarHeatSymbol_compact j hc) =
      regularCoherentIntegral S Q _ h := by
  intro Q h
  let a := nativeScalarHeatSymbol P j b
  have hLeft : DS.antiWick (registeredAntiWickFock x.F) Q
      (fun w => a ((r j)⁻¹ • label Q w)) _ :=
    registeredNativeAntiWickMiddle_entries x j P a
      (nativeScalarHeatSymbol_continuous j hb) (nativeScalarHeatSymbol_compact j hc)
  apply antiWick_eq_of_entries _ Q _ hLeft
  have hRight := regularCoherentIntegral_antiWick S Q (r j) b h
  have hFields : (registeredAntiWickFock x.F).expVec = (S.fock 1).expVec := by
    change x.F.expVec = (S.fock 1).expVec
    rw [hF]
    rfl
  have hSymbol (w : Amp) :
      a ((r j)⁻¹ • label Q w) =
        b ((r j)⁻¹ • label Q w) -
        (r j)⁻¹ ^ 2 * regularModeLaplacian Q b
          ((r j)⁻¹ • label Q w) := by
    unfold a nativeScalarHeatSymbol regularFitLocalSymbol
    rw [inv_pow]
    rfl
  rw [show (fun w => a ((r j)⁻¹ • label Q w)) = _ from funext hSymbol]
  simpa only [DS.antiWick, hFields] using hRight

end QG.Scalar.Integration
