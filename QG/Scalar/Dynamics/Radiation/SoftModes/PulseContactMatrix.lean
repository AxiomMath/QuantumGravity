import QG.Scalar.Scattering.DatedPackets.DatedGapAverage
import QG.Scalar.Scattering.DatedPackets.DatedGapSingle
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionIndices

/-! The actual two-one matrix of each signed contact on the selected
schedule. The cutoffs have already been removed in the contact definition. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Scalar.Integration.RegisteredSplitting
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private physicalSymmetry_matrix cartesianShellContact
  from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private idealColourContact_cartesian
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {N : ℕ}
    {P : WickVertexCubeFamily N} {w : SplittingWindows N c} {B : ℕ → Op x.H}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}

/-- Projecting the actual contact removes the scalar Haar and mate
averages, with the physical phase on the raising entry. -/
theorem pulseContact_matrix (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (n : ℕ) (u v : x.H.E) (hu : S.wave 1 u =ᵐ[volume] 0) :
    ⟪u,wickVertexDyadic_physicalSymmetry S (B n) v⟫_ℂ =
      Complex.I * c.hbar * sectorInner (S.wave 2 u)
        (datedGapRow c (lateShear c).cut (datedGapCut c W j₀ w.d) n (S.wave 1 v)) := by
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let s := cutDyad D.first n
  let ℓ := gapStageWidth D s
  let K (a b : x.H.E) := ∫ q, cartesianShellContact c (ramp c) D.rho ℓ s
    (S.wave 2 a) (S.wave 1 b) q ∂relativeEntry_wickShellMeasure 0
  let M (a b : x.H.E) := (Real.sqrt s : ℂ) * (K a b + star (K b a))
  obtain ⟨hs,hWidth,hStage⟩ := datedGap_schedule hw n
  change s = idealColourCutRadius w n at hs
  have hℓ : ℓ = wickVertexDyadicStageLength (w.J n) := by
    unfold ℓ
    rw [hs]
    exact hWidth
  have hActive : D.firstStage ≤ D.stage s := hs.symm ▸ hStage
  have hK (a b : x.H.E) : idealColourContact P (ramp c) (profile c) w S 0 n a b = K a b := by
    rw [idealColourContact_cartesian _ _ _ (profile_edges c).1 (profile_edges c).2]
    unfold K
    rw [hℓ,hs]
    rfl
  have hM (a b : x.H.E) : ⟪a,B n b⟫_ℂ = M a b := by
    rw [hB n,hK,hK]
    unfold M
    rw [hs]
    rfl
  refine (physicalSymmetry_matrix S (B n) M hM u v).trans
    ((datedGapDaughters_average p hF cut D n (ramp c) rfl hActive u v hu).trans ?_)
  rw [inner_smul_right, datedGapDaughters_inner p hF]

/-- The coherent diagonal uses both orientations of a single raising matrix. -/
theorem pulseContact_diagonal (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hw : Scheduled W j₀ w) (hB : PulseContacts P (ramp c) (profile c) w S B)
    (J : Finset ℕ) (a : Amp) :
    (idealColourSymbol S (pulseContactBlock S B J) a a).re =
      2 * (∑ n ∈ J, Complex.I * (c.hbar : ℂ) *
        sectorInner (S.wave 2 (datedGapPower S 2 a))
          (datedGapRow c (lateShear c).cut (datedGapCut c W j₀ w.d) n
            (S.wave 1 (datedGapPower S 1 a)))).re := by
  let u := datedGapPower S 2 a
  let v := datedGapPower S 1 a
  let R := pulseContactBlock S B J
  have hu : S.wave 1 u =ᵐ[volume] 0 :=
    orderedCount_wave_other S (by decide : (1 : ℕ) ≠ 2) (S.expVec a)
  have hR : R.adjoint = R := (pulseContactBlock_self hB J).star_eq
  have hmate : ⟪v,R u⟫_ℂ = conj ⟪u,R v⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hR]
  change (⟪u,R v⟫_ℂ + ⟪v,R u⟫_ℂ).re = _
  rw [hmate,Complex.add_re,Complex.conj_re,← two_mul]
  unfold R pulseContactBlock
  rw [sum_apply, inner_sum]
  exact congrArg (fun z : ℂ => 2 * z.re) (Finset.sum_congr rfl fun n _ =>
    pulseContact_matrix p hF hw hB n u v hu)

end QG.Scalar.Dynamics.Radiation
