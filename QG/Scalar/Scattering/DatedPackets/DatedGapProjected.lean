import QG.Scalar.Scattering.DatedPackets.DatedGapAverage
import QG.Scalar.Scattering.DatedPackets.DatedGapSingle

/-! On a single, the scheduled clipped shell equals the all-spin
daughter vector. The shell itself enforces both energy clips. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2} {U : ℕ → Op x.H} {G : Spectrum x.H}

open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private colour_length from QG.Scalar.Scattering.Products.PoleColourPrice
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private datedGap_dyad_ge_two from QG.Scalar.Scattering.DatedPackets.DatedGapSingle
open private energyPair_no_single from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem datedGap_projected (p : Packets x) (h : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hF : x.F = S.fock c.hbar) (hU : w.DatedWindow C (ramp c) (profile c) S U)
    (n : ℕ) {v : x.H.E} (hv : orderedCount S 1 v = v) :
    w.datedShell S U n v = (Complex.I * (c.hbar : ℂ)) •
      datedGapDaughters p S (lateShear c).cut (datedGapCut c W j₀ w.d) n v := by
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let s := cutDyad D.first n
  let ℓ := gapStageWidth D s
  let B := (2*w.C₁+1)*((1 : ℕ)+1 : ℝ)
  let z : ℂ := Complex.I * (c.hbar : ℂ)
  let T := datedGapDaughters p S cut D n
  let Q := (S.fock c.hbar).energy.P (Iic B)
  obtain ⟨hr,hWidth,hStage⟩ := datedGap_schedule h n
  change s = (2 : ℝ) ^ (w.d + n) at hr
  have hℓ : ℓ = wickVertexDyadicStageLength (w.J n) := by
    unfold ℓ
    rw [hr]
    exact hWidth
  have hActive : D.firstStage ≤ D.stage s := hr.symm ▸ hStage
  have hs : 0 < s := cutDyad_pos _ _
  have hLength : 1 ≤ ℓ := hℓ.symm ▸ (colour_length (w.stage n).1 (w.stage n).2).1
  have hB : c.hbar ≤ B := by
    dsimp only [B]
    push_cast
    linarith [w.energy,c.quantum]
  have hOut : 2 * c.hbar / s ≤ B := by
    have hr₂ : 2 ≤ s := by rw [hr]; exact datedGap_dyad_ge_two hd n
    exact ((div_le_iff₀ hs).mpr (by
      nlinarith only [mul_nonneg c.quantum.le (sub_nonneg.mpr hr₂)])).trans hB
  have hOne : c.hbar / s ≤ B := (div_le_div_of_nonneg_right
    (by linarith [c.quantum] : c.hbar ≤ 2*c.hbar) hs.le).trans hOut
  have hWindow (a b : x.H.E) :
      ⟪a,U n b⟫_ℂ = wickVertexDyadic_windowForm C c (ramp c) (profile c) s ℓ
        (w.I n) S (w.cap n) (w.F n) B a b := by
    rw [hℓ, hr]
    exact hU n a b
  have hPure (m : ℕ) (hm : m ≠ 1) : S.wave m v =ᵐ[volume] 0 := by
    simpa only [hv] using orderedCount_wave_other S hm v
  have hPair (m : ℕ) (hm : m ≠ 2) : S.wave m (z • T v) =ᵐ[volume] 0 := by
    filter_upwards [S.wave_smul m z (T v),
      (datedGapDaughters_wave p hF cut D n v).2 m hm] with k hk hz
    change S.wave m (T v) k = 0 at hz
    rw [hk, Pi.smul_apply, hz, smul_zero]
    rfl
  change wickVertexDyadic_projectedShell S c.hbar (w.C₁ / (2 : ℝ)^(w.d+n))
    (w.C₂ / ((2 : ℝ)^(w.d+n))^2) (U n + (U n).adjoint) v = z • T v
  rw [← hr]
  apply rareReturn_closingSingle_projectedShell_of_pairMatrix C c (ramp c) (profile c)
    s ℓ (w.I n) S (w.cap n) (w.F n) B _ _ (U n) hWindow hPure hPair
  intro u
  have hMatrix := rareReturn_closingSingle_projectedShell_matrix C c (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 hs hLength (w.I n)
    (by rw [hℓ, hr]; exact w.meets n) (by rw [hℓ, hr]; exact w.covers n)
    S (w.cap n) (w.F n) (w.bounded n) (w.cutoff n) (datedGap_plateau h hd n (by omega))
    w.energy w.square (c.quantum.le.trans hB) (U n) hWindow v u hPure
  refine hMatrix.trans ((datedGapDaughters_average p hF cut D n (ramp c) rfl hActive
    _ (Q v) (energyPair_no_single S c B u)).trans ?_)
  have hAdj : Q.adjoint = Q := (S.fock c.hbar).energy.symm (Iic B) measurableSet_Iic
  have hFix : Q (T v) = T v := by
    have he := boundedEnergy_mono hOut (datedGapDaughters_energy p hF cut D n v)
    rwa [boundedEnergy, hF] at he
  have hClip : T (Q v) = T v := datedGapDaughters_clip p hF cut D n hOne v
  change ⟪Q (countNumberSector S 2 u),z • T (Q v)⟫_ℂ = _
  rw [hClip, ← Q.adjoint_inner_right, hAdj, map_smul, hFix]

end QG.Scalar.Scattering
