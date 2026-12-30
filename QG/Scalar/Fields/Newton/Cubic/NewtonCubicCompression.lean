import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeparation
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourShell

/-! The actual cubic shell and the ideal shell limit agree on the
projected output band at every surviving date. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_spec profile_edges occupation occupation_spec)
open QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)
open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N start : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {U : ℝ → ℕ → Op completedHilbert}

/-- On band ten the exact dated cubic shell at ceiling `2*d` has the
same output as the ideal single-shell graph limit, for every input
in the domain of that limit. -/
theorem newton_cubic_compression
    (hW : Scheduled W start w) (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    (V : ℕ → ℕ → Op completedHilbert)
    (hV : ∀ k i : ℕ, let D := (2*w.C₁+1)*((k : ℝ)+1)
      IdealColourCutRow C (ramp c) (profile c) w completedSectors D i
        (idealColourCutReferenceCap w D i) (idealColourCutReferenceProfile w D i) (V k i))
    (T : ℕ → (idealColourEnergyPower completedSectors c).domain →ₗ[ℂ] completedHilbert.E)
    (hT : ∀ i (v : (idealColourEnergyPower completedSectors c).domain),
      Tendsto (fun k => idealColourCutShell w completedSectors i (V k i) (v : completedHilbert.E))
        atTop (𝓝 (T i v))) {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ, b*L ≤ d → d ≤ A*L →
      ∀ z i, newtonProfileRegion w z L i →
        ∀ v : (idealColourEnergyPower completedSectors c).domain,
          let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
          P (w.datedShell completedSectors (U (2*d)) i (v : completedHilbert.E)) = P (T i v) := by
  obtain ⟨jmin, hLate⟩ := eventually_atTop.mp (newton_profile_plane_floor c hA)
  obtain ⟨_, _, hRows⟩ := idealColourCut_row_price C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  let D (k : ℕ) : ℝ := (2*w.C₁+1)*((k : ℝ)+1)
  have hTop : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun k => by
      dsimp only [D]
      nlinarith [mul_nonneg hC₁ (Nat.cast_nonneg (α := ℝ) k)]) tendsto_natCast_atTop_atTop
  filter_upwards [newton_profile_separation hW jmin (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4*w.C₁/b)]
    with L hSep hL hLarge
  intro d hdLo hdHi z i hi v P
  let S := completedSectors
  let E : Spectrum completedHilbert := (base c).F.energy
  let s := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let t := idealColourCutCount w i
  let x := d + 10*(d/1000)
  let X := E.P (Iic x)
  let Q := E.P (Iic (2*d))
  let F := w.datedShell S (U (2*d)) i
  let B (k : ℕ) := idealColourCutShell w S i (V k i)
  have hd : 0 ≤ d := (mul_nonneg hb.le (zero_le_one.trans hL)).trans hdLo
  have hD : 0 ≤ 2*d := mul_nonneg (by norm_num) hd
  have hs : 1 ≤ s := idealColourCut_radius_one w i
  have hFloor : 2*d < (c.hbar / (24*s*ℓ)) * ((t : ℝ)+1) :=
    hLate (w.J i) (hSep z i hi).1 L hL d ⟨hd, hdHi⟩ s hi.2.1
  have hUp : x + 2*w.C₁/s ≤ 2*d := by
    have hTransfer : 2*w.C₁/s ≤ 2*w.C₁ := div_le_self hC₁ hs
    have hLarge' : 4*w.C₁ ≤ b*L := by
      simpa only [mul_comm L b] using (div_le_iff₀ hb).mp hLarge
    dsimp only [x]
    linarith only [hTransfer, hLarge', hdLo, hd]
  have hBandX : newtonColourBand d 10 ⊆ Iic x := fun _ hy => hy.2
  have hBandQ : newtonColourBand d 10 ⊆ Iic (2*d) :=
    hBandX.trans (Iic_subset_Iic.mpr (by dsimp only [x]; linarith only [hd]))
  have hBandMeas : MeasurableSet (newtonColourBand d 10) := measurableSet_Icc
  have hXP : X.comp P = P := by
    change E.P (Iic x) * E.P (newtonColourBand d 10) = E.P (newtonColourBand d 10)
    rw [← E.inter _ _ measurableSet_Iic hBandMeas, inter_eq_right.mpr hBandX]
  have hPQ : P.comp Q = P := by
    change E.P (newtonColourBand d 10) * E.P (Iic (2*d)) = E.P (newtonColourBand d 10)
    rw [← E.inter _ _ hBandMeas measurableSet_Iic, inter_eq_left.mpr hBandQ]
  have hPAdj : P.adjoint = P := E.symm _ hBandMeas
  have hQAdj : Q.adjoint = Q := E.symm _ measurableSet_Iic
  have hStable : ∀ᶠ k in atTop, P (B k (v : completedHilbert.E)) = P (F (v : completedHilbert.E)) := by
    filter_upwards [hTop (eventually_ge_atTop (2*d))] with k hk
    have hAgree (a : ℕ) (ha : (a : ℝ) < t) :
        w.F i a = idealColourCutReferenceProfile w (D k) i a := by
      have ha' : a < t := Nat.cast_lt.mp ha
      have hOne : w.F i a = 1 := by
        rw [hW.value]
        exact (occupation_spec c (Nat.zero_le a |>.trans_lt ha') a).2.1 ha'.le
      have hRef : a ≤ idealColourCutReferenceCap w (D k) i := ha'.le.trans (le_max_right _ _)
      rw [hOne, idealColourCutReferenceProfile, ite_eq_left hRef]
    have hComp : Q.comp ((B k).comp Q) = F :=
      wickVertexDyadic_projectedReferenceCompatibility C c (ramp c) (profile c)
        (zero_lt_one.trans_le hs) (idealColourCut_stage w i).1 (w.I i) (w.meets i) S
        (w.cap i) (idealColourCutReferenceCap w (D k) i) (w.F i)
        (idealColourCutReferenceProfile w (D k) i) (w.bounded i) (w.cutoff i)
        (idealColourCut_reference_bounded w (D k) i) (idealColourCut_reference_cutoff w (D k) i)
        hAgree (w.C₁/s) (w.C₂/s^2) hk hFloor (U (2*d) i) (V k i) (hU (2*d) hD i) (hV k i)
    obtain ⟨B', hB', _, hTransfer⟩ := hRows i (D k) (hD.trans hk) _ _
      (idealColourCut_reference_bounded w (D k) i) (idealColourCut_reference_cutoff w (D k) i)
    rw [idealColourCut_row_unique hB' (hV k i)] at hTransfer
    have hTransferX : (E.P (Iic (x + 2*w.C₁/s))).comp ((B k).comp X) = (B k).comp X :=
      hTransfer x
    have hWide : Q.comp ((B k).comp X) = (B k).comp X := by
      rw [← hTransferX, ← ContinuousLinearMap.comp_assoc, (wickVertexDyadic_windowAbsorb E hUp).1]
    have hWideP : Q.comp ((B k).comp P) = (B k).comp P := by
      calc
        _ = (Q.comp ((B k).comp X)).comp P := by simp only [ContinuousLinearMap.comp_assoc, hXP]
        _ = _ := by rw [hWide, ContinuousLinearMap.comp_assoc, hXP]
    have hBAdj : (B k).adjoint = B k := by
      apply wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      change star (V k i + star (V k i)) = V k i + star (V k i)
      rw [star_add, star_star, add_comm]
    have hLeft : P.comp ((B k).comp Q) = P.comp (B k) := by
      have h := congrArg (fun A : Op completedHilbert => A.adjoint) hWideP
      simpa only [ContinuousLinearMap.adjoint_comp, hPAdj, hQAdj, hBAdj,
        ContinuousLinearMap.comp_assoc] using h
    have hEq : P.comp F = P.comp (B k) := by
      rw [← hComp, ← ContinuousLinearMap.comp_assoc P Q, hPQ, hLeft]
    exact (DFunLike.congr_fun hEq (v : completedHilbert.E)).symm
  have hProjected : Tendsto (fun k => P (B k (v : completedHilbert.E))) atTop (𝓝 (P (T i v))) :=
    (P.continuous.tendsto (T i v)).comp (hT i v)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hStable.mono fun _ h => h.symm)) hProjected

end QG.Scalar.Fields
