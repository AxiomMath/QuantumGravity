import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardedRow
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadPartition
import QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition

/-! A polynomial bound for the two polarized corrections on the
projected interval, uniform in the finite input count. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide)
open QG.Scalar.Laboratory (newtonColourDifference newtonColourVisible newtonColourRaw newton_colour_finite)
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private guard from QG.Scalar.Integration.LocalTests.RegisteredColourInterior

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {N : ℕ}

theorem broad_rough_difference (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
        let stage := fun i => W.stage (r i)
        ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (n : ℕ) (x : completedHilbert.E),
          finiteCount (base c) n x → (base c).F.energy.P (Icc (d/4) (4*d)) x = x →
          let T := newtonColourVisible c visible stage (Y.K b) (2*d) n
          ‖newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n x - T x‖ ≤
            d^30*‖x‖ := by
  filter_upwards [broad_middle_price c C] with j₀ hMiddle
  intro W η Z visible Ec δ a Y hδ ha hW s first near hNear stage
  obtain ⟨late,hLate⟩ := eventually_atTop.mp
    ((hMiddle Z Y hδ ha hW).and (broad_guard_factor c visible hW))
  have hm := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (16*(c.mass*r late)),
    broad_interval_partition c s first, broad_interval_price c] with d hd hdLate hPartition hPrice
  intro t b n x hx hBand T
  obtain ⟨I,hCard,hI,hOff,hNorm,hCount⟩ := hPartition
  let E : Spectrum completedHilbert := (base c).F.energy
  let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let Wd (j : ℕ) := E.bounded (wide c j)
  let R := newtonColourDifference c visible stage (Y.K b) (Y.A t b) near (2*d) n
  have hBand' : E.P (Icc (d/4) (4*d)) x = x := hBand
  have hEnergy : boundedEnergy (base c) (2*(2*d)) x := by
    change E.P (Iic (2*(2*d))) x = x
    calc
      _ = (E.P (Iic (2*(2*d))) * E.P (Icc (d/4) (4*d))) x :=
        congrArg (E.P (Iic (2*(2*d)))) hBand'.symm
      _ = x := by
        have hSub : Icc (d/4) (4*d) ⊆ Iic (2*(2*d)) := fun _ he => he.2.trans_eq (by ring)
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc, inter_eq_right.mpr hSub, hBand']
  have hOff' (j : ℕ) (hj : j ∉ I) : N j x = 0 ∧ Wd j x = 0 := by
    have he := hOff j hj x
    change N j (E.P (Icc (d/4) (4*d)) x) = 0 ∧ Wd j (E.P (Icc (d/4) (4*d)) x) = 0 at he
    rwa [hBand'] at he
  have hRaw := newton_colour_finite (c := c) (s := s) (visible := visible) (first := first)
    (stage := stage) (K := Y.K b) (H := Y.A t b) (near := near) (n := n)
    (show 0 < 2*d by positivity) hEnergy I
    (fun j hj => ⟨(hI j hj).1, (hI j hj).2.2.trans_eq (by ring)⟩) hOff'
  let term (j : ℕ) := (1/2 : ℂ) • (N j (R j (Wd j x)) + Wd j (R j (N j x)))
  change newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n x =
    T x + ∑ j ∈ I, term j at hRaw
  have hN (j : ℕ) (v : completedHilbert.E) : ‖N j v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (N j).le_of_opNorm_le (hNorm j).1 v
  have hW (j : ℕ) (v : completedHilbert.E) : ‖Wd j v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using (Wd j).le_of_opNorm_le (hNorm j).2 v
  have hTerm (j : ℕ) (hj : j ∈ I) : ‖term j‖ ≤ (d^30/14)*‖x‖ := by
    obtain ⟨hjFirst,hjLo,hjHi⟩ := hI j hj
    have hjLate : late ≤ j := radialDyad_strictMono.le_iff_le.mp
      ((mul_le_mul_iff_right₀ hm).mp (show c.mass*r late ≤ c.mass*r j by
        linarith only [hdLate,hjLo]))
    obtain ⟨hRow,hFactor⟩ := hLate j hjLate
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j:ℝ)^(-3/4:ℝ))
    let A := middleRow c visible stage (Y.K b) (Y.A t b) j n
    obtain ⟨hP,_,hPCount,_⟩ := newton_colour_guard c visible stage j 0
    have hGuard : guard c visible stage j = P := by
      change outerSubtractionProjection completedSectors c visible (r j)
        ((stage j:ℝ)^(-(3/4):ℝ)) = P
      rw [show (-(3/4):ℝ) = -3/4 by ring]
    rw [hGuard] at hP hPCount
    have hPNorm (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ := by
      simpa only [one_mul] using P.le_of_opNorm_le hP v
    have hR (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
        ‖R j v‖ ≤ (r j)^29*‖v‖ := by
      have he : R j = P * near j * A * near j * P :=
        hFactor (2*d) (hjHi.trans_eq (by ring)) (Y.K b) (Y.A t b) near n
      rw [he]
      change ‖P (near j (A (near j (P v))))‖ ≤ _
      have hIn := hNear.count j hjFirst n (P v) (hPCount n v hv)
      calc
        _ ≤ ‖near j (A (near j (P v)))‖ := hPNorm _
        _ ≤ ‖A (near j (P v))‖ := hNear.contract j hjFirst _
        _ ≤ (r j)^29*‖near j (P v)‖ := hRow t b n _ hIn
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((hNear.contract j hjFirst (P v)).trans (hPNorm v)) (by unfold r; positivity)
    obtain ⟨hNx,hWx⟩ := hCount j n x hx
    have hR₀ : 0 ≤ (r j)^29 := by unfold r; positivity
    have hL := (hN j _).trans ((hR _ hWx).trans (mul_le_mul_of_nonneg_left (hW j x) hR₀))
    have hU := (hW j _).trans ((hR _ hNx).trans (mul_le_mul_of_nonneg_left (hN j x) hR₀))
    calc
      _ ≤ (r j)^29*‖x‖ := by
        dsimp only [term]
        rw [norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
        have hAdd := (norm_add_le _ _).trans (add_le_add hL hU)
        linarith only [hAdd]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_div_iff₀' (by norm_num : (0:ℝ) < 14)).mpr (hPrice j hjHi)) (norm_nonneg _)
  rw [hRaw, add_sub_cancel_left]
  calc
    _ ≤ ∑ j ∈ I, ‖term j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ I, (d^30/14)*‖x‖ := Finset.sum_le_sum hTerm
    _ = (I.card:ℝ)*((d^30/14)*‖x‖) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 14*((d^30/14)*‖x‖) := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
