import QG.Scalar.Measurements.Stations.Writing.StationRimSolution
import QG.Scalar.Measurements.Stations.Writing.StationPilotEvolution
import QG.Scalar.Measurements.Stations.Writing.StationCopyForce
import QG.Scalar.Measurements.Stations.Writing.StationCopyAxes
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalTail
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct

/-! Uniform rim evolution estimates on every installed pilot copy. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

theorem stationRimLevel (D : Canonical.PilotSettings.Design) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes}
      {N : ℕ} {L C : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c},
      QG.Scalar.Integration.PilotBounds Φ e S → ∀ (T : PilotPlan w P N L C), T.design = D →
      ∀ (β : P.box) (i : Fin 6) (r : Record) {f y p}, T.sites i r = .rim f y p →
      returnedBand S T i r β → ∀ {H₀ M : ℝ}, 0 ≤ H₀ → 0 ≤ M →
      (∀ s, |T.h₀ s| ≤ H₀) →
      (∀ s ∈ tsupport (T.arms i r).h, normAmp (returnedAxis S P (T.arms i r) β.val s) ≤ M) →
      ∀ (j : Fin (T.arms i r).P),
      let a := T.arms i r
      let cost := 2*B*(1+M)*Real.sqrt a.P*H₀
      ∃ U : ℝ → Unitary x.H x.H, StationSolution (stationRimCommand D S P β a j) a.start U ∧
        ∀ (Z : StationAzimuthBasis Barriers.modes) (q : Finset ℕ) (u : ℝ) (n : ℕ)
          (F : StationCopies x (stationCopySpaces Z T q u n)) {K Y : Hilbert}
          (R : Split x.H K Y) (t : ℝ), t ∈ Set.Icc a.start a.stop →
          let A := R.left.pull (F.common.J.left.pull (unitaryOp (U t)))
          let A' := R.left.pull ((F.own (.inr i)).J.left.pull (unitaryOp (U t)))
          StationWeylCost (originalSectors x) R A cost ∧
            StationColumnChange x R A A' (cost*T.localizationError*(1+cost)) := by
  obtain ⟨B, hB, hForce⟩ := stationCopyForce D
  refine ⟨B, hB, ?_⟩
  intro c x w e b χ P N L C S Φ hΦ T hDesign β i r f y p hSite hBand H₀ M hH₀ hM hBase hNorm j a cost
  let G := stationRimCommand D S P β a j
  let g := returnedAxis S P a β.val
  let z (s : ℝ) := Complex.I * ((Real.sqrt j.val * a.h s : ℝ) : ℂ)
  let τ := a.stop - a.start
  let cap := Real.sqrt a.P * H₀ / τ
  let rate := cost / τ
  have hτ : 0 < τ := sub_pos.mpr a.forward
  have hcap : 0 ≤ cap := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hH₀) hτ.le
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hrate : 0 ≤ rate := div_nonneg hcost hτ.le
  have hRate : rate = cap * (2*B*(1+M)) := by dsimp only [rate, cap, cost]; ring
  have hε := T.localizationNonneg
  have hd : 1 ≤ Real.sqrt a.P := Real.one_le_sqrt.mpr (by exact_mod_cast a.levels_positive)
  have hValid (s : ℝ) : Amplitude (g s) :=
    Geometry.DifferenceProof.mapValid (S [(P.z β.val,s)]).continuous.2 (a.valid.2.2 s)
  obtain ⟨_, _, _, _, _, hWindow⟩ := (T.limits.2.2 i r).2.2
  rw [hSite] at hWindow
  obtain ⟨_, _, _, _, hPulse, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hWindow
  have hCoeff (s : ℝ) : ‖z s‖ ≤ cap := by
    have hh : |a.h s| ≤ H₀ / τ := by
      rw [show a.h = (fun s => T.h₀ ((s-a.start)/τ)/τ) from hPulse]
      simpa only [abs_div, abs_of_pos hτ] using div_le_div_of_nonneg_right
        (hBase ((s-a.start)/τ)) hτ.le
    have hj : Real.sqrt j.val ≤ Real.sqrt a.P :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)
    calc
      ‖z s‖ = Real.sqrt j.val * |a.h s| := by
        simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt a.P * (H₀ / τ) :=
        mul_le_mul hj hh (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = cap := (mul_div_assoc _ _ _).symm
  have hTail : ∀ s ∈ tsupport a.h, Canonical.StationSources.angularTail Barriers.modes
      T.localizationError (T.bands i) (g s) := by
    unfold returnedBand at hBand
    rw [hSite] at hBand
    exact hBand
  obtain ⟨_, _, ⟨B₁, _, hBound⟩, U, hStart, hDeriv⟩ := stationRimSolution hΦ T β i r hSite j
  have hSol : StationSolution G a.start U := by
    dsimp only [G]
    rw [← hDesign]
    exact ⟨hStart, hDeriv⟩
  have hBound' (s : ℝ) : ‖G s‖ ≤ B₁ := by
    simpa only [G, hDesign] using hBound s
  refine ⟨U, hSol, ?_⟩
  intro Z q u n F K Y R t ht A A'
  have hCommand (s : ℝ) :
      StationWeylCost (originalSectors x) R (R.left.pull (G s)) rate ∧
      StationColumnChange x R ((F.common.install R).left.pull (R.left.pull (G s)))
        (((F.own (.inr i)).install R).left.pull (R.left.pull (G s))) (rate*T.localizationError) := by
    by_cases hs : s ∈ tsupport a.h
    · let V := stationCopySpaces Z T q u n (.inr i)
      let η := ‖ampLp (g s) - V.starProjection (ampLp (g s))‖
      have hProjection : η ≤ T.localizationError := Z.angularTail (hTail s hs)
      obtain ⟨hCost, hChange⟩ := hForce w R F (.inr i) hd (hValid s)
      have he : R.left.pull (G s) = z s • stationRimOp D w R (Real.sqrt a.P) (g s) := by
        rw [show G s = z s • stationRimField D w (Real.sqrt a.P) (g s) from rfl, map_smul]
        rfl
      have hg₀ : 0 ≤ normAmp (g s) := Real.sqrt_nonneg _
      have hg := hNorm s hs
      have hCostBound : ‖z s‖ * (2*B*normAmp (g s)) ≤ rate := by
        rw [hRate]
        exact mul_le_mul (hCoeff s) (mul_le_mul_of_nonneg_left
          (hg.trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
          (by positivity) hcap
      have hChangeBound :
          ‖z s‖ * (B*(1+normAmp (g s))*(2*η)) ≤ rate*T.localizationError := by
        calc
          _ ≤ cap * (B*(1+M)*(2*T.localizationError)) := by
            exact mul_le_mul (hCoeff s)
              (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hg) hB)
                (mul_le_mul_of_nonneg_left hProjection zero_le_two) (by positivity) (by positivity))
              (by positivity) hcap
          _ = _ := by rw [hRate]; ring
      rw [he, map_smul, map_smul]
      exact ⟨(hCost.smul (z s)).mono hCostBound, (hChange.smul (z s)).mono hChangeBound⟩
    · have hZero : G s = 0 := by simp [G, stationRimCommand,
        image_eq_zero_of_notMem_tsupport hs]
      have hZeroCost : StationWeylCost (originalSectors x) R (0 : Op Y) 0 := by
        simpa only [zero_smul, norm_zero, zero_mul] using
          (StationWeylCost.one (originalSectors x) R).smul (0 : ℂ)
      simp only [hZero, map_zero]
      exact ⟨hZeroCost.mono hrate,
        (StationColumnChange.of_eq x R 0).mono (mul_nonneg hrate hε)⟩
  obtain ⟨hW, hΔ⟩ := stationPilotEvolution F.common (F.own (.inr i)) R G U hSol hBound'
    hrate (mul_nonneg hrate hε) (fun s _ => (hCommand s).1) (fun s _ => (hCommand s).2) t ht
  have hReach : (t-a.start)*rate ≤ cost := by
    calc
      _ ≤ τ*rate := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 _) hrate
      _ = _ := by dsimp only [rate]; rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
  refine ⟨hW.mono hReach, hΔ.mono ?_⟩
  have ht₀ := sub_nonneg.mpr ht.1
  rw [← mul_assoc (t-a.start) rate T.localizationError]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hReach hε) (add_le_add (le_refl 1) hReach)
    (by positivity) (mul_nonneg hcost hε)

end QG.Scalar.Measurements.Stations
