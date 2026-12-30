import QG.Scalar.Fields.Newton.Profiles.NewtonOrdinaryProbe
import QG.Scalar.Laboratory.NewtonPhases

/-! Bounded Newton phase readings from a fitted graph on a comparison column. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral
open QG.Scalar.Fields (line_valid newton_ordinary_probe_graph spectral_phase_error)
open private cis_norm cis_dist_le from QG.Scalar.Fields.Reconstruction.ReadingTransfer

variable {c : Constants} {x : Realized c}

/-- The Hilbert comparison, centred fitted graph error, and scalar
discrepancy control the actual bounded Weyl reading. -/
theorem newton_fitted_phase_bound (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {u v g : x.H.E} {b m : ℝ} (hu : ‖u‖ = 1)
    (hg : Graph (w.Φ (responseProbe L f)).operator v g) :
    ‖w.W (responseProbe L f) u - cis b • u‖ ≤ 2 * ‖u - v‖ + ‖g - m • v‖ + |m - b| := by
  let A := w.Φ (responseProbe L f)
  let U := w.W (responseProbe L f)
  have hφ : Amplitude (responseProbe L f) := line_valid (dilate_valid hL hf) _
  have hStone := (w.physical _ hφ).1 1 v
  simp only [one_smul] at hStone
  change U v = A.bounded (wave 1) v at hStone
  have hFit : ‖U v - cis m • v‖ ≤ ‖g - m • v‖ := by
    rw [hStone]
    exact spectral_phase_error A hg m
  have hComparison : ‖U u - cis m • u‖ ≤ ‖u - v‖ + (‖g - m • v‖ + ‖u - v‖) := by
    calc
      _ ≤ ‖U u - U v‖ + (‖U v - cis m • v‖ + ‖cis m • v - cis m • u‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ _ := by
        rw [← U.map_sub, U.norm_map, ← smul_sub, norm_smul, cis_norm, one_mul,
          norm_sub_rev v u]
        exact add_le_add le_rfl (add_le_add hFit le_rfl)
  have hCenter : ‖cis m • u - cis b • u‖ ≤ |m - b| := by
    rw [← sub_smul, norm_smul, hu, mul_one, ← Real.norm_eq_abs]
    exact cis_dist_le m b
  change ‖U u - cis b • u‖ ≤ _
  calc
    _ ≤ ‖U u - cis m • u‖ + ‖cis m • u - cis b • u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith only [hComparison, hCenter]

/-- A one-wait ordinary comparison for the bounded phase reading. The
norm tolerance is chosen before the laboratory scale. -/
def NewtonOrdinaryFit (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (z h : Label) (t : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
    ∃ (f : Amp) (v y : x.H.E) (q : ℂ),
      Amplitude f ∧ ‖q‖ = 1 ∧
      Graph ((S.fock c.hbar).energy.power 1) v y ∧ ‖y‖ ≤ L * η ∧
      |2 * (pairAmp f (amplitude c.hbar h)).im -
        ell c (amplitude c.hbar h) (e.flow (energyData c z) t)| ≤ η ∧
      ‖x.wait (L * t) (launch w z L) -
        q • x.J (S.scaling L (S.displacement (L • f) v))‖ ≤ η

/-- On the actual waited vector, a fitted ordinary graph with sublinear
norm and a convergent fitted scalar give the physical phase limit. -/
theorem phaseProbe_tendsto_of_ordinary_fit (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {z h : Label} {t : ℝ} (hc : commutingShift h = 0) (hFit : NewtonOrdinaryFit w e S z h t) :
    Tendsto (fun L : ℝ => phaseProbe w L t z h) atTop
      (𝓝 (cis (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)))) := by
  let b := ell c (amplitude c.hbar h) (e.flow (energyData c z) t)
  have ha : Amplitude (amplitude c.hbar h) := amplitude_valid c.quantum h
  obtain ⟨C, hC, hProbe⟩ := newton_ordinary_probe_graph w A S B hx h hc
  apply phaseProbe_tendsto_of_macroscopic w
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (C + 4)
  have hDen : 0 < C + 4 := by positivity
  have hη : 0 < η := div_pos hε hDen
  have hBudget : (C + 4) * η = ε := by
    dsimp only [η]
    field_simp [hDen.ne']
  filter_upwards [eventually_gt_atTop (0 : ℝ), hFit η hη] with L hL hFitL
  obtain ⟨f, v, y, q, hf, hq, hy, hyNorm, hScalar, hErr⟩ := hFitL
  let u := x.wait (L * t) (launch w z L)
  let r := q • x.J (S.scaling L (S.displacement (L • f) v))
  let m := 2 * (pairAmp f (amplitude c.hbar h)).im
  have hu : ‖u‖ = 1 := by
    simpa only [u, launch, LinearIsometryEquiv.norm_map] using QG.Cutoffs.vacuumNorm x.D
  change |m - b| ≤ η at hScalar
  change ‖u - r‖ ≤ η at hErr
  obtain ⟨g, hg, hgNorm⟩ := hProbe hL hy hf hq
  have hCentre : ‖g - m • r‖ ≤ C * η := by
    refine hgNorm.trans ((mul_le_mul_of_nonneg_left hyNorm (div_nonneg hC hL.le)).trans_eq ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne']
  have hWeyl := newton_fitted_phase_bound w hL ha (b := b) (m := m) hu hg
  let U := run w L [(z,t)]
  rw [dist_eq_norm]
  change ‖U.symm (w.W (responseProbe L (amplitude c.hbar h)) (U x.o)) - cis b • x.o‖ < ε
  rw [← U.norm_map, map_sub, map_smul, U.apply_symm_apply]
  change ‖w.W (responseProbe L (amplitude c.hbar h)) u - cis b • u‖ < ε
  exact hWeyl.trans_lt (by linarith only [hBudget, hη, hErr, hCentre, hScalar])

end QG.Scalar.Laboratory
