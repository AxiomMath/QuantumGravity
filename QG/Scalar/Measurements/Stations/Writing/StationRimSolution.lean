import QG.Scalar.Measurements.Stations.Writing.StationRimField
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Geometry.Flow.StrongTransport
import QG.Scalar.Fields.Reconstruction.StrongSourceODE

/-! The ordinary unitary evolution for the installed rim command. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
    {S : History → Tangent} {Φ : Geometry.EinsteinFlow c}

def stationRimCommand (D : Canonical.PilotSettings.Design) (S : History → Tangent)
    (P : Prior e χ b H) (β : P.box) (a : Arm w L) (j : Fin a.P) (s : ℝ) : Op x.H :=
  (Complex.I * ((Real.sqrt j.val * a.h s : ℝ) : ℂ)) •
    stationRimField D w (Real.sqrt a.P) (returnedAxis S P a β.val s)

theorem stationRimSolution (hΦ : QG.Scalar.Integration.PilotBounds Φ e S) (T : PilotPlan w P N L C)
    (β : P.box) (i : Fin 6) (r : Record)
    {f y p} (h : T.sites i r = .rim f y p) (j : Fin (T.arms i r).P) :
    let a := T.arms i r
    let G := stationRimCommand T.design S P β a j
    (∀ s, (G s).adjoint = -G s) ∧ (∀ v, Continuous fun s => G s v) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖G s‖ ≤ B) ∧
      ∃ U : ℝ → Unitary x.H x.H, (∀ v, U a.start v = v) ∧
        ∀ s v, HasDerivAt (fun t => U t v) (G s (U s v)) s := by
  intro a G
  let d := Real.sqrt a.P
  let g := returnedAxis S P a β.val
  let coeff (s : ℝ) := Complex.I * ((Real.sqrt j.val * a.h s : ℝ) : ℂ)
  let F (s : ℝ) := stationRimField T.design w d (g s)
  have hd : 1 ≤ d := Real.one_le_sqrt.mpr (by exact_mod_cast a.levels_positive)
  have hTime := T.limits.2.2 i r
  obtain ⟨_, _, _, _, _, hWindow⟩ := hTime.2.2
  rw [h] at hWindow
  obtain ⟨_, _, _, _, hPulse, _, _, _, _, _, _, _, _, _, hAxis, _, _, _⟩ := hWindow
  have hStart : 0 ≤ a.start := T.limits.1.trans hTime.1
  have hStop : a.stop < P.time := hTime.2.1.trans_lt T.limits.2.1
  have hSupport : tsupport a.h ⊆ Ioo 0 P.time := by
    let τ := a.stop - a.start
    let u (s : ℝ) := (s - a.start) / τ
    have hτ : 0 < τ := sub_pos.mpr a.forward
    have hu : Continuous u := (continuous_id.sub continuous_const).div_const τ
    rw [show a.h = (fun s => T.h₀ (u s) / τ) from hPulse]
    intro s hs
    have hs' : u s ∈ tsupport T.h₀ := by
      apply tsupport_comp_subset_preimage T.h₀ hu
      exact tsupport_comp_subset (g := fun z : ℝ => z / τ) (zero_div _)
        (fun t => T.h₀ (u t)) hs
    obtain ⟨hl, hr⟩ := T.shape.2.1 hs'
    change 0 < (s - a.start) / τ at hl
    change (s - a.start) / τ < 1 at hr
    have hl' := (lt_div_iff₀ hτ).mp hl
    have hr' := (div_lt_iff₀ hτ).mp hr
    change s - a.start < 1 * (a.stop - a.start) at hr'
    exact ⟨by linarith only [hl', hStart], by linarith only [hr', hStop]⟩
  have hValid (s : ℝ) : Amplitude (g s) :=
    mapValid (S [(P.z β.val,s)]).continuous.2 (a.valid.2.2 s)
  have hPath : ContinuousOn (fun s => ampLp (g s)) (Icc 0 P.time) := by
    obtain ⟨K, hK, hTransport⟩ := stationPrior_transport hΦ
    refine (tangent_inverse_continuousOn hK
      (fun s hs => ((hTransport β).1 s hs).1) (hTransport β).2
      (a.valid.2.2 a.start)).congr ?_
    intro s _
    have he : a.axis s = a.axis a.start := (hAxis s).trans (hAxis a.start).symm
    simp only [g, returnedAxis, he]
  have hPulseCont : Continuous a.h := (a.valid.1 0).continuous
  have hCoeff : Continuous coeff :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hPulseCont))
  have hCont (v : x.H.E) : Continuous (fun s => G s v) := by
    have hSupp : tsupport (fun s => G s v) ⊆ tsupport a.h := by
      apply closure_mono
      intro s hs
      change a.h s ≠ 0
      intro hZero
      exact hs (by simp [G, stationRimCommand, hZero])
    apply continuous_of_tsupport
    intro s hs
    have hInside := hSupport (hSupp hs)
    have hNorm := (ampLp_tendsto hValid (hValid s)).mp (hPath s (Ioo_subset_Icc_self hInside))
    have hField : ContinuousWithinAt (fun t => F t v) (Icc 0 P.time) s :=
      stationRimField_limit T.design w hd (hValid s) hValid hNorm v
    have hWithin : ContinuousWithinAt (fun t => G t v) (Icc 0 P.time) s := by
      change ContinuousWithinAt (coeff • fun t => F t v) (Icc 0 P.time) s
      exact hCoeff.continuousWithinAt.smul hField
    exact hWithin.continuousAt (Icc_mem_nhds hInside.1 hInside.2)
  obtain ⟨B, hB⟩ := T.design.saturationCompact.exists_bound_of_continuous
    (T.design.saturationSmooth 0).continuous
  have hFieldBound (s : ℝ) : IsSelfAdjoint (F s) ∧ ‖F s‖ ≤ d*B :=
    stationRimField_bound T.design w hd (fun z => by simpa only [Real.norm_eq_abs] using hB z) (g s)
  have hSkew (s : ℝ) : (G s).adjoint = -G s := by
    have hStar : conj (coeff s) = -coeff s := by
      simp only [coeff, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    change (coeff s • F s).adjoint = -(coeff s • F s)
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      Complex.star_def, hStar, (hFieldBound s).1.adjoint_eq, neg_smul]
  have hCompact : HasCompactSupport a.h :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) a.valid.2.1
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuous hPulseCont
  let K := (Real.sqrt j.val * M) * (d * B)
  have hBound (s : ℝ) : ‖G s‖ ≤ K := by
    have he : ‖coeff s‖ ≤ Real.sqrt j.val * M := by
      simpa only [coeff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
        mul_le_mul_of_nonneg_left (hM s) (Real.sqrt_nonneg (j.val : ℝ))
    change ‖coeff s • F s‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul he (hFieldBound s).2 (norm_nonneg _) ((norm_nonneg _).trans he)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hBound a.start)
  exact ⟨hSkew, hCont, ⟨K, hK, hBound⟩,
    Fields.exists_strongUnitaryEvolution G hSkew hCont (fun _ _ => ⟨⟨K, hK⟩, fun s _ => hBound s⟩)
      a.start⟩

end QG.Scalar.Measurements.Stations
