import QG.Scalar.Integration.Emission.RegisteredPackedClockRetention
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockStationaryRead

/-! Radial read control when the actual section is only close to the packing plateau. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Topology

namespace QG.Scalar.Integration

open QG.Scalar.Microscopic QG.Scalar.Evaporation
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement RecoilSpace fieldContinued)
open QG.Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open ClockPolygonPlaces (guardedRecoil)
open ClockTaperedRetention (tapered)
open TerminalSpectatorTail (transform)
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention
open private taper_memLp taper_integrable from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedRetention
open private physicalStock from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum
open private integrableOnPlateau transform_eq_translated installedPackingMargin
  from QG.Scalar.Integration.Emission.RegisteredPackedClockRetention
open private guardedRecoil_memLp from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPolygonPlaces

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}

private theorem taper_one_on_registered_plateau (hs : 0 < reserve s) {k : ℝ}
    (hk : k ∈ packedClockPlateau s) : scaledPackingTaper s k = 1 := by
  change k ∈ Icc (4 / 5 * reserve s) (6 / 5 * reserve s) at hk
  have hd : k / reserve s ∈ Icc (0.8 : ℝ) 1.2 :=
    ⟨(le_div_iff₀ hs).mpr (by linarith [hk.1]), (div_le_iff₀ hs).mpr (by linarith [hk.2])⟩
  exact packingTaper_window.2.2.1 _ hd

private theorem norm_add_sq_le {H : Hilbert} (a b : H.E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (a + b)) (norm_add_le a b) 2
  nlinarith only [h, sq_nonneg (‖a‖ - ‖b‖)]

/-- The ideal section has the original shifted time-tail budget. The
actual section may leak beyond the plateau, with squared Lebesgue error
`gap`. Its two tapered read costs together are at most `3*gap + 2*tail`. -/
theorem registeredClock_radialCost_of_approximation (key : Live B) (hs : 0 < reserve key.val)
    {u ideal profile : ℝ → x.H.E} {shift gap tail : ℝ}
    (hu : MemLp u 2 volume) (hideal : MemLp ideal 2 volume)
    (hidealTail : PackedClockTailInput key.val ideal profile shift tail)
    (hgap : (∫ k, ‖u k - ideal k‖ ^ 2) ≤ gap) :
    ClockStationaryRead.radialCost key u ≤ 3 * gap + 2 * tail := by
  let s := key.val
  let d := fun k => u k - ideal k
  have hd : MemLp d 2 volume := hu.sub hideal
  have hcontract (k : ℝ) : |scaledPackingTaper s k| ≤ 1 := (physicalStock s hs).bounded k
  have hFreq : (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) ≤ ∫ k, ‖d k‖ ^ 2 := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun k => mul_nonneg
        (sub_nonneg.mpr (by
          have hk := pow_le_pow_left₀ (abs_nonneg _) (hcontract k) 2
          rwa [sq_abs, one_pow] at hk)) (sq_nonneg _)
    · exact hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    filter_upwards [hidealTail.support] with k hzero
    by_cases hk : k ∈ packedClockPlateau s
    · rw [taper_one_on_registered_plateau hs hk]
      simp
    · simp only [d, hzero hk, sub_zero]
      exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  have hIdealInt := integrableOnPlateau s hideal hidealTail.support
  have hDInt := taper_integrable hs hd
  have hTaper : tapered s u =ᵐ[volume] fun k => tapered s d k + ideal k := by
    filter_upwards [hidealTail.support] with k hzero
    have hFix : scaledPackingTaper s k • ideal k = ideal k := by
      by_cases hk : k ∈ packedClockPlateau s
      · rw [taper_one_on_registered_plateau hs hk, one_smul]
      · rw [hzero hk, smul_zero]
    simp only [tapered, d, smul_sub, hFix, sub_add_cancel]
  have hTransform (t : ℝ) : transform (tapered s u) t =
      transform (tapered s d) t + transform ideal t := by
    have hCont : Continuous (fun k : ℝ => cis (t * k)) := by unfold cis; fun_prop
    have hUnit : ∀ᵐ k : ℝ ∂volume, ‖cis (t * k)‖ ≤ 1 :=
      ae_of_all _ fun _ => by rw [cis, Complex.norm_exp_I_mul_ofReal]
    have hDif : Integrable (fun k => cis (t * k) • tapered s d k) volume :=
      hDInt.bdd_smul 1 hCont.aestronglyMeasurable hUnit
    have hCtr : Integrable (fun k => cis (t * k) • ideal k) volume :=
      hIdealInt.bdd_smul 1 hCont.aestronglyMeasurable hUnit
    unfold TerminalSpectatorTail.transform
    rw [← smul_add, ← integral_add hDif hCtr]
    congr 1
    exact integral_congr_ae (hTaper.mono fun k hk => by simp only [hk, smul_add])
  have hBudget := (ClockHilbertPlancherel.transform_plancherel (taper_memLp hs hd) hDInt)
  have hDcost : (∫ k, ‖tapered s d k‖ ^ 2) ≤ ∫ k, ‖d k‖ ^ 2 := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    exact ae_of_all _ fun k => pow_le_pow_left₀ (norm_nonneg _)
      (by rw [tapered, norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hcontract k)) 2
  have hIdeal := (ClockHilbertPlancherel.transform_plancherel hideal hIdealInt).1
  have hTime : (∫ t in (radialWindow s)ᶜ, ‖transform (tapered s u) t‖ ^ 2) ≤
      2 * (∫ k, ‖d k‖ ^ 2) + 2 * tail := by
    have hN := hBudget.1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hP := hIdeal.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    calc
      _ ≤ ∫ t in (radialWindow s)ᶜ, 2 * ‖transform (tapered s d) t‖ ^ 2 +
          2 * ‖transform ideal t‖ ^ 2 := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((hN.restrict.const_mul 2).add (hP.restrict.const_mul 2))
        exact ae_of_all _ fun t => by
          change ‖transform (tapered s u) t‖ ^ 2 ≤
            2 * ‖transform (tapered s d) t‖ ^ 2 + 2 * ‖transform ideal t‖ ^ 2
          rw [hTransform]
          exact norm_add_sq_le (transform (tapered s d) t) (transform ideal t)
      _ = 2 * (∫ t in (radialWindow s)ᶜ, ‖transform (tapered s d) t‖ ^ 2) +
          2 * ∫ t in (radialWindow s)ᶜ, ‖transform ideal t‖ ^ 2 := by
        rw [integral_add (hN.restrict.const_mul 2) (hP.restrict.const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by
        have hDn := setIntegral_le_integral hN (ae_of_all _ fun _ => sq_nonneg _)
          (s := (radialWindow s)ᶜ)
        rw [hBudget.2] at hDn
        have hp : (∫ t in (radialWindow s)ᶜ, ‖transform ideal t‖ ^ 2) ≤ tail := by
          rw [transform_eq_translated hidealTail.modulation]
          exact hidealTail.tail_budget
        linarith only [hDn, hDcost, hp]
  change (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖u k‖ ^ 2) +
    (∫ t in (radialWindow s)ᶜ, ‖transform (tapered s u) t‖ ^ 2) ≤ _
  linarith only [hFreq, hTime, hgap]

/-- Both kinds of slots of one stationary placement use the same bound.
The reference approximation can be checked separately on each actual
signed recoil section, with no support condition on that section. -/
theorem registeredClock_taperedRead_of_approximation (A : Family B)
    {b : Radius} {P : Body.Calibration b} {Y : Body.Assignment f P}
    {D : Placement Y A.table} {L : Chart D} (N : Link D L) (j : ℕ) (v : x.H.E)
    (hv : L.positive j v = v) :
    ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ key z,
      let vin := (D.sigma j).P ({key.val} ×ˢ Set.univ) v
      ∀ᵐ g ∂(A.table.atKey key).frame.μ,
        ∃ u : Signs → RecoilSpace x.H,
          (∀ e, ⇑(u e) =ᵐ[volume] fieldContinued (N.source key) vin g e z) ∧
          ∀ σ β : Bool, ∀ᵐ k ∂volume,
            let actual := guardedRecoil key (N.source key) (u (σ, β)) k
            ∀ (ideal profile : ℝ → x.H.E) (shift gap tail : ℝ),
              MemLp ideal 2 volume → PackedClockTailInput key.val ideal profile shift tail →
              (∫ η, ‖actual η - ideal η‖ ^ 2) ≤ gap →
              (∫ η, ‖actual η - unmixedPackedClockRead A N key z g (σ, β) k η (outputs key)‖ ^ 2) ≤
                6 * gap + 4 * tail := by
  obtain ⟨outputs, hout, hread⟩ := ClockStationaryRead.action_read_bound A N j v hv
  refine ⟨outputs, hout, fun key z => ?_⟩
  filter_upwards [hread key z] with g hg
  obtain ⟨u, hrep, hbound⟩ := hg
  refine ⟨u, hrep, fun σ β => ?_⟩
  filter_upwards [hbound σ β, guardedRecoil_memLp key (N.source key) (u (σ, β))] with k hk hu
  dsimp only
  intro ideal profile shift gap tail hI hTail hGap
  have hcost := registeredClock_radialCost_of_approximation key
    (PackedRadialBins.reserve_pos (installedPackingMargin A key)) hu hI hTail hGap
  unfold unmixedPackedClockRead
  exact hk.trans (by linarith only [hcost])

end QG.Scalar.Integration
