import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeSurfacePrice
import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintTraceFlow
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

/-! Prices of the literal radius equation and area mass from the installed radial state. -/

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio OuterSixSphereDifferential
open private scheduledTube_compact_outer_price scheduledTube_comp_jet_le scheduledTube_prod_jet_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeSurfacePrice
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

set_option maxHeartbeats 1300000

private theorem scheduledTube_ADM_lift_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set X} (hI : IsOpen I) {a : X → ℝ} {n m : ℕ} (ha : ContDiffOn ℝ n a I)
    (hm : m ≤ n) (z : X × ℝ) (hz : z.1 ∈ I) :
    ‖iteratedFDeriv ℝ m (fun p : X × ℝ => a p.1) z‖ ≤ ‖iteratedFDeriv ℝ m a z.1‖ := by
  let T := ContinuousLinearMap.fst ℝ X ℝ
  have hU : IsOpen (T ⁻¹' I) := hI.preimage T.continuous
  have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  change ‖iteratedFDeriv ℝ m (a ∘ T) z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen m hU hz,
    T.iteratedFDerivWithin_comp_right ha hI.uniqueDiffOn hU.uniqueDiffOn hz (by exact_mod_cast hm),
    iteratedFDerivWithin_of_isOpen m hI (show T z ∈ I from hz)]
  have hProd : (∏ _ : Fin m, ‖T‖) ≤ 1 := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      pow_le_one₀ (norm_nonneg T) hT
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hProd)

/-- The compact outer price works at every prescribed order (n) once a
value cap for the evaluated radius, ADM mass and installed radial state
has been chosen. The compact set uses the physical lower bound `1 ≤ ψ`. -/
theorem regularHeatScheduledTube_surface_of_installed_state (n : ℕ) (M : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      {I : Set (Coeff S)} (_hI : IsOpen I),
      (∀ p ∈ I, regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧
        ScalarOnly (toEnergy units (datum S p)) ∧ radialScalar (datum S p)) →
      let u := radialConstraintState (datum S) (S.solve ∘ datum S) (conformalTrace S)
      let O := I ×ˢ Ioi (0 : ℝ)
      ContDiffOn ℝ n u O → ContDiffOn ℝ n (adm S) I →
      ContDiffOn ℝ n (equation (conformalTrace S)) O ∧ ContDiffOn ℝ n (area S) O ∧
      ∀ z ∈ O, max ‖z.2‖ (max ‖adm S z.1‖ ‖u z‖) ≤ M → ∀ {B : ℝ}, 1 ≤ B →
        (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m u z‖ ≤ B ^ m) →
        (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m (adm S) z.1‖ ≤ B ^ m) →
        (∀ m ≤ n, ‖iteratedFDeriv ℝ m (equation (conformalTrace S)) z‖ ≤ (m ! : ℝ) * C * B ^ m) ∧
        (∀ m ≤ n, ‖iteratedFDeriv ℝ m (area S) z‖ ≤ (m ! : ℝ) * C * B ^ m) := by
  let V := ℝ × ℝ × ℝ × ℝ × ℝ
  let E (p : V) := p.1 * p.2.2.1 ^ 2 - 6 * p.2.1
  let H (p : V) :=
    let r := p.1
    let ψ := p.2.2.1
    let ψ' := p.2.2.2.1
    let b := p.2.2.2.2
    let R := r * ψ ^ 2
    let D := ψ ^ 2 + 2 * r * ψ * ψ'
    R / 2 * (1 - (D / ψ ^ 2) ^ 2 + (R * (units.gamma * b / ψ ^ 2) / ψ ^ 4) ^ 2)
  let U : Set V := {p | 0 < p.2.2.1}
  let K : Set V := closedBall 0 M ∩ {p | 1 ≤ p.2.2.1}
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_snd.snd.fst
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Ici.preimage continuous_snd.snd.fst)
  have hKU : K ⊆ U := fun p hp => show 0 < p.2.2.1 from zero_lt_one.trans_le hp.2
  have hE : ContDiff ℝ n E :=
    (contDiff_fst.mul (contDiff_snd.snd.fst.pow 2)).sub (contDiff_const.mul contDiff_snd.fst)
  have hH : ContDiffOn ℝ n H U := by
    have hψ : ContDiff ℝ n (fun p : V => p.2.2.1) := contDiff_snd.snd.fst
    have hR : ContDiff ℝ n (fun p : V => p.1 * p.2.2.1 ^ 2) := contDiff_fst.mul (hψ.pow 2)
    have hD : ContDiff ℝ n (fun p : V => p.2.2.1 ^ 2 + 2 * p.1 * p.2.2.1 * p.2.2.2.1) :=
      (hψ.pow 2).add (((contDiff_const.mul contDiff_fst).mul hψ).mul contDiff_snd.snd.snd.fst)
    have hInv (m : ℕ) (p : V) (hp : p ∈ U) : p.2.2.1 ^ m ≠ 0 :=
      pow_ne_zero _ (show 0 < p.2.2.1 from hp).ne'
    have hCurv := ((contDiff_const (c := units.gamma)).mul
      (contDiff_snd.snd.snd.snd : ContDiff ℝ n (fun p : V => p.2.2.2.2))).contDiffOn.div
        (hψ.pow 2).contDiffOn (hInv 2)
    exact (hR.contDiffOn.div_const 2).mul
      ((contDiffOn_const.sub ((hD.contDiffOn.div (hψ.pow 2).contDiffOn (hInv 2)).pow 2)).add
        (((hR.contDiffOn.mul hCurv).div (hψ.pow 4).contDiffOn (hInv 4)).pow 2))
  obtain ⟨CE, hCE, hEBound⟩ :=
    scheduledTube_compact_outer_price isOpen_univ hK (subset_univ _) hE.contDiffOn
  obtain ⟨CH, _, hHBound⟩ := scheduledTube_compact_outer_price hU hK hKU hH
  let C := max CE CH
  refine ⟨C, hCE.trans (le_max_left _ _), ?_⟩
  intro s j S I hI hSolve u O hu hAdm
  let a (p : Coeff S × ℝ) := adm S p.1
  let w (p : Coeff S × ℝ) : V := (p.2, a p, u p)
  have hO : IsOpen O := hI.prod isOpen_Ioi
  have ha : ContDiffOn ℝ n a O := hAdm.comp contDiffOn_fst fun _ hp => hp.1
  have hw : ContDiffOn ℝ n w O := contDiffOn_snd.prodMk (ha.prodMk hu)
  have hFloor (p : Coeff S × ℝ) (hp : p ∈ O) : 1 ≤ (u p).1 := by
    have h := regularSolve_conformal_ge_one (hSolve p.1 hp.1).1 (radialPoint p.2)
    change 1 ≤ conformalTrace S p.1 ‖radialPoint p.2‖ at h
    change 1 ≤ conformalTrace S p.1 p.2
    simpa only [norm_radialPoint_of_pos hp.2] using h
  have hMap : MapsTo w O U := fun p hp => zero_lt_one.trans_le (hFloor p hp)
  have hAreaEq (p : Coeff S × ℝ) (hp : p ∈ O) : (H ∘ w) p = area S p := by
    obtain ⟨hs, hSc, hRad⟩ := hSolve p.1 hp.1
    obtain ⟨hψ, _, _, hCurv⟩ := regularSolve_positive_radius_ode hs hSc hRad hp.2
    have hRadius : deriv (areaRadius (conformalTrace S p.1)) p.2 =
        (u p).1 ^ 2 + 2 * p.2 * (u p).1 * (u p).2.1 := by
      change deriv (id * conformalTrace S p.1 ^ 2) p.2 = _
      rw [((hasDerivAt_id p.2).mul (hψ.pow 2)).deriv]
      dsimp [u, radialConstraintState]
      ring
    unfold area areaMass
    rw [hRadius, hCurv]
    rfl
  refine ⟨hE.comp_contDiffOn hw, (hH.comp hw hMap).congr (fun p hp => (hAreaEq p hp).symm), ?_⟩
  intro z hz hValue B hB huJet hAdmJet
  have hwK : w z ∈ K := ⟨mem_closedBall_zero_iff.mpr hValue, hFloor z hz⟩
  have hJet (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : ‖iteratedFDeriv ℝ m w z‖ ≤ B ^ m := by
    have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hmn
    have hA := (scheduledTube_ADM_lift_jet hI hAdm hmn z hz.1).trans (hAdmJet m hm hmn)
    have hR : ‖iteratedFDeriv ℝ m (fun p : Coeff S × ℝ => p.2) z‖ ≤ 1 := by
      let T := ContinuousLinearMap.snd ℝ (Coeff S) ℝ
      change ‖iteratedFDeriv ℝ m T z‖ ≤ 1
      obtain _ | _ | m := m
      · omega
      · rw [norm_iteratedFDeriv_one, T.fderiv]
        exact ContinuousLinearMap.norm_snd_le _ _ _
      · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ T = fun _ => T from funext fun _ => T.fderiv,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _]
        simp
    have hAt := ha.contDiffAt (hO.mem_nhds hz)
    have huAt := hu.contDiffAt (hO.mem_nhds hz)
    exact scheduledTube_prod_jet_le contDiffAt_snd ((hAt.of_le hmN).prodMk (huAt.of_le hmN))
      (hR.trans (one_le_pow₀ hB))
      (scheduledTube_prod_jet_le (hAt.of_le hmN) (huAt.of_le hmN) hA (huJet m hm hmn))
  constructor
  · intro m hm
    change ‖iteratedFDeriv ℝ m (E ∘ w) z‖ ≤ _
    have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
    exact scheduledTube_comp_jet_le hO isOpen_univ (hE.of_le hmN).contDiffOn (hw.of_le hmN)
      (fun _ _ => mem_univ _) hz
      (fun i hi => (hEBound i (hi.trans hm) _ hwK).trans (le_max_left _ _))
      (fun i hi hi' => hJet i hi (hi'.trans hm))
  · intro m hm
    have hEv : (H ∘ w) =ᶠ[𝓝 z] area S := by
      filter_upwards [hO.mem_nhds hz] with p hp using hAreaEq p hp
    rw [← (hEv.iteratedFDeriv ℝ m).eq_of_nhds]
    have hmN : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
    exact scheduledTube_comp_jet_le hO hU (hH.of_le hmN) (hw.of_le hmN) hMap hz
      (fun i hi => (hHBound i (hi.trans hm) _ hwK).trans (le_max_right _ _))
      (fun i hi hi' => hJet i hi (hi'.trans hm))

end QG.Scalar.Fields
