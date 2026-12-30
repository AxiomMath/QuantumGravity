import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedHamilton
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Phase" => Space3 × Space3

set_option maxHeartbeats 900000 in
theorem flight_frame_wide {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) {H : Harmonics} {C : ℝ}
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1}) :
    ∃ d > (0:ℝ), ∃ T : ℕ → ℝ, (∀ j, 0 ≤ T j) ∧
    ∀ {β : Param} {t : ℝ} {y p : Space3}, β ∈ K → t ∈ Icc 0 J.T →
    ‖y‖ ∈ Icc J.lo J.hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∃ F : Phase → ℂ,
      (∀ w ∈ ball (0:Phase) d, F w =
        (ScalarModel.Stations.coneFrequency (B.D β).g t (y+w.1) (p+w.2) : ℂ)) ∧
      ∀ {l c' : ℝ}, 1 ≤ l → ∀ m U, (∀ j, 0 ≤ U j) →
        PilotGrazingSymbolBounds l c' 0 0 m (T+U) F := by
  let R (a : PilotRayState) : Param × Param := (a.1,a.2.1,‖a.2.2.1‖)
  let W := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let P := (fun a : PilotRayState => ‖a.2.2.2‖) ⁻¹' Ioi (0 : ℝ)
  let U := R ⁻¹' W ∩ P
  have hW : IsOpen W :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  have hR : Continuous R := by unfold R; fun_prop
  have hP : IsOpen P := isOpen_Ioi.preimage (by fun_prop)
  have hU : IsOpen U := (hW.preimage hR).inter hP
  let f (a : PilotRayState) := ScalarModel.Stations.coneFrequency (B.D a.1).g a.2.1 a.2.2.1 a.2.2.2
  have hf : ContDiffOn ℝ ∞ f U := by
    have hPos : ContDiffOn ℝ ∞ (fun a : PilotRayState => a.2.2.1) U := by fun_prop
    have hMom : ContDiffOn ℝ ∞ (fun a : PilotRayState => a.2.2.2) U := by fun_prop
    have hy (a : PilotRayState) (ha : a ∈ U) : a.2.2.1 ≠ 0 :=
      norm_pos_iff.mp ha.1.2.2
    have hp (a : PilotRayState) (ha : a ∈ U) : a.2.2.2 ≠ 0 :=
      norm_pos_iff.mp ha.2
    have hRad := hPos.norm ℝ hy
    have hFreq := hMom.norm ℝ hp
    have hR' : ContDiffOn ℝ ∞ R U := contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hRad)
    have hUnit := (hRad.inv (fun a ha => norm_ne_zero_iff.mpr (hy a ha))).smul hPos
    obtain ⟨hv,hShift⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
    have hMap : MapsTo R U W := fun _ ha => ha.1
    apply (((hv.comp hR' hMap).mul hFreq).sub
      ((hShift.comp hR' hMap).mul (hUnit.inner ℝ hMom))).congr
    intro a ha
    have hRegion : (a.2.1,‖a.2.2.1‖) ∈ (B.A a.1).region := by
      rw [B.pilot_region]
      exact ⟨ha.1.2.1, mem_univ _⟩
    exact pilotGrazing_coneFrequency_of_ADM ((B.A a.1).ψ_pos _ hRegion)
      ((B.A a.1).lapse_pos _ hRegion) ((B.A a.1).metric _ _ hRegion ha.1.2.2)
  have hAnnulus (lo hi : ℝ) : IsCompact {w : Space3 | ‖w‖ ∈ Icc lo hi} := by
    have hEq : {w : Space3 | ‖w‖ ∈ Icc lo hi} =
        closedBall (0 : Space3) hi ∩ {w : Space3 | lo ≤ ‖w‖} := by
      ext w
      simp only [mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_closedBall_zero_iff, and_comm]
    rw [hEq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let Q : Set PilotRayState :=
    K ×ˢ Icc 0 J.T ×ˢ {y : Space3 | ‖y‖ ∈ Icc J.lo J.hi} ×ˢ
      {p : Space3 | ‖p‖ ∈ Icc (1/2:ℝ) 2}
  have hQ : IsCompact Q :=
    hK.prod (isCompact_Icc.prod ((hAnnulus _ _).prod (hAnnulus _ _)))
  have hTime : J.T < τ := (J.cap.trans_le (min_le_right _ _)).trans (half_lt_self hτ)
  have hQU : Q ⊆ U := by
    rintro ⟨θ,t,y,p⟩ ⟨hθ,ht,hy,hp⟩
    exact ⟨⟨hIn hθ, ⟨(neg_neg_of_pos hτ).trans_le ht.1, ht.2.trans_lt hTime⟩,
      J.posRadius.trans_le hy.1⟩, (by norm_num : (0 : ℝ) < 1/2).trans_le hp.1⟩
  obtain ⟨S, _, hQS, _, d, hd, F, T, hT, hEq, hSmooth, _, hBound⟩ :=
    pilotGrazingConeCut hQ hU hQU hf
  refine ⟨d, hd, T, hT, ?_⟩
  intro β t y p hβ ht hy hp₀ hp₁
  let a : PilotRayState := (β,t,y,p)
  have ha : a ∈ Q := ⟨hβ, ht, hy, hp₀, hp₁⟩
  refine ⟨F a, hEq a (hQS ha), ?_⟩
  intro l c' hl m U' hU'
  refine ⟨hSmooth a, ?_, ?_⟩
  · intro j w _
    exact (hBound a j w).trans (le_add_of_nonneg_right (hU' j))
  · intro j w _
    change ‖iteratedFDeriv ℝ j (F a) w‖ ≤ l^(m j) * (T j+U' j) * (1+‖w‖)^1
    rw [pow_one]
    have hNonneg : 0 ≤ T j + U' j := add_nonneg (hT j) (hU' j)
    have hL : 1 ≤ l^(m j) := one_le_pow₀ hl
    calc
      _ ≤ T j + U' j := (hBound a j w).trans (le_add_of_nonneg_right (hU' j))
      _ ≤ l^(m j) * (T j + U' j) := le_mul_of_one_le_left hNonneg hL
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hL) hNonneg) (by simp)

end QG.Scalar.Fields
