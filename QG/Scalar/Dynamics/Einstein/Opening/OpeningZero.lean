import QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Dynamics.Einstein.Opening.RelativePlane
import QG.Scalar.Dynamics.Einstein.Opening.UnitWeights

/-! The absolute opening RMS uniformly near zero on a finite label plane. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Witness Boson Fields Recognition QG.Approximation QG.Geometry QG.Spectral QG.Scalar.Integration
open private opening_strength_normalize from QG.Scalar.Dynamics.Einstein.Opening.RelativePlane
open private newtonOpening_displacement from QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem opening_weight_le_sqrt (c : Constants) {n : ℕ} (z : Fin n → Label) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ a ∈ Submodule.span ℝ (range z),
      normAmp (weightAmp (labelWeight j) (amplitude c.hbar a)) ≤ K * Real.sqrt (freeEnergy a) := by
  obtain ⟨K, hK, hWeight⟩ := opening_unit_weights c z j
  refine ⟨K, hK, fun a ha => ?_⟩
  by_cases ha₀ : a = 0
  · subst a
    have hZero : weightAmp (labelWeight j) (0 : Amp) = 0 := by
      funext k
      simp only [weightAmp, Pi.zero_apply, smul_zero]
    rw [amplitude_zero_label, hZero, normAmp_zero]
    positivity
  · obtain ⟨u, hu, hUnit, haEq, hPos⟩ := opening_strength_normalize z ha ha₀
    conv_lhs => rw [haEq]
    exact hWeight u hu hUnit _ hPos

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- On the selected slab, small free energy gives arbitrarily small
absolute RMS after division by the launch length, uniformly on the plane. -/
theorem opening_zero_rms (orders : QG.Scalar.Integration.RegisteredCutOrders X₀) :
    ∀ {n : ℕ} (z : Fin n → Label), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ᶠ L : ℝ in atTop, ∀ a ∈ Submodule.span ℝ (range z), smallData D.s a →
        freeEnergy a ≤ δ →
        rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * ε) := by
  intro n z ε hε
  let A := lateShear c
  let S := completedSectors
  let B := whiteBasis
  have hθ : (X₀).θ.boundary = A.boundary S B := rfl
  have hF : (X₀).F = S.fock c.hbar := rfl
  have ho : (X₀).o = S.vac :=
    (show (X₀).o = (X₀).F.o from (X₀).Q.vacuum).trans (by rw [hF]; rfl)
  have hAssigned : Assigned X₀ (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have hJ : (X₀).J S.vac = (X₀).o := ho ▸ fieldMap_preserves_vacuum hAssigned
  obtain ⟨K₂, hK₂, hWeight₂⟩ := opening_weight_le_sqrt c z 2
  obtain ⟨K₄, hK₄, hWeight₄⟩ := opening_weight_le_sqrt c z 4
  obtain ⟨N, hN, hWeight₆⟩ := opening_weight_le_sqrt c z 6
  obtain ⟨D₂, hD₂, hCenter⟩ := newtonFittedCenter_weighted A 2
  let H := K₂ + D₂*K₄^2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  obtain ⟨Q, hQ, hQuadratic⟩ := RegisteredQuiet.quadratic_power A S B hN 1
  obtain ⟨K, hK, hDisplacement⟩ := newtonOpening_displacement c S
  obtain ⟨M, hM, hForward⟩ := orders.forward 1 zero_le_one
  let e := ε / (12*(1+M))
  have he : 0 < e := by dsimp only [e]; positivity
  let δ := min 1 (min (ε/6) (e/(1+c.hbar*H^2)))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity [c.quantum]))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδE : δ ≤ ε/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hδH : δ ≤ e/(1+c.hbar*H^2) := (min_le_right _ _).trans (min_le_right _ _)
  let C := (1+K*H)*Q
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLog : ∀ᶠ L : ℝ in atTop, RegisteredQuiet.scaleCost L^18 ≤ (e/C)*L := by
    simpa only [mul_one, Real.rpow_one] using
      scaleCost_pow_eventually_le one_pos one_pos (div_pos he hC) 18
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2/e),
    eventually_ge_atTop (1/(ε/4)), hLog] with L hL hSmall hShift hLog
  intro a ha haSmall haEnergy
  have hL₀ := zero_lt_one.trans_le hL
  let b := Real.sqrt (freeEnergy a)
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hbSq : b^2 = freeEnergy a := Real.sq_sqrt (freeEnergy_nonneg a)
  have hb₁ : b ≤ 1 := by
    exact (sq_le_sq₀ hb₀ zero_le_one).mp
      (by rw [hbSq, one_pow]; exact haEnergy.trans hδ₁)
  let f := amplitude c.hbar a
  have hf : Amplitude f := amplitude_valid c.quantum a
  have hw (j : ℕ) : Amplitude (weightAmp (labelWeight j) f) :=
    weighted_amplitude_valid j c.quantum a
  have hfN : normAmp (weightAmp (labelWeight 6) f) ≤ N :=
    (hWeight₆ a ha).trans (mul_le_of_le_one_right hN hb₁)
  let g := responseLargeKickCenterLabel A hL₀ f
  let P := responseLargeKickQuadratic A hL₀ f
  let w := P.action S B (-1/c.hbar) S.vac
  have hw₁ : ‖w‖ = 1 := by simp only [w, LinearIsometryEquiv.norm_map, S.vac_norm]
  obtain ⟨hg, ζ, hζ, hFactor⟩ := response_large_first_kick_displaced_center W A S B hθ hL₀ hf
  obtain ⟨hgW, hgN⟩ := hCenter hL₀ hf (hw 2) (hw 4)
  have hCenterNorm : normAmp (weightAmp (labelWeight 2) g) ≤ H*b := by
    calc
      _ ≤ normAmp (weightAmp (labelWeight 2) f) +
          D₂ * normAmp (weightAmp (labelWeight 4) f)^2 := hgN
      _ ≤ K₂*b + D₂*(K₄*b)^2 := add_le_add (hWeight₂ a ha)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hWeight₄ a ha) 2) hD₂)
      _ = K₂*b + (D₂*K₄^2)*b^2 := by ring
      _ ≤ K₂*b + (D₂*K₄^2)*b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hb₁ hb₀) (by positivity))
      _ = H*b := by dsimp only [H]; ring
  have hVac := relativeEntry_vacuum_joint_graph S c.hbar 1
  obtain ⟨r, hr, hrN⟩ := hQuadratic hL₀ hf hw hfN (by simpa only [Nat.cast_one] using hVac)
  rw [Nat.cast_one] at hr
  change Graph ((S.jointEnergy c.hbar 1).power 1) w r at hr
  have hrN' : ‖r‖ ≤ Q * RegisteredQuiet.scaleCost L^18 := by
    simpa only [S.vac_norm, mul_one] using hrN
  obtain ⟨y, hy, hyN⟩ := (JointOrders.marginals c.quantum zero_le_one hr).2
  let U := S.scaling L (S.displacement (L • g) w)
  obtain ⟨t, ht, htN⟩ := hDisplacement hL hg hgW (mul_nonneg hH hb₀) hCenterNorm hw₁ hy
  change Graph ((S.fock c.hbar).energy.power 1) U t at ht
  let v := launch W a L
  have hLaunch : v = (X₀).J (ζ • U) := by
    have hSeed : (X₀).J (S.scaling L S.vac) = (X₀).o :=
      (congrArg (X₀).J (S.scaling_vac hL₀)).trans hJ
    have h := hFactor S.vac
    change (X₀).J.symm ((D.field F p o).W (dilate L (L • f))
      ((X₀).J (S.scaling L S.vac))) = ζ • U at h
    rw [hSeed] at h
    have hPhase := (X₀).J.symm_apply_eq.mp h
    have hDilation : L • dilate L f = dilate L (L • f) := (dilate_smul_amp L L f).symm
    exact (congrArg (fun k => (D.field F p o).W k (X₀).o) hDilation).trans hPhase
  have hCut : Graph ((X₀).F.energy.power 1) (ζ • U) (ζ • t) := by
    change Graph ((S.fock c.hbar).energy.power 1) (ζ • U) (ζ • t)
    exact graphMem.mpr (((S.fock c.hbar).energy.power 1).graph.smul_mem ζ (graphMem.mp ht))
  obtain ⟨s, hs, hsN⟩ := hForward _ _ hCut
  have hQuad : c.hbar*(H*b)^2 ≤ e := calc
    _ = (c.hbar*H^2)*b^2 := by ring
    _ ≤ (c.hbar*H^2)*δ := mul_le_mul_of_nonneg_left (hbSq.trans_le haEnergy) (by positivity [c.quantum])
    _ ≤ δ*(1+c.hbar*H^2) := by rw [mul_add, mul_one, mul_comm (c.hbar*H^2) δ]; linarith only [hδ]
    _ ≤ e := (le_div_iff₀ (by positivity [c.quantum])).mp hδH
  have hMiddle : (1+K*H)*(Q*RegisteredQuiet.scaleCost L^18) ≤ L*e := by
    rw [← mul_assoc]
    change C * RegisteredQuiet.scaleCost L^18 ≤ _
    calc
      _ ≤ C * (e/C*L) := mul_le_mul_of_nonneg_left hLog hC.le
      _ = L*e := by field_simp
  have hPrice : ‖t‖ ≤ 3*(L*e) := by
    calc
      _ ≤ 2 + (1+K*(H*b))*‖y‖ + L*c.hbar*(H*b)^2 := htN
      _ ≤ L*e + (1+K*H)*(Q*RegisteredQuiet.scaleCost L^18) + L*e := by
        refine add_le_add (add_le_add ((div_le_iff₀ he).mp hSmall) ?_) ?_
        · gcongr
          · exact mul_le_of_le_one_right hH hb₁
          · exact hyN.trans hrN'
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hQuad hL₀.le
      _ ≤ _ := by linarith only [hMiddle]
  have hsN' : ‖s‖ ≤ L*(ε/4) := by
    have hPhase : ‖ζ • t‖ = ‖t‖ := by rw [norm_smul, hζ, one_mul]
    calc
      _ ≤ M * ‖ζ • t‖ := hsN
      _ ≤ M * (3*(L*e)) := by rw [hPhase]; exact mul_le_mul_of_nonneg_left hPrice hM
      _ ≤ (1+M) * (3*(L*e)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L*(ε/4) := by dsimp only [e]; field_simp; ring
  have hGraph : Graph ((X₀).D.energy.power 1) v s := hLaunch.symm ▸ hs
  have hv : ‖v‖ = 1 := by
    change ‖(D.field F p o).W (L • dilate L f) (X₀).o‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm (X₀).D
  let q := (X₀).Q.cutoff.chart.energy a
  have hChart : |q| ≤ ε/4 := by
    obtain ⟨_, _, hBall, hRel⟩ := D.entrance a haSmall
    have hAgree : (E).E (energyData c a) = q := (E).agrees a haSmall hBall
    change |(E).E (energyData c a) - freeEnergy a| ≤ (1/2 : ℝ) * freeEnergy a at hRel
    rw [hAgree] at hRel
    have h := abs_add_le (q-freeEnergy a) (freeEnergy a)
    rw [sub_add_cancel, abs_of_nonneg (freeEnergy_nonneg a)] at h
    linarith only [h, hRel, haEnergy.trans hδE]
  let s₀ := s - v
  have hs₀ : Graph (X₀).D.energy.operator v s₀ := (powerOne _ _ _).mp (by
    dsimp only [s₀]
    simpa only [sub_add_cancel] using hGraph)
  have hAlpha : ‖(L*q) • v‖ = L*|q| := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hL₀]
  refine ⟨s₀, hs₀, ?_⟩
  calc
    ‖s₀ - (L*q) • v‖ ≤ ‖s‖ + 1 + L*|q| := by
      refine (norm_sub_le _ _).trans ?_
      rw [hAlpha]
      exact add_le_add ((norm_sub_le s v).trans_eq (by rw [hv])) le_rfl
    _ < L*ε := by
      have h1 := (div_le_iff₀ (show 0 < ε/4 by positivity)).mp hShift
      have hq := mul_le_mul_of_nonneg_left hChart hL₀.le
      linarith only [hsN', h1, hq, mul_pos hL₀ hε]

end QG.Scalar.Dynamics.Einstein
