import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicImag
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph

/-! The imaginary-part price of the translated cubic quadratic on the
undilated free-energy and number graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private rareReturn_incident_joint_dilation_phase
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {N : ℕ} {c : Constants}

/-- The scaled joint cap at b imposes a free cap at b/L, since the
ordinary number in every sector is nonnegative. -/
theorem newton_cubic_joint_free_cap (S : Sectors H) {h L b : ℝ} (hL : 0 < L) {u : H.E}
    (hu : (S.jointEnergy (L*h) 1).P (Iic b) u = u) :
    (S.fock h).energy.P (Iic (b/L)) u = u := by
  apply S.ext
  intro n
  have hScale (k : Shell n) : (freeTotal (L*h) k).1 = L*(freeTotal h k).1 := by
    simp only [freeTotal_time, Finset.mul_sum, mul_assoc]
  have hj : ∀ᵐ k ∂volume, S.wave n ((S.jointEnergy (L*h) 1).P (Iic b) u) k =
      if L*(freeTotal h k).1 + (n:ℝ) ≤ b then S.wave n u k else 0 := by
    simpa only [Sectors.jointEnergy, shellEnergy_value, mul_one, hScale, mem_Iic] using
      (shellEnergy (L*h) 1).spectral_event S (Iic b) measurableSet_Iic n u
  rw [hu] at hj
  have he : ∀ᵐ k ∂volume, S.wave n ((S.fock h).energy.P (Iic (b/L)) u) k =
      if (freeTotal h k).1 ≤ b/L then S.wave n u k else 0 := by
    let F := S.fock h
    change ∀ᵐ k ∂volume, F.wave n (F.energy.P (Iic (b/L)) u) k =
      if (freeTotal h k).1 ≤ b/L then F.wave n u k else 0
    rw [F.totalEnergy (Iic (b/L)) measurableSet_Iic]
    simpa only [mem_preimage, mem_Iic] using
      F.particles (Prod.fst ⁻¹' Iic (b/L)) (measurable_fst measurableSet_Iic) n u
  filter_upwards [he, hj] with k he hj
  rw [he]
  by_cases hCap : (freeTotal h k).1 ≤ b/L
  · exact ite_eq_left hCap
  · have hOutside : ¬ L*(freeTotal h k).1 + (n:ℝ) ≤ b := by
      intro hInside
      exact hCap ((le_div_iff₀ hL).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [ite_eq_right hCap, hj, ite_eq_right hOutside]

/-- Each bounded nonnegative scaled joint cap is contained in the domain
of the original laboratory free graph of order 253. -/
theorem newton_cubic_scaled_joint_domain (S : Sectors H) (c : Constants) {L b : ℝ}
    (hL : 0 < L) (hb : 0 ≤ b) {u : H.E}
    (hu : (S.jointEnergy (L*c.hbar) 1).P (Iic b) u = u) :
    u ∈ (idealColourEnergyPower S c).domain :=
  (reached_wait_capped_power _ (S.energyScale c.quantum).nonnegative (div_nonneg hb hL.le)
    (by norm_num : (0:ℝ) ≤ 253) (newton_cubic_joint_free_cap S hL hu)).choose_spec.1.1

/-- Dilation transports joint cap projections at their original thresholds. -/
theorem newton_cubic_joint_cap_dilation (S : Sectors H) {h L : ℝ} (hL : 0 < L)
    (b : ℝ) (u : H.E) :
    (S.jointEnergy (L*h) 1).P (Iic b) (S.scaling L u) =
      S.scaling L ((S.jointEnergy h 1).P (Iic b) u) := by
  let A := S.jointEnergy (L*h) 1
  let B := S.jointEnergy h 1
  have hLaw (x : H.E) : A.law (S.scaling L x) = B.law x := by
    let := A.finite (S.scaling L x)
    let := B.finite x
    apply Measure.ext_of_charFun
    funext t
    rw [← waveChar, ← waveChar, ← boundedDiag _ (waveBB t), ← boundedDiag _ (waveBB t)]
    rw [rareReturn_incident_joint_dilation_phase S hL, LinearIsometryEquiv.inner_map_map]
  simpa only [boundedInd _ measurableSet_Iic] using
    transferBounded hLaw (indBB (measurableSet_Iic (a := b))) u

variable (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f)

/-- The laboratory quadratic has uniform additive transfer on the joint
cap and a linear cap price at the scaled first free graph. -/
theorem newton_cubic_quadratic_joint_cap
    (hLr : L ≤ idealColourCutRadius w i) {A : ℝ}
    (hBand : PulseQuadraticBand completedSectors c (newtonCubicQuadratic C w i hL hf)
      (idealColourCutRadius w i) (pulseShellWidth w) A)
    {b : ℝ} (hb : 0 ≤ b) (u : (idealColourEnergyPower completedSectors c).domain)
    (hu : (completedSectors.jointEnergy (L*c.hbar) 1).P (Iic b) u = (u : completedHilbert.E)) :
    let Q := newtonCubicQuadratic C w i hL hf
    let r := idealColourCutRadius w i
    let J := completedSectors.jointEnergy (L*c.hbar) 1
    J.P (Iic (b+(pulseShellWidth w+2))) (Q u) = Q u ∧
      ‖Q u‖ ≤ (3*(A*(pulseShellWidth w+r/L)))*(1+b)*‖(u : completedHilbert.E)‖ := by
  intro Q r J
  have hL₀ := zero_lt_one.trans_le hL
  have hRaw : 0 ≤ 2*w.C₁+6*c.hbar := by linarith [w.energy, c.quantum]
  have hWidth : L*(2*w.C₁/r + c.hbar*(6/r)) ≤ pulseShellWidth w := by
    calc
      _ = (L/r)*(2*w.C₁+6*c.hbar) := by ring
      _ ≤ 1*(2*w.C₁+6*c.hbar) :=
        mul_le_mul_of_nonneg_right ((div_le_one hBand.radius).mpr hLr) hRaw
      _ ≤ _ := by unfold pulseShellWidth; linarith
  constructor
  · have hOut : J.P (Iic (b+L*(2*w.C₁/r+c.hbar*(6/r))+2)) (Q u) = Q u :=
      newton_cubic_quadratic_joint C w i hL hf u hu
    let b₀ := b+L*(2*w.C₁/r+c.hbar*(6/r))+2
    let b₁ := b+(pulseShellWidth w+2)
    have hSub : Iic b₀ ⊆ Iic b₁ := Iic_subset_Iic.mpr (by dsimp [b₀, b₁]; linarith)
    change J.P (Iic b₁) (Q u) = Q u
    calc
      _ = J.P (Iic b₁) (J.P (Iic b₀) (Q u)) := congrArg _ hOut.symm
      _ = J.P (Iic b₀) (Q u) := by
        change (J.P (Iic b₁)*J.P (Iic b₀)) (Q u) = _
        rw [← J.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
      _ = _ := hOut
  · let F := (completedSectors.fock (L*c.hbar)).energy
    have hF : F.P (Iic b) (u : completedHilbert.E) = (u : completedHilbert.E) := by
      simpa only [one_mul, div_one] using
        newton_cubic_joint_free_cap completedSectors (h := L*c.hbar) (L := 1)
          (by norm_num) (by simpa only [one_mul] using hu)
    obtain ⟨z, hz, hzN⟩ := reached_wait_capped_power F
      (completedSectors.energyScale (mul_pos hL₀ c.quantum)).nonnegative hb
      (zero_le_one : (0:ℝ) ≤ 1) hF
    rw [Real.rpow_one] at hzN
    have hPositive : 0 ≤ 3*(A*(pulseShellWidth w+r/L)) := by
      positivity [hBand.nonneg, hBand.radius, zero_lt_one.trans_le hBand.width]
    exact (hBand.first hL₀ u hz).trans
      ((mul_le_mul_of_nonneg_left hzN hPositive).trans_eq (by ring))

/-- The inverse-scaled translated quadratic has the joint order-p
imaginary-part price with a constant uniform in L, the shell, and the cap. -/
theorem newton_cubic_joint_price (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ), L ≤ idealColourCutRadius w i →
      ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      ∀ (v : movingEnergyCore (completedSectors.fock c.hbar).energy)
        {t : ℝ} {y z : completedHilbert.E},
        let J := completedSectors.jointEnergy c.hbar 1
        J.P (Iic t) v.val = v.val →
        Graph (J.power (p:ℝ)) v.val y → Graph (J.power ((p:ℝ)+p)) v.val z →
        |(⟪z,(completedSectors.scaling L).symm
          (newtonCubicQuadratic C w i hL hf (newtonCubicScaled c hL v))⟫_ℂ).im| ≤
          K*(pulseShellCost w i (dilate L (L • f))*(pulseShellWidth w+idealColourCutRadius w i/L))*
            ‖y‖^2 := by
  obtain ⟨K₀,hK₀,bands⟩ := newton_cubic_bands C w
  obtain ⟨M,hM,hImag⟩ := newton_cubic_imaginary_bound p hp (pulseShellWidth w+2)
    (by linarith [pulseShellWidth_one w])
  refine ⟨3*M*K₀, by positivity, ?_⟩
  intro L hL i hLr f hf hfW v t y z J hv hy hz
  have hL₀ := zero_lt_one.trans_le hL
  let S := completedSectors
  let U := S.scaling L
  let A := S.jointEnergy (L*c.hbar) 1
  let D := (idealColourEnergyPower S c).domain
  let u := newtonCubicScaled c hL v
  let Q := newtonCubicQuadratic C w i hL hf
  let cost := pulseShellCost w i (dilate L (L • f))
  let r := idealColourCutRadius w i
  obtain ⟨hX,hW,_⟩ := newton_cubic_scale S c hL hf hfW
  have hBand : PulseQuadraticBand S c Q r (pulseShellWidth w) (K₀*cost) := by
    unfold Q
    rw [newton_cubic_quadratic_eq C w i hL hf hW]
    exact (bands i).2.2.2 hX hW
  let price := 3*(K₀*cost*(pulseShellWidth w+r/L))
  have hPrice : 0 ≤ price := by
    unfold price
    exact mul_nonneg (by norm_num) (mul_nonneg hBand.nonneg
      (add_nonneg (zero_le_one.trans hBand.width) (div_nonneg hBand.radius.le hL₀.le)))
  have hA := S.joint_nonnegative (mul_pos hL₀ c.quantum) zero_le_one
  have hu : A.P (Iic t) (u : completedHilbert.E) = (u : completedHilbert.E) := by
    change A.P (Iic t) (U v.val) = U v.val
    exact (newton_cubic_joint_cap_dilation S hL₀ t _).trans (congrArg U hv)
  have hy' : Graph (A.power (p:ℝ)) (u : completedHilbert.E) (U y) :=
    (rareReturn_incident_joint_dilation S hL₀ p _ _).mpr hy
  have hz' : Graph (A.power ((p:ℝ)+p)) (u : completedHilbert.E) (U z) := by
    rw [← Nat.cast_add]
    exact (rareReturn_incident_joint_dilation S hL₀ (p+p) v.val z).mpr
      (by simpa only [Nat.cast_add] using hz)
  have hBound := hImag A hA D Q hBand.symmetric price hPrice
    (fun _ hb _ hx => newton_cubic_scaled_joint_domain S c hL₀ hb hx)
    (fun _ hb x hx => newton_cubic_quadratic_joint_cap C w i hL hf hLr hBand hb x hx)
    t u hu (U y) (U z) hy' hz'
  change |(⟪z,U.symm (Q u)⟫_ℂ).im| ≤ (3*M*K₀)*(cost*(pulseShellWidth w+r/L))*‖y‖^2
  have hInner : ⟪z,U.symm (Q u)⟫_ℂ = ⟪U z,Q u⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (U.inner_map_map z (U.symm (Q u))).symm
  rw [hInner]
  simpa only [LinearIsometryEquiv.norm_map, price, mul_assoc, mul_left_comm, mul_comm] using hBound

end QG.Scalar.Fields
