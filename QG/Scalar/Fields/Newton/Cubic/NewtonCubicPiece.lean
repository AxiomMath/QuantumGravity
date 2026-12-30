import QG.Scalar.Fields.Newton.Cubic.NewtonCubicDrift
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicGain
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLeft
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicOrdered
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicSecondForm
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! A single active term of the global Newton row with the actual
ordered profiles, signed velocity and imaginary power estimate. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newton_lower_label)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N}

/-- The two-sided physical expansion at the same centre and meeting.
The leading scalar is real. The next term is the Stone column of the
scaled drift, and the order-zero term has the summable paired price. -/
theorem newton_cubic_piece (hw : Scheduled W j₀ w)
    {V : ℝ → ℕ → Op completedHilbert} (hV : NewtonColourWindows C (ramp c) (profile c) w V)
    {b A D δ : ℝ} (hb : 0 < b) (hA : 0 < A) (hD : 0 < D) (hδ : 0 < δ)
    {m : ℕ} (hm : 160 ≤ m) :
    ∃ B ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {d}, b*L ≤ d → d ≤ A*L →
    ∀ {z i}, newtonProfileRegion w z L i → w.J i ≤ L^(1/256:ℝ) →
    ∀ {M}, NewtonColourMask c M →
    ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight (m+m+1)) f) ≤ D →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let E := (S.fock c.hbar).energy
      let I := newtonJointToFree S c
      let U := (S.displacement (L • f)).trans (S.scaling L)
      let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
      let p := ((m+m:ℕ):ℝ)
      let Z := L^(1/32:ℝ)
      let ψ := newtonColourAffineFactor δ (w.J i)
      let t := (w.J i)^32/r (w.d+i)
      ∀ (j : ℕ) (H : NewtonProfileInsertion S c L (r j) t f),
        let x := newtonProfileCentre c L (r j) t f
        let F := newtonCubicProfile ψ x L H.additive H.linear
        let G := newtonCubicJet ψ x L H.additive H.linear
        (∀ v, ‖M (U v.val) - U (F v).val‖ ≤ 5*(L^8)⁻¹*‖movingCorePower E 46 v‖) →
        (∀ k ≤ m+52, movingCoreBound F k (k+44) (L^(1/64:ℝ))) →
        (∀ k ≤ m+52, movingCoreBound (F-G) k (k+44) (L^(-3+1/64:ℝ))) →
        ∀ (v : movingEnergyCore J) {y}, J.P (Iic (L^(1/8:ℝ))) v.val = v.val →
          Graph (J.power p) v.val y → ‖y‖ ≤ L^(1/4:ℝ) →
          let g := newtonCubicDrift C w δ j i hL hf
          ∃ (a : ℝ) (u : completedHilbert.E) (q e : movingEnergyCore J),
            |a| ≤ L^2*Z ∧ ‖movingCorePower J m q‖ ≤ 6*Z^3*‖y‖ ∧
            ‖movingCorePower J m e‖ ≤ (100*Z^3/L)*‖y‖ ∧
            (∀ y', Graph (J.power (p+p)) v.val y' →
              |(⟪y',q.val⟫_ℂ).im| ≤ B*(newtonCubicCost w i L f +
                (L/idealColourCutRadius w i)*(w.J i)^4)*‖y‖^2) ∧
            (Amplitude g ∧ ∃ (Y : Spectrum completedHilbert) (z' : completedHilbert.E),
              Stone Y (fun r => S.displacement (r • g)) ∧
              Graph Y.operator v.val z' ∧ u = -c.hbar • z') ∧
            ‖X (M (w.datedShell S (V (2*d)) i (U (F (I v)).val)) -
              U (a • v.val + u + q.val + e.val))‖ ≤ 5*(L^3)⁻¹ := by
  obtain ⟨K,hK,normal⟩ := newton_cubic_normal C w (m+m) (m+52) (by omega) hD
  obtain ⟨B,hB,form⟩ := newton_cubic_second_form c (m+m) hδ hK hD
  refine ⟨B,hB,?_⟩
  filter_upwards [newton_cubic_left hw hV hb hA,
    newton_cubic_profile_bounds c hδ hD (m+52),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).eventually_ge_atTop K,
    eventually_ge_atTop (4*K)]
    with L left lift big large hL d hlo hhi z i hi hStage M hM f hf hfW hNorm
      S J E I U X p Z ψ t j H x F G mask hF hG v y hv hy hY g
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have hL₀ := zero_lt_one.trans_le hL
  have hZ : 1 ≤ Z := hK.trans big
  have hZL : Z ≤ L := (Real.rpow_le_rpow_of_exponent_le hL
    (by norm_num : (1/32:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hLabel (k : ℕ) (hk : k ≤ m+m+1) : normAmp (weightAmp (labelWeight k) f) ≤ D :=
    (newton_lower_label hk hf (hfW _)).2.trans hNorm
  have hPower (k : ℕ) (hk : k ≤ m+m) : ‖movingCorePower J k v‖ ≤ ‖y‖ := by
    obtain ⟨u,hu,hN⟩ := powerMono hJ (show (k:ℝ) ≤ p by unfold p; exact_mod_cast hk) hy
    rw [graphUnique (movingCorePower_graph J k v) hu]
    exact hN
  have hStage₂ := (show (2:ℝ) ≤ 3 by norm_num).trans (w.stage i).1
  obtain ⟨V₀,W₀,intertwine,hLin,hReal,prices⟩ :=
    lift hStage₂ hStage hf hfW (hLabel _ (by omega)) H x hF hG
  let P := newtonCubicProfile ψ x L V₀ W₀
  let α := newtonCubicScalar C w i L f / L^2
  let β := L/idealColourCutRadius w i
  let l := Complex.I • weightAmp (newtonChargeWeight c L (r j) t) f
  have hβ : 0 ≤ β := div_nonneg hL₀.le (zero_le_one.trans (idealColourCut_radius_one w i))
  have hβ₁ : β ≤ 1 := (div_le_one (zero_lt_one.trans_le (idealColourCut_radius_one w i))).mpr
    (newton_cubic_radius w hL₀ hi)
  have ht : |L*t| ≤ 1 := by
    have hr : 0 < r (w.d+i) := by unfold r; positivity
    unfold t
    rw [abs_of_nonneg (by positivity : 0 ≤ L*((w.J i)^32 / r (w.d+i))),← mul_div_assoc]
    exact (div_le_one hr).mpr hi.2.1
  obtain ⟨hl,hwl⟩ := newton_cubic_charge_label (c := c) (B := r j) ht hf hfW
  obtain ⟨hα,hg,wg,hgN,Y,R,Q,T,hStone,hR,coeff,imag,act⟩ :=
    normal hL hi hf hfW (hLabel 0 (Nat.zero_le _))
  have hαK : |α| ≤ K := hα.trans (mul_le_of_le_one_right (zero_le_one.trans hK) hβ₁)
  have hφ : |ψ x| ≤ 1 := newtonColourAffineFactor_abs_le_one _ _ _
  let R₀ := newtonCubicLine c L R
  let T₀ := newtonCubicNormal L α R₀ Q T
  let B₁ := newtonProfileLinearCoefficient ψ x W₀
  let D₁ := newtonProfileQuadraticCoefficient ψ x V₀ W₀
  let a := L^2*(ψ x)^2*α
  let H₁ := newtonCubicFirst (ψ x) α B₁ R₀
  let H₂ := newtonCubicSecond (ψ x) α B₁ D₁ R₀ Q
  let e := (P*T₀*P - ((a:ℂ) • 1 + (L:ℂ) • H₁ + H₂)) v
  obtain ⟨hSecond,hTail⟩ := newton_cubic_ordered hJ (m := m) hL hZ (hαK.trans big)
    hφ V₀ W₀ R₀ Q T prices (fun k hk =>
      ⟨movingCoreBound_mono big (coeff k hk).1,movingCoreBound_mono big (coeff k hk).2.1,
        movingCoreBound_mono big (coeff k hk).2.2⟩)
  obtain ⟨hDir,dir⟩ := newton_cubic_first c hL hl hg H.stone hStone W₀ R hLin hR ψ x α
  have hInput := hPower (m+99) (by omega)
  refine ⟨a,L • (H₁ v).val,H₂ v,e,?_,(hSecond v).trans
    (mul_le_mul_of_nonneg_left hInput (by positivity)),(hTail v).trans
    (mul_le_mul_of_nonneg_left hInput (by positivity)),?_,⟨hDir,dir v⟩,?_⟩
  · unfold a
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hL₀]
    exact (mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hφ))
      (hαK.trans big) (abs_nonneg _) (sq_nonneg _))
  · intro y' hy'
    exact form hL hStage₂ hβ (newtonCubicCost_nonneg w i hL₀ f) hα hl hg
      (fun k => (hwl k).1) wg ((hwl _).2.trans hNorm) hgN H.stone hStone V₀ W₀ R Q
      hLin hR v hy hy' (hReal _ v hy') (imag v hv hy hy') x
  · obtain ⟨h₁,h₂,h₃⟩ := coeff 46 (by omega)
    have hT₀ := newton_cubic_normal_bound hJ hL hK large hαK h₁ h₂ h₃
    have h98 := (hPower 98 (by omega)).trans (hY.trans
      ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one L)))
    have heq : a • v.val + L • (H₁ v).val + (H₂ v).val + e.val = ((P*T₀*P) v).val := by
      simp only [e,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
        Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,Complex.coe_smul]
      abel
    rw [heq]
    exact left hlo hhi hi hM U F P T₀ intertwine mask act
      (movingCoreBound_mono hZL (prices 51 (by omega)).1) hT₀ v h98

end QG.Scalar.Fields
