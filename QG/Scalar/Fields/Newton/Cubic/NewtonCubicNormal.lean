import QG.Scalar.Fields.Newton.Cubic.NewtonCubicColumns

/-! Common normalization for the left multiplier and the two-sided
Taylor expansion at one physical Newton shell. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {J : Spectrum H}

local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- The normalized linear coefficient including the sign from the
displacement convention. -/
def newtonCubicLine (c : Constants) (L : ℝ) (R : EndJ) : EndJ :=
  ((-c.hbar/L : ℝ) : ℂ) • R

/-- The full translated action with the powers of L exposed. -/
def newtonCubicNormal (L α : ℝ) (W Q T : EndJ) : EndJ :=
  ((L^2*α : ℝ) : ℂ) • 1 + (L : ℂ) • W + Q + ((L⁻¹ : ℝ) : ℂ) • T

private theorem cubic_normal_eq (c : Constants) {L : ℝ} (hL : 0 < L)
    (a : ℝ) (R Q T : EndJ) :
    newtonCubicNormal L (a/L^2) (newtonCubicLine c L R) Q ((L : ℂ) • T) =
      newtonCubicExpansion c a R Q T := by
  have h₀ : L^2*(a/L^2) = a := by field_simp
  have h₁ : L*(-c.hbar/L) = -c.hbar := by field_simp
  rw [newtonCubicNormal,newtonCubicLine,h₀,smul_smul,smul_smul,← Complex.ofReal_mul,h₁,
    ← Complex.ofReal_mul,inv_mul_cancel₀ hL.ne',Complex.ofReal_one,one_smul,
    Complex.ofReal_neg,neg_smul,newtonCubicExpansion]
  abel

/-- Priced at the order required by the free left-profile remainder. -/
theorem newton_cubic_normal_bound (hJ : J.nonnegative) {L α K : ℝ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hBig : 4*K ≤ L) (hα : |α| ≤ K)
    {W Q T : EndJ} (hw : movingCoreBound W 46 51 K) (hq : movingCoreBound Q 46 51 K)
    (ht : movingCoreBound T 46 51 K) :
    movingCoreBound (newtonCubicNormal L α W Q T) 46 51 (L^3) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hK₀ := zero_lt_one.trans_le hK
  have hId : movingCoreBound (1 : EndJ) 46 51 1 :=
    movingCoreBound_mono_input hJ (by decide : 46 ≤ (51:ℕ)) zero_le_one (by intro v; simp)
  apply movingCoreBound_mono _ (movingCoreBound_add
    (movingCoreBound_add (movingCoreBound_add (movingCoreBound_smul ((L^2*α:ℝ):ℂ) hId)
      (movingCoreBound_smul (L:ℂ) hw)) hq) (movingCoreBound_smul ((L⁻¹:ℝ):ℂ) ht))
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg L),
    abs_of_pos hL₀,abs_of_pos (inv_pos.mpr hL₀),mul_one]
  calc
    _ ≤ L^2*K + L^2*K + L^2*K + L^2*K := by
      have h₂ := one_le_pow₀ (n := 2) hL
      have h₁ : L ≤ L^2 := le_self_pow₀ hL (by decide)
      have hInv := (inv_le_one_of_one_le₀ hL).trans h₂
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hα (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ hK₀.le)) (le_mul_of_one_le_left hK₀.le h₂))
        (mul_le_mul_of_nonneg_right hInv hK₀.le)
    _ = L^2*(4*K) := by ring
    _ ≤ L^2*L := by gcongr
    _ = L^3 := by ring

/-- A single constant covers all insertions through any fixed order.
Only the infrared norm of the centre is needed here. The scalar and
velocity still carry L/r, and the quadratic form keeps its summable
local price. -/
theorem newton_cubic_normal {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (p n : ℕ) (hp : 1 ≤ p) {D : ℝ} (hD : 0 < D) :
    ∃ K ≥ (1:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
    ∀ {f : Amp} (hf : Amplitude f), (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 0) f) ≤ D →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let U := (S.displacement (L • f)).trans (S.scaling L)
      let α := newtonCubicScalar C w i L f / L^2
      let g := newtonCubicVelocity C w i hL hf
      let b := L/idealColourCutRadius w i
      |α| ≤ K*b ∧ Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
      normAmp (weightAmp (labelWeight (p+1)) g) ≤ K*b*L ∧
      ∃ (X : Spectrum completedHilbert) (R Q T : Module.End ℂ (movingEnergyCore J)),
        Stone X (fun t => S.displacement (t • g)) ∧
        (∀ v, Graph X.operator v.val (R v).val) ∧
        (∀ m ≤ n, movingCoreBound (newtonCubicLine c L R) m (m+5) K ∧
          movingCoreBound Q m (m+5) K ∧ movingCoreBound T m (m+5) K) ∧
        (∀ (v : movingEnergyCore J) {t : ℝ} {y u : completedHilbert.E},
          J.P (Iic t) v.val = v.val → Graph (J.power p) v.val y →
          Graph (J.power ((p:ℝ)+p)) v.val u →
          |(⟪u,(Q v).val⟫_ℂ).im| ≤ K*newtonCubicCost w i L f*‖y‖^2) ∧
        ∀ v, ∃ h : U v.val ∈ (idealColourEnergyPower S c).domain,
          newtonCubicShell C w i ⟨U v.val,h⟩ =
            U ((newtonCubicNormal L α (newtonCubicLine c L R) Q T v).val) := by
  obtain ⟨B,A,hB,hA,col⟩ := newton_cubic_columns C w p hp
  obtain ⟨M,hM,sum⟩ := newton_cubic_local_cost w
  obtain ⟨B₀,bound⟩ := ((Set.finite_Iic n).image B).bddAbove
  have hB₀ (m : ℕ) (hm : m ≤ n) : B m ≤ B₀ := bound ⟨m,hm,rfl⟩
  have h₀ := (hB 0).trans (hB₀ 0 (Nat.zero_le n))
  let K := max (max (max 1 A) (max (A*D^3) (B (p+1)*D^2)))
    (max B₀ (max (c.hbar*B₀*D^2) (B₀*(M*D))))
  have hK : 1 ≤ K := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  refine ⟨K,hK,?_⟩
  intro L hL i z hi f hf hw hNorm S J U α g b
  have hL₀ := zero_lt_one.trans_le hL
  have hb : 0 ≤ b := div_nonneg hL₀.le (zero_le_one.trans (idealColourCut_radius_one w i))
  have hb₁ : b ≤ 1 := (div_le_one (zero_lt_one.trans_le (idealColourCut_radius_one w i))).mpr
    (newton_cubic_radius w hL₀ hi)
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  let d := normAmp (weightAmp (labelWeight 0) f)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hcost := newtonCubicCost_nonneg w i hL₀ f
  have cost : newtonCubicCost w i L f ≤ M*D := by
    have h := sum hL hf (hw 0) z {i} (by simpa only [Finset.mem_singleton,forall_eq] using hi)
    simpa only [pulseQuadraticCost,Finset.sum_singleton,newtonCubicCost] using
      h.trans (mul_le_mul_of_nonneg_left hNorm hM)
  obtain ⟨ha,hg,weights,X,R,Q,T,hX,hR,priceR,priceQ,priceT,imag,act⟩ :=
    col hL hi hf hw
  refine ⟨?_,hg,fun m => (weights m).1,?_,X,R,Q,(L : ℂ) • T,hX,hR,?_,?_,?_⟩
  · have hK₁ : A*D^3 ≤ K := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    unfold α
    rw [abs_div,abs_of_pos (sq_pos_of_pos hL₀),div_le_iff₀ (sq_pos_of_pos hL₀)]
    refine ha.trans ?_
    calc
      _ = A*d^3*b*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hNorm 3) hA).trans hK₁) hb)
        (sq_nonneg _)
  · have hK₂ : B (p+1)*D^2 ≤ K := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    refine (weights (p+1)).2.trans ?_
    calc
      _ = B (p+1)*d^2*b*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hNorm 2) (hB _)).trans hK₂) hb) hL₀.le
  · intro m hm
    have hK₃ : c.hbar*B₀*D^2 ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hK₄ : B₀*(M*D) ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    have hK₅ : B₀ ≤ K := le_max_of_le_right (le_max_left _ _)
    have hK₀ := zero_le_one.trans hK
    have hℏ := c.quantum
    have hBm := hB m
    refine ⟨movingCoreBound_mono_input hJ (by omega : m+1 ≤ m+5) hK₀ ?_,
      movingCoreBound_mono_input hJ (by omega : m+3 ≤ m+5) hK₀ ?_,?_⟩
    · apply movingCoreBound_mono _ (movingCoreBound_smul ((-c.hbar/L:ℝ):ℂ) (priceR m))
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hℏ,abs_of_pos hL₀]
      calc
        _ = c.hbar*B m*d^2*b := by
          change c.hbar/L * (B m * (b*L*d^2)) = _
          field_simp
        _ ≤ c.hbar*B₀*D^2*1 := by gcongr; exact hB₀ m hm
        _ ≤ K := by rwa [mul_one]
    · exact movingCoreBound_mono ((mul_le_mul (hB₀ m hm) cost hcost h₀).trans hK₄) (priceQ m)
    · apply movingCoreBound_mono _ (movingCoreBound_smul (L:ℂ) (priceT m))
      rw [Complex.norm_real, Real.norm_of_nonneg hL₀.le, mul_div_cancel₀ _ hL₀.ne']
      exact (hB₀ m hm).trans hK₅
  · intro v t y u hv hy hu
    have hAK : A ≤ K := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    exact (imag v hv hy hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAK hcost) (sq_nonneg _))
  · intro v
    rw [show α = newtonCubicScalar C w i L f / L^2 from rfl, cubic_normal_eq c hL₀]
    exact act v

end QG.Scalar.Fields
