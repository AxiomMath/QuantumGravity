import QG.Scalar.Fields.Transfers.MovingScheduledGateGraph
import QG.Scalar.Fields.Transfers.MovingEnergyCoreColumns

/-! The coefficients of the actual mass gate in the moving coherent frame,
as ordered operators on the common energy domain. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Spectral Recognition
open private moving_scheduled_window_pullback from QG.Scalar.Fields.Transfers.MovingScheduledGateGraph

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1800000 in
/-- The actual laboratory mass window, pulled back through physical
dilation and ordinary displacement, has the order-two expansion on the
common energy domain. The linear coefficient is the true ordinary Stone
column. The quadratic coefficient keeps the free generator and the
ordered Stone square. All bounds use the same input vectors and carrier. -/
theorem movingCore_scheduled_gate_expansion (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (s : Schedule) (m : ℕ) {f : Amp}
    (hf : ∀ (p : ℕ) (j : Option ℕ), Amplitude
      (weightAmp (fun k => (c.hbar * ‖k‖)^p * (j.elim (fun _ => 1) labelWeight) k) f))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : HasCompactSupport χ)
    {X : Spectrum x.H}
    (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f))))
    (A B : Module.End ℂ (movingEnergyCore (S.fock c.hbar).energy))
    (hA : ∀ v, Graph (S.fock c.hbar).energy.operator v.1 (A v).1)
    (hB : ∀ v, Graph X.operator v.1 (B v).1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA₀ : movingCoreBound A m (m+1) a) (hA₁ : movingCoreBound A (m+1) (m+2) a)
    (hB₀ : movingCoreBound B m (m+1) b) (hB₁ : movingCoreBound B (m+1) (m+2) b) :
    ∃ P C : ℝ, 0 ≤ P ∧ 0 ≤ C ∧
      ∀ L ≥ (1 : ℝ), ∀ j, (s.χ j = fun t => χ (t / r j)) →
        let E := (S.fock c.hbar).energy
        let V := x.F.scaling L
        let D := S.displacement (L • f)
        let ε := L⁻¹
        let β := L / (c.mass * r j)
        let t₀ := β * (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re
        let α₀ : ℂ := χ t₀
        let α₁ : ℂ := (deriv χ t₀ : ℝ)
        let α₂ : ℂ := (iteratedDeriv 2 χ t₀ / 2 : ℝ)
        ∃ T : Module.End ℂ (movingEnergyCore E),
          (∀ v, (T v).1 = D.symm (V.symm (freeWindow x (s.χ j) (V (D v.1))))) ∧
          movingCoreBound T m m (P * (1 + |β|)^(2*m)) ∧
          movingCoreBound
            (T - (α₀ • 1 + (ε : ℂ) • (((β : ℂ)*α₁) • B) +
              (ε : ℂ)^2 • (((β : ℂ)*α₁) • A + ((β : ℂ)^2*α₂) • (B*B))))
            m (m+3) ((C * (1 + |β|)^(2*m) * |β|^3 +
              ‖α₂‖ * (|β|^2 * (b*a+a*b+a*a))) * ε^3) := by
  let E := (S.fock c.hbar).energy
  let freqWeight (k : Space3) := c.hbar*‖k‖
  have hE := (S.energyScale c.quantum).nonnegative
  have hf₀ : Amplitude f := by
    have he : weightAmp (fun _ => 1) f = f := by funext k i; simp [weightAmp]
    rw [← he]
    simpa only [pow_zero, Option.elim_none, one_mul] using hf 0 none
  have hf₁ : Amplitude (weightAmp (labelWeight 1) f) := by simpa using hf 0 (some 1)
  have hw : Amplitude (weightAmp freqWeight f) := by simpa [freqWeight] using hf 1 none
  have hw₁ : Amplitude (weightAmp freqWeight (weightAmp (labelWeight 1) f)) := by
    have he : weightAmp freqWeight (weightAmp (labelWeight 1) f) =
        weightAmp (fun k => freqWeight k * labelWeight 1 k) f := by
      funext k i
      simp [weightAmp, mul_assoc]
    rw [he]
    simpa [freqWeight] using hf 1 (some 1)
  have hχc : ContDiff ℝ ∞ (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hSuppc : HasCompactSupport (fun t => (χ t : ℂ)) := hSupp.comp_left Complex.ofReal_zero
  have hBounds (n : ℕ) := moving_coherent_smooth_gate_graph S c.quantum n hf hχc hSuppc
  obtain ⟨P,hP,hCut⟩ := hBounds m
  obtain ⟨C,hC,hTaylor⟩ := moving_coherent_weighted_taylor S c.quantum m hf hχ hSupp
  refine ⟨P,C,hP,hC,fun L hL j hj => ?_⟩
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let ε := L⁻¹
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hLp, inv_le_one_of_one_le₀ hL⟩
  let D := S.displacement (ε⁻¹ • f)
  let β := L / (c.mass * r j)
  let t₀ := β * (pairAmp f (weightAmp freqWeight f)).re
  let α₀ : ℂ := χ t₀
  let α₁ : ℂ := (deriv χ t₀ : ℝ)
  let α₂ : ℂ := (iteratedDeriv 2 χ t₀ / 2 : ℝ)
  let g (t : ℝ) : ℂ := χ (β*(ε^2*t))
  let d (t : ℝ) : ℂ := ((β*(ε^2*t) - t₀ : ℝ) : ℂ)
  let G : Op x.H := (unitaryOp D.symm).comp ((E.bounded g).comp (unitaryOp D))
  have hG (n : ℕ) (v : movingEnergyCore E) : ∃ w, Graph (E.power n) (G v.1) w := by
    obtain ⟨_,_,hGn⟩ := hBounds n
    obtain ⟨w,hw,_⟩ := hGn ε hε β (movingCorePower_graph E n v)
    exact ⟨w,hw⟩
  let T := movingCoreRestrict G hG
  let K := (β : ℂ) • ((ε : ℂ) • B + (ε : ℂ)^2 • A)
  let Q := α₀ • (1 : Module.End ℂ (movingEnergyCore E)) + α₁ • K + α₂ • (K*K)
  let Q₀ := α₀ • (1 : Module.End ℂ (movingEnergyCore E))
  let Q₁ := ((β : ℂ)*α₁) • B
  let Q₂ := ((β : ℂ)*α₁) • A + ((β : ℂ)^2*α₂) • (B*B)
  let Qe := Q₀ + (ε : ℂ) • Q₁ + (ε : ℂ)^2 • Q₂
  have hOrder (v : movingEnergyCore E) := movingCore_centered_pair S c.quantum hf₀ hf₁
    hw hw₁ (β := β) hε.1 hX A B hA hB v
  refine ⟨T, ?_, ?_, ?_⟩
  · intro v
    change D.symm (E.bounded g (D v.1)) = _
    simp only [D, ε, inv_inv]
    rw [moving_scheduled_window_pullback x S hF s hLp j hj]
  · intro v
    obtain ⟨z,hz,hn⟩ := hCut ε hε β (movingCorePower_graph E m v)
    have hz' := movingCorePower_graph E m (T v)
    rw [graphUnique hz' hz]
    exact hn
  · have hRes : movingCoreBound (T-Q) m (m+3)
        (C * (1 + |β|)^(2*m) * |β|^3 * ε^3) := by
      intro v
      have hv : Graph (E.power ((m : ℝ)+3)) v.1 (movingCorePower E (m+3) v) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using movingCorePower_graph E (m+3) v
      obtain ⟨u₁,u₂,hu₁,hu₂,w,hw,hn⟩ := hTaylor ε hε β hv
      have he₁ := D.injective (graphUnique hu₁ (hOrder v).1)
      have he₂ := D.injective (graphUnique hu₂ (hOrder v).2)
      rw [he₁, he₂] at hw
      have h' : Graph (E.power m) ((T-Q) v).1 w := hw
      rw [graphUnique (movingCorePower_graph E m ((T-Q) v)) h']
      exact hn
    have hSquare := movingCore_centered_square_error A B
      (ε := ε) (β := β) ⟨hε.1.le,hε.2⟩ ha hb hA₀ hA₁ hB₀ hB₁
    have hError :=
      movingCoreBound_mono_input hE (show m+2 ≤ m+3 by omega)
        (show 0 ≤ |β|^2 * (b*a+a*b+a*a) * ε^3 by positivity [hε.1]) hSquare
    have hQ : Q - Qe = α₂ • (K*K - ((β : ℂ)*(ε : ℂ))^2 • (B*B)) := by
      apply LinearMap.ext
      intro v
      simp only [Q, Qe, Q₀, Q₁, Q₂, K, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_sub, smul_smul]
      module
    have hQC := movingCoreBound_smul α₂ hError
    rw [← hQ] at hQC
    have hTot := movingCoreBound_add hRes hQC
    rw [sub_add_sub_cancel] at hTot
    change movingCoreBound (T - Qe) m (m+3) _
    apply movingCoreBound_mono _ hTot
    exact le_of_eq (by ring)

end QG.Scalar.Fields
