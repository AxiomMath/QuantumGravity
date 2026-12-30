import QG.Scalar.Dynamics.Einstein.Opening.OpeningUnitPulse
import QG.Scalar.Dynamics.Einstein.Opening.OpeningTrial

/-! `sp:II:relative`. Use the trial on the actual off-window comparison. The scalar is
fixed before either graph vector. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Laboratory (newton_lower_label)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem opening_centred_price {H : Hilbert} (Y : Spectral H Four)
    {T N t : ℝ} (hT : 1 ≤ T) (hN : 0 ≤ N) (ht : |t-1| ≤ 1)
    {u v y w : H.E} (hDist : ‖v-u‖ ≤ (T^10)⁻¹*N)
    (hy : Graph (Y.mult fun p => (p.1 : ℂ)) v y)
    (hPrice : ‖y-w‖ ≤ 2*(T^4)⁻¹*N) (hw : ‖w - (T*t) • u‖ ≤ T^(1/128:ℝ)*N) :
    ∃ z, Graph (Y.mult fun p => ((p.1 - T*t : ℝ) : ℂ)) v z ∧
      ‖z‖ ≤ 5*T^(1/128:ℝ)*N := by
  have h := graphAdd (freqMeas.comp measurable_fst) measurable_const hy
    (graphConst Y v (-((T*t:ℝ) : ℂ)))
  have hSymbol : (freq ∘ (Prod.fst : Four → ℝ)) + (fun _ => -((T*t:ℝ) : ℂ)) =
      fun p => ((p.1 - T*t : ℝ) : ℂ) := by
    funext p
    simp only [Pi.add_apply, Function.comp_apply, freq, sub_eq_add_neg,
      Complex.ofReal_add, Complex.ofReal_neg]
  rw [hSymbol, neg_smul, Complex.coe_smul, ← sub_eq_add_neg] at h
  refine ⟨_,h,?_⟩
  have hT₀ := zero_lt_one.trans_le hT
  have ht' : |t| ≤ 2 := by linarith only [abs_sub_abs_le_abs_sub t 1, abs_one (α := ℝ), ht]
  have hCost : ‖(T*t) • u - (T*t) • v‖ ≤ 2*N := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hT₀,norm_sub_rev]
    calc
      _ ≤ T*2*((T^10)⁻¹*N) := mul_le_mul
        (mul_le_mul_of_nonneg_left ht' hT₀.le) hDist (norm_nonneg _) (by positivity)
      _ ≤ T*2*(T⁻¹*N) := by
        have hInv := inv_anti₀ hT₀ (le_self_pow₀ hT (by decide : 10 ≠ (0:ℕ)))
        gcongr
      _ = _ := by field_simp
  have h₁ := mul_le_mul_of_nonneg_right
    (inv_le_one_of_one_le₀ (one_le_pow₀ (n := 4) hT)) hN
  have h₂ := le_mul_of_one_le_left hN (Real.one_le_rpow hT (by norm_num : (0:ℝ) ≤ 1/128))
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
  exact (add_le_add hPrice ((norm_sub_le_norm_sub_add_norm_sub _ ((T*t) • u) _).trans
    (add_le_add hw hCost))).trans (by linarith only [h₁,h₂])

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    (P : EinsteinStages A (fun j => b j) ℓ C)
    {D : TrialShellBounds x.F.energy (P.rows R.d) (c.mass*R.V.blocks.a) (24*(c.mass/4800)/c.mass)}
    (G : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

/-- First centred graph of the rounded physical clock on a rescaled
opening. The carrier and window are always those of the given cut. -/
theorem opening_pulse_graph (ha : R.V.blocks.a ≤ openingScaleCap c)
    (hP : P.controls) (hC : 0 < C) (hb : Tendsto (fun j => (b j : ℝ)) atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = G.joint)
    (hCost : ∀ᶠ r in atTop,
      newtonWickCost c R.V.blocks.a (fun j => b j) ℓ (R.d.windows.stage r) ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ {L : ℝ}, 0 < L → ∀ {g : Amp}, Amplitude g → X 2 (toEnergy c g) →
        xNorm 2 (toEnergy c g) ≤ ρ → L * normAmp (toEnergy c g)^2 = T →
        let f := newtonShellLabel g L T
        Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
        X 2 (toEnergy c f) → normAmp (toEnergy c f)^2 = 1 →
        normAmp (weightAmp (labelWeight 17) f) ≤ T^(1/1024:ℝ) →
        ∃ t : ℝ, |t-1| ≤ ε ∧ ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
          let u := S.scaling T (S.displacement (T • f) v)
          (∃ y, ‖u-y‖ ≤ (T^12)⁻¹*N ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              k ∉ windowSet c R.d.windows n ∧ ¬CellRegion.carrier c R.d.windows A.carrierStart k ∧
              5 ≤ n) →
          ∃ z, Graph (R.upper.fit.flat.mult fun p => ((p.1 - T*t : ℝ) : ℂ)) (R.pulse.apply u) z ∧
            ‖z‖ ≤ 5*T^(1/128:ℝ)*N := by
  obtain ⟨ρ,hρ,trial⟩ := opening_unit_trial R.d P D ha hP hC hb hℓ S hFree hCost
    (lt_min hε one_pos)
  have pulse := opening_unit_pulse R G S hFree hFlat (fun i => (P.support R.d i).1)
    (P.spatial R.d) (EinsteinStages.small c) one_pos (fun i => by
      rw [one_mul]
      exact (P.support R.d i).2.mono (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [trial,pulse,eventually_ge_atTop (1:ℝ)] with T read estimate hT
  intro L hL g hg hX hSize hEq f hf hw hy hUnit h₁₇
  have hHigh := h₁₇.trans (Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1/1024:ℝ) ≤ 1/4))
  have h₄ := (newton_lower_label (by decide : 4 ≤ 17) hf (hw 17)).2.trans hHigh
  obtain ⟨t,ht,hGraph⟩ := read hL hg hX hSize hEq hf hw hy hUnit h₁₇
  refine ⟨t,ht.trans (min_le_left _ _),?_⟩
  intro v N hv u hCut
  obtain ⟨w,hwD,hPrice⟩ := hGraph hv hCut
  obtain ⟨y,hy',hSupport⟩ := hCut
  obtain ⟨hDist,hFlatGraph⟩ := estimate hf hw (amplitude_norm_of_X hy).1 hUnit h₄ hHigh hv
    ⟨y,hy',fun n => (hSupport n).mono fun _ h hn => (h hn).1⟩
  obtain ⟨y',hyF,hyCost⟩ := hFlatGraph hwD
  obtain ⟨v',_,hv'⟩ := hv
  exact opening_centred_price R.upper.fit.flat hT ((norm_nonneg v').trans hv')
    (ht.trans (min_le_right _ _)) hDist hyF hyCost hPrice

end QG.Scalar.Dynamics.Einstein
