import QG.Scalar.Dynamics.Einstein.Opening.OpeningPulseGraph
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSupport
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFrame
import QG.Scalar.Dynamics.Einstein.Opening.SoftScalar

/-! `sp:II:relative`. The relative scalar and the first temporal graph on the original
displaced column. Only the trial and the two roundings are read at the auxiliary unit
scale. The actual radial exclusions are tested before the change of scale. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral
open QG.Geometry (freeEnergy einsteinChart)
open Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {q : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    (P : EinsteinStages A (fun j => q j) ℓ C)
    {D : TrialShellBounds x.F.energy (P.rows R.d) (c.mass*R.V.blocks.a) (24*(c.mass/4800)/c.mass)}
    (G : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

/-- On any finite label plane the tolerance, then one neighbourhood
of the normalized rays, precede the length and the strength. The
off-carrier column can also be used for the two occupied factors. -/
theorem opening_flat (ha : R.V.blocks.a ≤ openingScaleCap c)
    (hP : P.controls) (hC : 0 < C) (hq : Tendsto (fun j => (q j : ℝ)) atTop atTop)
    (hℓ : Tendsto ℓ atTop atTop) (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = G.joint)
    (hCost : ∀ᶠ r in atTop,
      newtonWickCost c R.V.blocks.a (fun j => q j) ℓ (R.d.windows.stage r) ≤ r)
    {m : ℕ} (z : Fin m → Label) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ Submodule.span ℝ (range z),
      freeEnergy u = 1 → ∀ {b : ℝ}, 0 < b → b ≤ δ → L^(-1/10000:ℝ) ≤ (b/2)^2 →
      ∀ {g : Amp}, Amplitude g → (∀ j, Amplitude (weightAmp (labelWeight j) g)) →
      2/b * normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/10000:ℝ) →
      xNorm 2 (toEnergy c g) ≤ δ → normAmp (toEnergy c g - energyData c (b • u)) ≤ δ*b →
      normAmp (toEnergy c g)^2 ≤ 1 ∧
      ∃ d : ℝ, |d - (einsteinChart c).energy (b • u)| ≤ ε*b^2 ∧
        ∀ {v : x.H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/8:ℝ)) →
          let w := S.scaling L (S.displacement (L • g) v)
          (∃ y, ‖w-y‖ ≤ (L^12)⁻¹ * L^(1/4:ℝ) ∧
            ∀ n, ∀ᵐ k ∂volume, S.wave n y k ≠ 0 →
              ¬CellRegion.carrier c R.d.windows A.carrierStart k) ∧
          ∃ y, Graph (R.upper.fit.flat.mult fun p => ((p.1 - L*d : ℝ) : ℂ)) (R.pulse.apply w) y ∧
            ‖y‖ ≤ L^(1/4:ℝ) := by
  obtain ⟨r,hr,graph⟩ := opening_pulse_graph R P G S ha hP hC hq hℓ hFree hFlat hCost
    (show 0 < ε/8 by positivity)
  obtain ⟨η,hη,support⟩ := opening_unit_support c S R.d.windows A.carrierStart z
  obtain ⟨τ,hτ,scalar⟩ := relative_soft_scalar c z (ε/2) (half_pos hε)
  let δ := min (min r η) (min τ (1/2))
  obtain ⟨M,hM⟩ := eventually_atTop.mp graph
  refine ⟨δ,lt_min (lt_min hr hη) (lt_min hτ (by norm_num)),?_⟩
  filter_upwards [support,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9999/10000)).eventually_ge_atTop M,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/128)).eventually_ge_atTop (5:ℝ)]
    with L cut hL hM' hFive
  intro u hu hUnit b hb hSmall hFloor g hg hw h₁₇ hSize hNear
  have hL₀ := zero_lt_one.trans_le hL
  have hx := (QG.Scalar.Laboratory.newton_energy_label c 2 hg (hw 3)).1
  have hb' := le_min_iff.mp (hSmall.trans (min_le_right _ _))
  have hNear' (a : ℝ) (h : δ ≤ a) := hNear.trans (mul_le_mul_of_nonneg_right h hb.le)
  have hE := scalar u hu hUnit b hb hb'.1 (toEnergy c g) (amplitude_norm_of_X hx).1
    (hNear' τ ((min_le_right _ _).trans (min_le_left _ _)))
  let t := normAmp (toEnergy c g)
  obtain ⟨ht₀,ht₁,f,hfg,hf,hfw,hfE,hfN,off⟩ := cut u hu hUnit hb hb'.2 hFloor hg hw h₁₇
    (hNear' η ((min_le_left _ _).trans (min_le_right _ _)))
  have ht : 0 < t := (half_pos hb).trans_le ht₀
  have htOne : t ≤ 1 := by linarith only [ht₁,hb'.2]
  have hFloor' := hFloor.trans (pow_le_pow_left₀ (half_pos hb).le ht₀ 2)
  let T := L*t^2
  let k := newtonShellLabel g L T
  have frame := opening_unit_frame (c := c) S hL ht htOne hFloor' hf hfw hfE hfN
  dsimp only at frame
  rw [hfg] at frame
  obtain ⟨hT,hTL,_,_,hk,hkw,hky,hkE,hkN,place⟩ := frame
  have hT₁ : 1 ≤ T := (Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 9999/10000)).trans hT
  have hT₀ := zero_lt_one.trans_le hT₁
  obtain ⟨a,ha',read⟩ := hM T (hM'.trans hT) hL₀ hg hx
    (hSize.trans ((min_le_left _ _).trans (min_le_left _ _))) rfl hk hkw hky hkE hkN
  refine ⟨pow_le_one₀ ht.le htOne,t^2*a,?_,?_⟩
  · have hA : |t^2*a - t^2| ≤ ε/2*b^2 := by
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact (mul_le_mul (pow_le_pow_left₀ ht.le ht₁ 2) ha' (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    exact (abs_sub_le _ (t^2) _).trans ((add_le_add hA hE).trans_eq (by ring))
  intro v hv w
  obtain ⟨y,hy,hSupp⟩ := off hv
  refine ⟨⟨y,hy.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)),
    fun n => (hSupp n).mono fun _ h hn => (h hn).2.1⟩,?_⟩
  obtain ⟨hv',_,heq⟩ := place hv
  have hCut : ‖w-y‖ ≤ (T^12)⁻¹*L^(1/8:ℝ) :=
    hy.trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hT₀ _) (pow_le_pow_left₀ hT₀.le hTL _)) (Real.rpow_nonneg hL₀.le _))
  have hRead := read hv'
  dsimp only at hRead
  rw [heq] at hRead
  obtain ⟨y',hy',hCost'⟩ := hRead ⟨y,hCut,hSupp⟩
  have hRate : 5*T^(1/128:ℝ)*L^(1/8:ℝ) ≤ L^(1/4:ℝ) := calc
    _ ≤ L^(15/128:ℝ)*L^(1/128:ℝ)*L^(1/8:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul hFive (Real.rpow_le_rpow hT₀.le hTL (by norm_num))
        (Real.rpow_nonneg hT₀.le _) (Real.rpow_nonneg hL₀.le _)) (Real.rpow_nonneg hL₀.le _)
    _ = _ := by rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num
  refine ⟨y',?_,hCost'.trans hRate⟩
  rw [← mul_assoc L]
  exact hy'

end QG.Scalar.Dynamics.Einstein
