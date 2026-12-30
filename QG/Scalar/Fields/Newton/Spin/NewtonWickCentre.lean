import QG.Scalar.Fields.Newton.Spin.NewtonActiveLimit
import QG.Scalar.Fields.Newton.Spin.NewtonActiveWick
import QG.Scalar.Fields.Newton.Spin.NewtonCommutingEdges
import QG.Scalar.Fields.Newton.Activation.NewtonExteriorLimit
import QG.Scalar.Fields.Newton.Spin.NewtonSoftComparison
import QG.Scalar.Laboratory.NewtonMomentumWick

/-! The physical signed two-copy value on the near list of the Newton calibration. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private centre_bound_le from QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit

set_option autoImplicit false
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A b ℓ C₀)

private def middle (f : Amp) (L : ℝ) (i : ℕ) : ℝ :=
  if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    newtonGramSoftValue (P.words j) f L (scale i) (newtonDyadWick d a b ℓ f L i)
  else 0

private theorem dyad_eq (f : Amp) (L : ℝ) (i : ℕ) :
    newtonDyadValue d P f L i (newtonDyadWick d a b ℓ f L i) =
      newtonGramTerm d A f L i (middle d P f L i) := by
  by_cases hi : m ≤ i
  · rw [newtonDyadValue, middle, dite_eq_left hi, dite_eq_left hi]
  · rw [newtonDyadValue, middle, dite_eq_right hi, dite_eq_right hi, newtonGramTerm, mul_zero]

set_option maxHeartbeats 2000000 in
/-- The two copies use the same moving centre. Only the stationary
remainder on the active mass collar depends on the entrance shear. -/
theorem newton_wick_centre_of_remainder (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {y : Amp} (hy : X 2 y) (hpos : 0 < normAmp y)
    (hY : xNorm 2 y < Real.sqrt (c.mass*a)/(4*(1+c.length^2)))
    {q : ℝ} (remainder : ∀ {s : ℝ} (hs : 1 ≤ s),
      s * normAmp y ^ 2 ≤ 7/4 * (c.mass*a) →
      xNorm 2 (dilatedEnergy s y) < (newton_edge_limit c).choose ∧
        trialEinsteinPhysicalRemainder c
          (trialStrongPoint (dilatedEnergy_X_of_pos (zero_lt_one.trans_le hs) hy).1) =
          s * (q - normAmp y ^ 2))
    (f : ℝ → Amp) (hf : ∀ᶠ L in atTop, Amplitude (f L) ∧
      (∀ j, Amplitude (weightAmp (labelWeight j) (f L))) ∧ X 2 (toEnergy c (f L)) ∧
      normAmp (weightAmp (labelWeight 17) (f L)) ≤ L^(1/4:ℝ))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - y)) atTop (𝓝 0)) :
    ∀ η > (0:ℝ), ∀ᶠ L in atTop,
      QG.Scalar.Laboratory.NewtonWickCentre d P (f L) L q η := by
  let E := normAmp y^2
  let e (L : ℝ) := normAmp (toEnergy c (f L))^2
  let w (L : ℝ) (i : ℕ) := newtonDyadWick d a b ℓ (f L) L i
  let err (L : ℝ) (i : ℕ) := newtonGramTerm d A (f L) L i (middle d P (f L) L i) -
    AnnularFrame.chi (L*e L/(c.mass*a)/scale i)^2 * (q - e L)
  have hE : 0 < E := sq_pos_of_pos hpos
  have hData := hf.mono fun _ h => And.intro h.1 h.2.2.1
  have hX := hData.mono fun _ h => h.2
  obtain ⟨_, he, bound⟩ := newton_centre_limit c hy hY f hX hlim
  have hBounds : ∀ᶠ L in atTop, ∀ i : ℕ,
      movingOrderedWaitTaylorMassProfile c a (L/scale i * e L) ≠ 0 →
      ∀ t, t = 1 ∨ t = 2 →
        |(w L i t).1| ≤ P.b₀*a^3/2 ∧
        |(w L i t).2.1| ≤ (4*c.mass*a)^3 + L^(-1+5/4096:ℝ) ∧
        |(w L i t).2.2| ≤ (b (d.windows.stage (scale i)))⁻¹ * (4*c.mass*a)^3 +
          L^(-1+5/4096:ℝ) := by
    filter_upwards [newton_active_wick d P S hFree hCost hℓ (opening_radii hSmall).1 hE,
      hf, bound, he.eventually (Icc_mem_nhds (half_lt_self hE)
        (show E < 2*E by linarith only [hE]))] with L hW hF hB hRange
    exact hW hF.1 hF.2.1 hF.2.2.1 hB.2 hF.2.2.2 hRange
  have hUniform : ∀ η > (0:ℝ), ∀ᶠ L in atTop, ∀ i, |err L i| ≤ η := by
    refine newton_active_limit (c := c) A.a_pos hE he err ?_ ?_
    · intro L i h
      simp only [err,e,newtonGramTerm,newtonGramValue,h,newton_chi_zero c h,
        zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
    intro L i hLt hi hL hMass s hs ht
    have hAct := newton_plateau_sequence d A.profiles A.a_pos hy hpos hY f hX hlim
      hLt hi hL hMass hs ht
    have hScale := (newton_active_scale c A.a_pos hy hY (he.comp hLt) ht hMass).1
    have hCollar : s * normAmp y ^ 2 ≤ 7/4 * (c.mass*a) :=
      le_of_tendsto (ht.mul (he.comp hLt)) (Eventually.of_forall fun n =>
        (movingOrderedWaitTaylorMassProfile_support c A.a_pos (hMass n)).2.le)
    obtain ⟨hRad,hR⟩ := remainder hScale hCollar
    refine newton_exterior_limit d A (f := f ∘ L) (t := fun n => middle d P (f (L n)) (L n) (i n))
      (q := q) hs hE hL ht (he.comp hLt) hAct ?_
    let x₀ := (s*E)^2 * (s*(q-E))
    let j (n : ℕ) := d.windows.stage (scale (i n))
    have hStage : Tendsto j atTop atTop :=
      d.windows.unbounded.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hi)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨J,B,_,δ,hδ,soft⟩ := newton_soft_comparison S hFree A.a_pos P.positive hC
      (ε/2) (half_pos hε)
    have hRaw (t : ℝ) (ht₁ : 1 ≤ t) :
        ∀ᶠ n in atTop, |(w (L n) (i n) t).1 - x₀| ≤ δ := by
      have hW := newton_wick_sequence d P hℓ ht₁ hi hL hs ht (f := f ∘ L)
        (hLt.eventually hData) hy (hlim.comp hLt) hRad
      rw [hR] at hW
      filter_upwards [Metric.tendsto_nhds.mp hW δ hδ] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le
    filter_upwards [hLt.eventually hf, hLt.eventually soft, hLt.eventually hBounds,
      hStage.eventually_ge_atTop J, (hb.comp hStage).eventually_ge_atTop B,
      hi.eventually_ge_atTop m, hRaw 1 le_rfl, hRaw 2 (by norm_num)]
      with n hF hSoft hB hj hb' hidx h₁ h₂
    let k : {j : ℕ // P.first ≤ j} := ⟨j n,(P.onset (i n) hidx).choose⟩
    have hr : 0 < scale (i n) := by unfold scale; positivity
    have hNear : L n * e (L n)/4 ≤ c.mass*a*scale (i n) := by
      have ht' := (movingOrderedWaitTaylorMassProfile_support c A.a_pos (hMass n)).2
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at ht'
      have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
      have hpos' := mul_pos (mul_pos hm A.a_pos) hr
      dsimp only [e]
      linarith only [ht',hpos']
    rw [Real.dist_eq, middle, dite_eq_left hidx]
    refine lt_of_le_of_lt (hSoft (j n) hj (b (j n)) hb' (P.words k) (hP k)
      hr hF.1 hF.2.1 (amplitude_norm_of_X hF.2.2.1).1 hNear (w (L n) (i n)) x₀ ?_)
      (half_lt_self hε)
    intro t ht'
    obtain ⟨hm,hu,hv⟩ := hB _ (hMass n) t ht'
    refine ⟨hm,hu,hv,?_⟩
    rcases ht' with rfl | rfl
    · exact h₁
    · exact h₂
  intro η hη
  filter_upwards [hUniform η hη,hBounds] with L hErr hBound
  intro i _
  refine ⟨?_,?_⟩
  · intro hG t ht
    have hM : movingOrderedWaitTaylorMassProfile c a (L/scale i * e L) ≠ 0 :=
      left_ne_zero_of_mul hG
    exact (hBound i hM t ht).1
  · rw [dyad_eq]
    exact hErr i

/-- Each nonzero commuting load uses a single sequence of physical
centres for the six columns, the scalar and the fitted projection.
The scalar test is uniform in all near indices, including zero exterior. -/
theorem newton_wick_centre (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    (hP : P.controls) (hC : 0 < C₀) (hb : Tendsto b atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c a b ℓ (d.windows.stage r) ≤ r)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    {z : Label} (hz : commutingShift z = 0)
    (hc : smallData (QG.Geometry.einsteinChart c).radius z)
    (hpos : 0 < normAmp (energyData c z))
    (hY : xNorm 2 (energyData c z) < Real.sqrt (c.mass*a)/(4*(1+c.length^2)))
    (f : ℝ → Amp) (hf : ∀ᶠ L in atTop, Amplitude (f L) ∧
      (∀ j, Amplitude (weightAmp (labelWeight j) (f L))) ∧ X 2 (toEnergy c (f L)) ∧
      normAmp (weightAmp (labelWeight 17) (f L)) ≤ L^(1/4:ℝ))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - energyData c z)) atTop (𝓝 0)) :
    ∀ η > (0:ℝ), ∀ᶠ L in atTop,
      QG.Scalar.Laboratory.NewtonWickCentre d P (f L) L ((QG.Geometry.einsteinChart c).energy z) η := by
  refine newton_wick_centre_of_remainder d P S hFree hP hC hb hℓ hCost hSmall
    (CarrierLabels.smoothLabels c z 2) hpos hY ?_ f hf hlim
  intro s hs hu
  have hm : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  exact newton_commuting_remainder A.a_pos hSmall hz hc (hY.le.trans (centre_bound_le c a))
    hs (hu.trans (by linarith only [hm]))

end QG.Scalar.Fields
