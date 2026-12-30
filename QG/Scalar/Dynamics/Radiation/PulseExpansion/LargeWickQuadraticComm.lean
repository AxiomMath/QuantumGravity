import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBands
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticCommOscillation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSpectralBlock
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffAssembly

/-! Clipped homogeneous powers commute with finite-transfer quadratic columns
up to one weighted graph term, uniformly in the clipping height. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private wickClip wickOscConstant wickClip_monotone wickClip_symbol
  wickClip_nonneg wickClip_bin_oscillation
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticCommOscillation
open private pulse_bin_bound pulse_bin_gap pulse_bin_domain
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickBands
open private wickVertexDyadic_nonnegativeWindow
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOutputGraph
open private pulse_contact_truncation from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickContact
open private bbSub boundedAdd boundedSub boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants} {S : Sectors H}

private theorem pulseWick_clipped_borel (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    IsBoundedBorel (wickVertexDyadic_homogeneousCut (q : ℝ) M) := by
  simpa only [max_eq_right hM] using
    wickVertexDyadic_homogeneousCut_borel (Nat.cast_nonneg (α := ℝ) q) M

private theorem pulseWick_clipped_self (E : Spectrum H) (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (E.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M)).adjoint =
      E.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M) := by
  rw [boundedAdj E (pulseWick_clipped_borel q hM)]
  congr 1
  funext x
  rw [Pi.star_apply, wickClip_symbol, Complex.star_def, Complex.conj_ofReal]

private theorem pulseWick_bounded_constant (E : Spectrum H) (a : ℂ) (u : H.E) :
    E.bounded (fun _ => a) u = a • u := by
  rw [show (fun _ : ℝ => a) = a • (1 : ℝ → ℂ) by ext; simp, boundedSmul E _ bbOne, boundedOne]

private theorem pulseWick_sub_multiplier (E : Spectrum H) {g : ℝ → ℂ}
    (hg : IsBoundedBorel g) {J : Set ℝ} (hJ : MeasurableSet J) {α L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ J, ‖g e - (α : ℂ)‖ ≤ L) {u : H.E} (hu : E.P J u = u) :
    ‖E.bounded g u - (α : ℂ) • u‖ ≤ L * ‖u‖ := by
  have hgb := bbSub hg (bbConst (X := ℝ) (α : ℂ))
  rw [← pulseWick_bounded_constant E (α : ℂ) u, ← boundedSub E hg (bbConst _)]
  exact wickVertexDyadic_norm_on_event E hJ hgb hL h hu

private theorem pulseWick_clip_lower (E : Spectrum H) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {J : Set ℝ} (hJ : MeasurableSet J) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (hLower : ∀ e ∈ J, β ≤ σ + wickClip q M e) (v : H.E) :
    β * ‖E.P J v‖ ≤
      ‖E.P J ((σ : ℂ) • v + E.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M) v)‖ := by
  let g := wickVertexDyadic_homogeneousCut (q : ℝ) M
  let k : ℝ → ℂ := fun _ => (σ : ℂ)
  have hg : IsBoundedBorel g := pulseWick_clipped_borel q hM
  have hk : IsBoundedBorel k := bbConst _
  have hB : IsBoundedBorel (k+g) := bbAdd hk hg
  have hSupp : ∀ᵐ e ∂E.law (E.P J v), e ∈ J := by
    rw [projLaw E hJ]
    exact ae_restrict_mem hJ
  have hDom : ∀ᵐ e ∂E.law (E.P J v), ‖(β : ℂ)‖ ≤ 1 * ‖(k+g) e‖ := by
    filter_upwards [hSupp] with e he
    simp only [Pi.add_apply, k, g, wickClip_symbol, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg hβ, one_mul]
    rw [Real.norm_of_nonneg (add_nonneg hσ (wickClip_nonneg q hM _))]
    exact hLower e he
  obtain ⟨z, hz, hzN⟩ := graphOfDomination (bbConst (X := ℝ) (β : ℂ)).1 hB.1
    (graphBounded E hB (E.P J v)) zero_le_one hDom
  rw [graphUnique hz (graphBounded E (bbConst _) (E.P J v)), pulseWick_bounded_constant,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ, one_mul, boundedAdd E hk hg,
    pulseWick_bounded_constant] at hzN
  rw [map_add, map_smul, wickVertexDyadic_event_multiplier E hJ hg]
  exact hzN

private def pulseWick_multiplierGraph (S : Sectors H) (c : Constants) {g : ℝ → ℂ}
    (hg : IsBoundedBorel g) :
    (idealColourEnergyPower S c).domain →ₗ[ℂ] (idealColourEnergyPower S c).domain :=
  let E := (S.fock c.hbar).energy
  let A := idealColourEnergyPower S c
  LinearMap.codRestrict A.domain ((E.bounded g).toLinearMap.comp A.domain.subtype)
    (fun v => (boundedPreserves (powerMeas 253) hg (show Graph (E.power 253) (v : H.E) (A v)
      from ⟨v.property, rfl⟩)).1)

private theorem pulseWick_comm_cap_form
    (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E)
    {r d a C : ℝ} (hr : 0 < r) (hd : 1 ≤ d) (ha : a < d/r) (hC : 0 ≤ C)
    (hSym : ∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ)
    (hTrans : ∀ t : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic t) v = (v : H.E) →
      (S.fock c.hbar).energy.P (Iic (t+a)) (Q v) = Q v)
    (hCap : ∀ t : ℝ, 1 ≤ t → ∀ v : (idealColourEnergyPower S c).domain,
      (S.fock c.hbar).energy.P (Iic (t/r)) v = (v : H.E) → ‖Q v‖ ≤ C*t*‖(v : H.E)‖)
    (q : ℕ) (hq : 1 ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (D : ℝ) (V : (idealColourEnergyPower S c).domain) (v u : H.E)
    (hV : (V : H.E) = (S.fock c.hbar).energy.P (Iic D) v) :
    let E := (S.fock c.hbar).energy
    let W := E.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M)
    let W₀ := pulseWick_multiplierGraph S c (pulseWick_clipped_borel q hM)
    ‖⟪E.P (Iic D) u, W (Q V) - Q (W₀ V)⟫_ℂ‖ ≤
      (6*d*wickOscConstant q d) * C * (‖u‖ * ((r⁻¹)^q * ‖v‖ + ‖W v‖)) := by
  intro E W W₀
  let w := d/r
  let σ : ℝ := (r⁻¹)^q
  let Z := (σ : ℂ) • v + W v
  let K := wickOscConstant q d
  have hK : 0 ≤ K := by unfold K wickOscConstant; positivity
  have hw : 0 < w := div_pos (zero_lt_one.trans_le hd) hr
  let g := wickVertexDyadic_homogeneousCut (q : ℝ) M
  have hg : IsBoundedBorel g := pulseWick_clipped_borel q hM
  have hSelf : W.adjoint = W := pulseWick_clipped_self E q hM
  obtain ⟨m, hm⟩ := exists_nat_gt (D/w)
  have hmW : D < w*m := by simpa only [mul_comm] using (div_lt_iff₀ hw).mp hm
  let s := Finset.range m
  let J (j : ℕ) := wickVertexDyadic_energyBin w 0 D j
  let P (j : ℕ) := E.P (J j)
  let U (j : ℕ) (x : H.E) : (idealColourEnergyPower S c).domain :=
    ⟨P j x, pulse_bin_domain S c hw j x⟩
  let edge (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1
  let α (j : ℕ) := wickClip q M (w*j)
  let β (j : ℕ) := if j = 0 then σ else α j
  let η (j : ℕ) := (K / (j+1:ℝ)) * β j
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hProj (j : ℕ) (x : H.E) : P j (P j x) = P j x := by
    change (E.P (J j) * E.P (J j)) x = _
    rw [← E.inter _ _ (hJ j) (hJ j), inter_self]
  have hComm (j : ℕ) (x : H.E) : P j (W x) = W (P j x) :=
    wickVertexDyadic_event_multiplier E (hJ j) hg x
  have hSum (x : H.E) : ∑ j ∈ s, P j x = E.P (Iic D) x := by
    rw [wickVertexDyadic_nonnegativeWindow E (S.energyScale c.quantum).nonnegative]
    exact (wickVertexDyadic_energyBin_resolution E hw (le_refl 0) hmW x).1
  have hSumV : ∑ j ∈ s, U j v = V := by
    apply Subtype.ext
    rw [Submodule.coe_sum, hV]
    exact hSum v
  have hSumW : ∑ j ∈ s, U j (W v) = W₀ V := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ j ∈ s, P j (W v) = W (V : H.E)
    rw [hSum, hV, wickVertexDyadic_event_multiplier E measurableSet_Iic hg]
  have hBessel (x : H.E) : Real.sqrt (∑ j ∈ s, ‖P j x‖^2) ≤ ‖x‖ := by
    rw [(wickVertexDyadic_energyBin_resolution E hw (le_refl 0) hmW x).2,
      Real.sqrt_sq (norm_nonneg _)]
    exact (fromSpectral E).toEvents.contract measurableSet_Icc _
  have hZero (i j : ℕ) (hij : ¬edge i j) (x y : H.E) : ⟪P i x, Q (U j y)⟫_ℂ = 0 := by
    have hg' {i j : ℕ} (hi : j+1 < i) (x y : H.E) : ⟪P i x, Q (U j y)⟫_ℂ = 0 :=
      pulse_bin_gap E hw ha hi (hTrans _ _ (pulse_bin_bound E j y)) x
    rcases not_and_or.mp hij with hi | hj
    · exact hg' (lt_of_not_ge hi) x y
    · change ⟪(U i x : H.E), Q (U j y)⟫_ℂ = 0
      rw [← hSym, ← inner_conj_symm]
      change conj ⟪P j y, Q (U i x)⟫_ℂ = 0
      rw [hg' (lt_of_not_ge hj), map_zero]
  have hβ (j : ℕ) : 0 ≤ β j := by
    by_cases h : j = 0
    · simpa [β, h] using (show 0 ≤ σ by positivity)
    · simpa [β, h] using wickClip_nonneg q hM (w*j)
  have hOsc (j k : ℕ) (hkj : edge k j) (x : H.E) :
      ‖W (P k x) - (α j : ℂ) • P k x‖ ≤ η j * ‖P k x‖ := by
    apply pulseWick_sub_multiplier E hg (hJ k) (by unfold η; positivity [hβ j]) _ (hProj k x)
    intro e he
    have he₀ : 0 ≤ e := he.1.1
    have heL : w*((j:ℝ)-1) ≤ e := by
      have hk : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hkj.2
      exact (mul_le_mul_of_nonneg_left (by linarith) hw.le).trans he.2.1
    have heU : e ≤ w*((j:ℝ)+2) := by
      have hk : (k:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hkj.1
      exact he.2.2.le.trans (mul_le_mul_of_nonneg_left (by linarith) hw.le)
    change ‖wickVertexDyadic_homogeneousCut (q : ℝ) M e - (α j : ℂ)‖ ≤ η j
    rw [wickClip_symbol, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact wickClip_bin_oscillation q hq hr hd hM j he₀ heL heU
  have hLow (j : ℕ) : β j * ‖P j v‖ ≤ ‖P j Z‖ := by
    apply pulseWick_clip_lower E q hM (hJ j) (by positivity) (hβ j) _ v
    intro e he
    by_cases hj : j = 0
    · simp only [β, ite_eq_left hj]
      exact le_add_of_nonneg_right (wickClip_nonneg q hM e)
    · simp only [β, ite_eq_right hj]
      exact (wickClip_monotone (by positivity : 0 ≤ w*j) he.2.1).trans
        (le_add_of_nonneg_left (by positivity : 0 ≤ σ))
  have hLocal (j : ℕ) (x : H.E) :
      ‖Q (U j x)‖ ≤ C*(d*(j+1:ℝ))*‖P j x‖ := by
    apply hCap _ (one_le_mul_of_one_le_of_one_le hd (by simp))
    rw [show d*(j+1:ℝ)/r = w*(j+1:ℝ) by simp only [w, div_mul_eq_mul_div]]
    exact pulse_bin_bound E j x
  let F (i j : ℕ) := ⟪P i u, W (Q (U j v)) - Q (U j (W v))⟫_ℂ
  have hF (i j : ℕ) : F i j =
      ⟪P i (W u), Q (U j v)⟫_ℂ - ⟪P i u, Q (U j (W v))⟫_ℂ := by
    unfold F
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hSelf, ← hComm]
  have hFZero (i j : ℕ) (hij : ¬edge i j) : F i j = 0 := by
    rw [hF, hZero i j hij, hZero i j hij, sub_zero]
  have hFBound (i j : ℕ) (hij : edge i j) :
      ‖F i j‖ ≤ (2*C*d*K) * (‖P i u‖ * ‖P j Z‖) := by
    let X := W (P i u) - (α j : ℂ) • P i u
    let Y := U j (W v - (α j : ℂ) • v)
    have hY : (Y : H.E) = W (P j v) - (α j : ℂ) • P j v := by
      change P j (W v - (α j : ℂ) • v) = _
      rw [map_sub, map_smul, hComm]
    have hYsplit : Y = U j (W v) - (α j : ℂ) • U j v := by
      apply Subtype.ext
      change P j (W v - (α j : ℂ) • v) = P j (W v) - (α j : ℂ) • P j v
      rw [map_sub, map_smul]
    have hFsplit : F i j = ⟪X, Q (U j v)⟫_ℂ - ⟪P i u, Q Y⟫_ℂ := by
      rw [hF, hComm, hYsplit, map_sub, map_smul]
      simp only [X, inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
        Complex.conj_ofReal]
      abel
    have hX := hOsc j i hij u
    have hYnorm : ‖(Y : H.E)‖ ≤ η j * ‖P j v‖ := by
      rw [hY]
      exact hOsc j j ⟨by omega, by omega⟩ v
    have hYQ : ‖Q Y‖ ≤ C*(d*(j+1:ℝ))*(η j * ‖P j v‖) :=
      (hLocal j _).trans (mul_le_mul_of_nonneg_left hYnorm (by positivity))
    have hPay : (j+1:ℝ) * η j * ‖P j v‖ ≤ K*‖P j Z‖ := by
      unfold η
      rw [show (j+1:ℝ) * (K/(j+1:ℝ) * β j) * ‖P j v‖ = K * (β j * ‖P j v‖) by
        field_simp]
      exact mul_le_mul_of_nonneg_left (hLow j) hK
    rw [hFsplit]
    calc
      _ ≤ ‖X‖*‖Q (U j v)‖ + ‖P i u‖*‖Q Y‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ (η j*‖P i u‖)*(C*(d*(j+1:ℝ))*‖P j v‖) +
          ‖P i u‖*(C*(d*(j+1:ℝ))*(η j*‖P j v‖)) := by
        exact add_le_add (mul_le_mul hX (hLocal j v) (norm_nonneg _) (by positivity [hβ j]))
          (mul_le_mul_of_nonneg_left hYQ (norm_nonneg _))
      _ = (2*C*d*‖P i u‖) * ((j+1:ℝ)*η j*‖P j v‖) := by ring
      _ ≤ (2*C*d*‖P i u‖) * (K*‖P j Z‖) :=
        mul_le_mul_of_nonneg_left hPay (by positivity)
      _ = _ := by ring
  have hRow (i : ℕ) (_ : i ∈ s) : (s.filter (edge i)).card ≤ 3 := by
    simpa only [edge, and_comm] using wickVertexDyadic_energyBin_degree s i
  have hCol (j : ℕ) (_ : j ∈ s) : (s.filter (fun i => edge i j)).card ≤ 3 :=
    wickVertexDyadic_energyBin_degree s j
  rw [← hSum u, ← hSumW, ← hSumV, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib, sum_inner]
  simp_rw [inner_sum]
  apply (wickVertexDyadic_bandedSum s s edge 3
    (fun i hi => by convert hRow i hi using 1; rw [Finset.filter_congr_decidable])
    (fun j hj => by convert hCol j hj using 1; rw [Finset.filter_congr_decidable])
    F (fun i => ‖P i u‖) (fun j => ‖P j Z‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by positivity : 0 ≤ 2*C*d*K) (fun i _ j _ => hFZero i j)
    (fun i _ j _ => hFBound i j)).trans
  have hZ : ‖Z‖ ≤ σ*‖v‖ + ‖W v‖ := by
    unfold Z
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((3:ℝ)*(2*C*d*K)) * (‖u‖ * ‖Z‖) := by
      norm_num only [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hBessel u) (hBessel Z) (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)
    _ ≤ ((3:ℝ)*(2*C*d*K)) * (‖u‖ * (σ*‖v‖ + ‖W v‖)) := by gcongr
    _ = _ := by ring

/-- The clipped homogeneous energy commutator, uniformly in the clipping
height and in the shell radius. -/
theorem pulse_banded_clipped_commutator (q : ℕ) (hq : 1 ≤ q) (d : ℝ) (hd : 1 ≤ d) :
    ∃ K ≥ (0 : ℝ), ∀ {H : Hilbert} {c : Constants} {S : Sectors H}, ∀ (Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E),
      IdealColourGraphBound S c Q → ∀ {r a C : ℝ}, 0 < r → a < d/r → 0 ≤ C →
      (∀ u v : (idealColourEnergyPower S c).domain, ⟪Q u,(v:H.E)⟫_ℂ = ⟪(u:H.E),Q v⟫_ℂ) →
      (∀ t : ℝ, ∀ v : (idealColourEnergyPower S c).domain,
        (S.fock c.hbar).energy.P (Iic t) v = (v : H.E) →
        (S.fock c.hbar).energy.P (Iic (t+a)) (Q v) = Q v) →
      (∀ t : ℝ, 1 ≤ t → ∀ v : (idealColourEnergyPower S c).domain,
        (S.fock c.hbar).energy.P (Iic (t/r)) v = (v : H.E) → ‖Q v‖ ≤ C*t*‖(v : H.E)‖) →
      ∀ {M : ℝ}, 0 ≤ M → ∀ v : (idealColourEnergyPower S c).domain,
        let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) M)
        ∃ h : W v ∈ (idealColourEnergyPower S c).domain,
          ‖W (Q v) - Q ⟨W v,h⟩‖ ≤ K*C*((r⁻¹)^q * ‖(v : H.E)‖ + ‖W v‖) := by
  let K := 6*d*wickOscConstant q d
  refine ⟨K, by unfold K wickOscConstant; positivity, ?_⟩
  intro H c S Q hQ r a C hr ha hC hSym hTrans hCap M hM v W
  let E := (S.fock c.hbar).energy
  let W₀ := pulseWick_multiplierGraph S c (pulseWick_clipped_borel q hM)
  refine ⟨(W₀ v).property, ?_⟩
  change ‖W (Q v) - Q (W₀ v)‖ ≤ _
  let y := W (Q v) - Q (W₀ v)
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy, norm_zero]
    unfold K wickOscConstant
    positivity
  obtain ⟨V, hV, hVlim⟩ := hQ.truncation (fun n => n) tendsto_natCast_atTop_atTop v
  obtain ⟨U, hU, hUlim⟩ := hQ.truncation (fun n => n) tendsto_natCast_atTop_atTop (W₀ v)
  have hEq (n : ℕ) : U n = W₀ (V n) := by
    apply Subtype.ext
    rw [hU]
    change E.P (Iic (n:ℝ)) (W v) = W (V n : H.E)
    rw [hV, wickVertexDyadic_event_multiplier E measurableSet_Iic (pulseWick_clipped_borel q hM)]
  have hLim : Tendsto (fun n : ℕ => ⟪E.P (Iic (n : ℝ)) y, W (Q (V n)) - Q (W₀ (V n))⟫_ℂ)
      atTop (𝓝 ⟪y,y⟫_ℂ) := by
    simp_rw [← hEq]
    exact (pulse_contact_truncation E (fun n => n) tendsto_natCast_atTop_atTop y).inner
      (((W.continuous.tendsto (Q v)).comp hVlim).sub hUlim)
  have hPrice : ‖⟪y,y⟫_ℂ‖ ≤ K*C*(‖y‖*((r⁻¹)^q*‖(v : H.E)‖ + ‖W v‖)) :=
    le_of_tendsto hLim.norm (Eventually.of_forall fun n =>
      pulseWick_comm_cap_form Q hr hd ha hC hSym hTrans hCap q hq hM _ _ v y (hV n))
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at hPrice
  change ‖((‖y‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hPrice
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two] at hPrice
  change ‖y‖ ≤ _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  exact hPrice.trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
