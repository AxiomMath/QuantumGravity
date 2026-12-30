import QG.Scalar.Dynamics.Radiation.SoftModes.PowerComparison
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders

/-! Composition and phase invariance of the joint graph and norm price. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open private cis_add_angle cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem powerComparison_phase {U U' V V' : ℕ → Unitary x.H x.H} {θ : ℕ → ℝ}
    (h : PowerComparison x L b U V)
    (hU : ∀ᶠ n in atTop, ∀ u, U n u = cis (θ n) • U' n u)
    (hV : ∀ᶠ n in atTop, ∀ u, V n u = V' n u) : PowerComparison x L b U' V' := by
  constructor
  · intro m hm ξ hξ
    obtain ⟨k,hk,hBound⟩ := h.graph m hm ξ hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hU,hBound] with n hU hBound
    intro R hR hRange u D hNorm hu
    have h := hBound hR hRange hNorm hu
    rw [hU] at h
    simpa only [smul_smul,cis_neg_mul,one_smul] using graphBound_cis (-(θ n)) h
  · obtain ⟨γ,hPrice⟩ := h.price
    refine ⟨fun n => γ n - θ n,?_⟩
    intro ξ hξ
    obtain ⟨k,hk,hBound⟩ := hPrice ξ hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hU,hV,hBound] with n hU hV hBound
    intro R hR hRange u D hNorm hu
    have h := hBound hR hRange hNorm hu
    have hAngle : cis (γ n) = cis (θ n) * cis (γ n - θ n) := by
      rw [← cis_add_angle]
      congr 1
      ring
    rw [hU,hV,hAngle, ← smul_smul, ← smul_sub, norm_smul,
      show ‖cis (θ n)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul] at h
    exact h

theorem PowerComparison.congr {U U' V V' : ℕ → Unitary x.H x.H} (h : PowerComparison x L b U V)
    (hU : ∀ᶠ n in atTop, ∀ u, U n u = U' n u)
    (hV : ∀ᶠ n in atTop, ∀ u, V n u = V' n u) : PowerComparison x L b U' V' :=
  powerComparison_phase (θ := fun _ => 0) h (hU.mono fun _ hn u => by simp [cis,hn u]) hV

set_option maxHeartbeats 2200000 in
/-- In a composition the second price is taken at the reached vector
of the first actual map. The reference only enters the norm comparison. -/
theorem PowerComparison.trans {U₁ U₂ V₁ V₂ : ℕ → Unitary x.H x.H} (hL : Tendsto L atTop atTop)
    (h₁ : PowerComparison x L b U₁ V₁) (h₂ : PowerComparison x L b U₂ V₂) :
    PowerComparison x L b (fun n => (U₁ n).trans (U₂ n)) (fun n => (V₁ n).trans (V₂ n)) := by
  refine ⟨h₁.graph.trans hL h₂.graph,?_⟩
  obtain ⟨γ₁,hPrice₁⟩ := h₁.price
  obtain ⟨γ₂,hPrice₂⟩ := h₂.price
  refine ⟨fun n => γ₁ n + γ₂ n,?_⟩
  intro ξ hξ
  have hε : 0 < ξ/3 := div_pos hξ (by norm_num)
  obtain ⟨k₁,hk₁,hNorm₁⟩ := hPrice₁ (ξ/3) hε
  obtain ⟨k₂,hk₂,hNorm₂⟩ := hPrice₂ (ξ/3) hε
  obtain ⟨j,_,hGraph₁⟩ := h₁.graph k₂ hk₂ (ξ/3) hε
  let k := max k₁ j
  refine ⟨k,hk₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hNorm₁,hNorm₂,hGraph₁,
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop 4] with n hn hNorm₁ hNorm₂ hGraph₁ hGrow
  intro R hR hRange u D hNorm hu
  have hD : 0 ≤ D := (norm_nonneg u).trans hNorm
  have hP : 0 ≤ (L n)^(ξ/3) := Real.rpow_nonneg (zero_le_one.trans hn) _
  have hLarge : 1 ≤ (L n)^(ξ/3) := Real.one_le_rpow hn hε.le
  have hInNorm : ‖u‖ ≤ 2*D := hNorm.trans (le_mul_of_one_le_left hD (by norm_num))
  have hIn (p : ℕ) (hp : p ≤ k) : x.F.energy.graphBound p u ((2*D)*R^p) := by
    have he := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hu
      (p := (p : ℝ)) (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rwa [Real.rpow_natCast] at he
  have hGraph := hGraph₁ hR (hRange.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)))
    hInNorm (hIn j (le_max_right _ _))
  have hMidNorm : ‖U₁ n u‖ ≤ (L n)^(ξ/3)*(2*D) := by
    rw [LinearIsometryEquiv.norm_map]
    exact hInNorm.trans (le_mul_of_one_le_left (by positivity) hLarge)
  have hA := hNorm₁ hR hRange hInNorm (hIn k₁ (le_max_left _ _))
  have hB := hNorm₂ hR hRange hMidNorm hGraph
  let a := U₂ n (U₁ n u) - cis (γ₂ n) • V₂ n (U₁ n u)
  let z := cis (γ₂ n) • V₂ n (U₁ n u - cis (γ₁ n) • V₁ n u)
  have hSum : a + z = U₂ n (U₁ n u) - cis (γ₁ n + γ₂ n) • V₂ n (V₁ n u) := by
    dsimp only [a,z]
    rw [map_sub,map_smul,smul_sub,smul_smul,cis_add_angle,mul_comm (cis (γ₂ n))]
    abel
  have hZ : ‖z‖ = ‖U₁ n u - cis (γ₁ n) • V₁ n u‖ := by
    dsimp only [z]
    rw [norm_smul,show ‖cis (γ₂ n)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul,
      LinearIsometryEquiv.norm_map]
  let P := (L n)^(ξ/3)
  let E := |b n| * R + (L n)⁻¹
  have hE : 0 ≤ E := by unfold E; positivity [zero_le_one.trans hR,zero_le_one.trans hn]
  have hGrow' : 4 ≤ P := hGrow
  have hPprice : 4*P^2 ≤ (L n)^ξ := calc
    _ ≤ P*P^2 := mul_le_mul_of_nonneg_right hGrow' (sq_nonneg P)
    _ = (L n)^ξ := by
      dsimp only [P]
      rw [pow_two, ← Real.rpow_add (zero_lt_one.trans_le hn), ← Real.rpow_add (zero_lt_one.trans_le hn)]
      congr 1
      ring
  change ‖U₂ n (U₁ n u) - cis (γ₁ n + γ₂ n) • V₂ n (V₁ n u)‖ ≤ (L n)^ξ*E*D
  rw [← hSum]
  calc
    ‖a+z‖ ≤ ‖a‖ + ‖z‖ := norm_add_le _ _
    _ ≤ P*E*(P*(2*D)) + P*E*(2*D) := add_le_add hB (hZ.trans_le hA)
    _ ≤ P*E*(P*(2*D)) + P*E*(P*(2*D)) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by norm_num) hD) hLarge)
        (mul_nonneg hP hE))
    _ = (4*P^2)*E*D := by ring
    _ ≤ (L n)^ξ*E*D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPprice hE) hD

theorem PowerTransfer.trans {S : Sectors x.H} {a g z : ℕ → Amp}
    {U₁ U₂ V₁ V₂ : ℕ → Unitary x.H x.H} (hL : Tendsto L atTop atTop)
    (h₁ : PowerTransfer x S L b a g U₁ V₁) (h₂ : PowerTransfer x S L b g z U₂ V₂) :
    PowerTransfer x S L b a z (fun n => (U₁ n).trans (U₂ n)) (fun n => (V₁ n).trans (V₂ n)) := by
  apply (PowerComparison.trans hL h₁ h₂).congr _ (Eventually.of_forall fun _ _ => rfl)
  exact Eventually.of_forall fun n u => by
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

theorem PowerTransfer.congr {S : Sectors x.H} {a a' g g' : ℕ → Amp}
    {U U' V V' : ℕ → Unitary x.H x.H} {θ : ℕ → ℝ} (h : PowerTransfer x S L b a g U V)
    (ha : a =ᶠ[atTop] a') (hg : g =ᶠ[atTop] g')
    (hU : ∀ᶠ n in atTop, ∀ u, U n u = cis (θ n) • U' n u)
    (hV : ∀ᶠ n in atTop, ∀ u, V n u = V' n u) : PowerTransfer x S L b a' g' U' V' := by
  apply powerComparison_phase (θ := θ) h _ hV
  filter_upwards [ha,hg,hU] with n ha hg hU
  intro u
  simp only [LinearIsometryEquiv.trans_apply,ha,hg,hU,map_smul]

end QG.Scalar.Dynamics.Radiation
