import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingResidual
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInner

/-! Norm comparison through composition on the growing energy ball. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

/-- The leading map transports the order of the incident energy ball with any fixed loss. -/
def BroadTransport (x : Realized c) (L : ℕ → ℝ) (V : ℕ → Unitary x.H x.H) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ξ : ℝ, 0 < ξ → ∃ k : ℕ, m ≤ k ∧
    ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ (L n)^(41/100 : ℝ) →
      ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D → x.F.energy.graphBound k v (D*R^k) →
        x.F.energy.graphBound m (V n v) ((L n)^ξ*D*R^m)

/-- Only the leading unitary needs graph control for norm telescoping. -/
structure BroadComparison (x : Realized c) (L : ℕ → ℝ)
    (U V : ℕ → Unitary x.H x.H) : Prop where
  graph : BroadTransport x L V
  price : ∀ ξ : ℝ, 0 < ξ → ∃ k : ℕ, 1 ≤ k ∧
    ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ (L n)^(41/100 : ℝ) →
      ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D → x.F.energy.graphBound k v (D*R^k) →
        ‖U n v - V n v‖ ≤ (L n)^(-93/100+ξ : ℝ)*R^(3/2 : ℝ)*D

theorem BroadTransport.trans {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (hU : BroadTransport x L U) (hV : BroadTransport x L V) :
    BroadTransport x L (fun n => (U n).trans (V n)) := by
  intro m hm ξ hξ
  obtain ⟨j, hj, hV⟩ := hV m hm (ξ/2) (half_pos hξ)
  obtain ⟨k, hk, hU⟩ := hU j (hm.trans hj) (ξ/2) (half_pos hξ)
  refine ⟨k, hj.trans hk, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hU,hV] with n hn hU hV
  intro R hR hRange v D hD hv
  have hNorm : ‖U n v‖ ≤ (L n)^(ξ/2)*D := by
    rw [LinearIsometryEquiv.norm_map]
    exact hD.trans (le_mul_of_one_le_left ((norm_nonneg v).trans hD)
      (Real.one_le_rpow hn (half_pos hξ).le))
  have h := hV hR hRange hNorm (hU hR hRange hD hv)
  change x.F.energy.graphBound m (V n (U n v)) _
  convert h using 1
  calc
    (L n)^ξ*D*R^m = ((L n)^(ξ/2)*(L n)^(ξ/2))*D*R^m := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]
    _ = (L n)^(ξ/2)*((L n)^(ξ/2)*D)*R^m := by ring

theorem BroadComparison.congr {U U' V V' : ℕ → Unitary x.H x.H}
    (h : BroadComparison x L U V)
    (hU : ∀ᶠ n in atTop, ∀ v, U n v = U' n v)
    (hV : ∀ᶠ n in atTop, ∀ v, V n v = V' n v) : BroadComparison x L U' V' := by
  constructor
  · intro m hm ξ hξ
    obtain ⟨k,hk,hGraph⟩ := h.graph m hm ξ hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hV,hGraph] with n hV hGraph
    intro R hR hRange v D hD hv
    rw [← hV]
    exact hGraph hR hRange hD hv
  · intro ξ hξ
    obtain ⟨k,hk,hPrice⟩ := h.price ξ hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hU,hV,hPrice] with n hU hV hPrice
    intro R hR hRange v D hD hv
    rw [← hU,← hV]
    exact hPrice hR hRange hD hv

/-- The second comparison is priced on the first leading image. -/
theorem BroadComparison.trans {U₁ U₂ V₁ V₂ : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h₁ : BroadComparison x L U₁ V₁)
    (h₂ : BroadComparison x L U₂ V₂) :
    BroadComparison x L (fun n => (U₁ n).trans (U₂ n)) (fun n => (V₁ n).trans (V₂ n)) := by
  refine ⟨h₁.graph.trans hL h₂.graph,?_⟩
  intro ξ hξ
  have hε : 0 < ξ/3 := by positivity
  obtain ⟨k₁,hk₁,hPrice₁⟩ := h₁.price (ξ/3) hε
  obtain ⟨k₂,hk₂,hPrice₂⟩ := h₂.price (ξ/3) hε
  obtain ⟨j,_,hGraph₁⟩ := h₁.graph k₂ hk₂ (ξ/3) hε
  let k := max k₁ j
  refine ⟨k,hk₁.trans (le_max_left _ _),?_⟩
  have hGrowth := Tendsto.eventually_ge_atTop ((tendsto_rpow_atTop hε).comp hL) (4 : ℝ)
  filter_upwards [hL.eventually_ge_atTop 1,hPrice₁,hPrice₂,hGraph₁,hGrowth]
    with n hn hPrice₁ hPrice₂ hGraph₁ hGrowth
  intro R hR hRange v D hD hv
  have hl := zero_lt_one.trans_le hn
  have hD₀ := (norm_nonneg v).trans hD
  let P := (L n)^(ξ/3)
  let F := (L n)^(-93/100 : ℝ)
  let W := R^(3/2 : ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow hn hε.le
  have hF : 0 ≤ F := Real.rpow_nonneg hl.le _
  have hW : 0 ≤ W := Real.rpow_nonneg (zero_le_one.trans hR) _
  have hInputNorm : ‖v‖ ≤ 2*D := hD.trans (le_mul_of_one_le_left hD₀ (by norm_num))
  have hInput (p : ℕ) (hp : p ≤ k) : x.F.energy.graphBound p v (2*D*R^p) := by
    have h := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive
      hR hD hv (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rwa [Real.rpow_natCast] at h
  have hMidNorm : ‖V₁ n v‖ ≤ P*(2*D) := by
    rw [LinearIsometryEquiv.norm_map]
    exact hInputNorm.trans (le_mul_of_one_le_left (by positivity) hP)
  have hMid := hGraph₁ hR hRange hInputNorm (hInput j (le_max_right _ _))
  have hA := hPrice₁ hR hRange hInputNorm (hInput k₁ (le_max_left _ _))
  have hB := hPrice₂ hR hRange hMidNorm hMid
  have hRate : (L n)^(-93/100+ξ/3 : ℝ) = F*P := Real.rpow_add hl _ _
  rw [hRate] at hA hB
  have hAbsorb : 4*P^2 ≤ (L n)^ξ := by
    calc
      _ ≤ P*P^2 := mul_le_mul_of_nonneg_right hGrowth (sq_nonneg _)
      _ = _ := by
        dsimp only [P]
        rw [pow_two, ← Real.rpow_add hl, ← Real.rpow_add hl]
        congr 1
        ring
  change ‖U₂ n (U₁ n v) - V₂ n (V₁ n v)‖ ≤ _
  calc
    _ ≤ ‖U₂ n (U₁ n v) - U₂ n (V₁ n v)‖ + ‖U₂ n (V₁ n v) - V₂ n (V₁ n v)‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (U₂ n (U₁ n v)) (U₂ n (V₁ n v)) (V₂ n (V₁ n v))
    _ = ‖U₁ n v - V₁ n v‖ + ‖U₂ n (V₁ n v) - V₂ n (V₁ n v)‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ (F*P)*W*(2*D) + (F*P)*W*(P*(2*D)) := add_le_add hA hB
    _ ≤ (F*P)*W*(P*(2*D)) + (F*P)*W*(P*(2*D)) := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hP)
        (mul_nonneg (mul_nonneg hF (zero_le_one.trans hP)) hW)
    _ = F*(4*P^2)*W*D := by ring
    _ ≤ F*(L n)^ξ*W*D := by gcongr
    _ = _ := by dsimp only [F,W]; rw [← Real.rpow_add hl]

/-- Inverse comparison applies the forward estimate to the inverse leading image. -/
theorem BroadComparison.symm {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadComparison x L U V)
    (hInv : BroadTransport x L (fun n => (V n).symm)) :
    BroadComparison x L (fun n => (U n).symm) (fun n => (V n).symm) := by
  refine ⟨hInv,?_⟩
  intro ξ hξ
  obtain ⟨j,hj,hPrice⟩ := h.price (ξ/2) (half_pos hξ)
  obtain ⟨k,hk,hInv⟩ := hInv j hj (ξ/2) (half_pos hξ)
  refine ⟨k,hj.trans hk,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hPrice,hInv] with n hn hPrice hInv
  intro R hR hRange v D hD hv
  have hNorm : ‖(V n).symm v‖ ≤ (L n)^(ξ/2)*D := by
    rw [LinearIsometryEquiv.norm_map]
    exact hD.trans (le_mul_of_one_le_left ((norm_nonneg v).trans hD)
      (Real.one_le_rpow hn (half_pos hξ).le))
  have hBound := hPrice hR hRange hNorm (hInv hR hRange hD hv)
  calc
    _ = ‖U n ((U n).symm v - (V n).symm v)‖ := ((U n).norm_map _).symm
    _ = ‖v - U n ((V n).symm v)‖ := by rw [map_sub,LinearIsometryEquiv.apply_symm_apply]
    _ = ‖U n ((V n).symm v) - V n ((V n).symm v)‖ := by
      rw [LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    _ ≤ (L n)^(-93/100+ξ/2 : ℝ)*R^(3/2 : ℝ)*((L n)^(ξ/2)*D) := hBound
    _ = _ := by
      rw [show (L n)^(-93/100+ξ/2 : ℝ)*R^(3/2 : ℝ)*((L n)^(ξ/2)*D) =
          ((L n)^(-93/100+ξ/2 : ℝ)*(L n)^(ξ/2))*R^(3/2 : ℝ)*D by ring,
        ← Real.rpow_add (zero_lt_one.trans_le hn)]
      congr 3
      ring

private theorem broad_band_input {v : x.H.E} {R cap : ℝ} (hR : 1 ≤ R)
    (hv : rareReturnOutgoingBand x.F.energy v R cap) (k : ℕ) :
    x.F.energy.graphBound k v (((2 : ℝ)^k*‖v‖)*R^k) := by
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*R-1 :=
    hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨z,hz,hzN⟩ := positivePower_of_upper_support x.F.energy
    (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg k)
    (show 0 ≤ 2*R-1 by linarith) hCap
  refine ⟨z,hz,hzN.trans_eq ?_⟩
  rw [show 1+(2*R-1) = 2*R by ring,Real.rpow_natCast,mul_pow]
  ring

private theorem broad_transport_bands {V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadTransport x L V) (m : ℕ) :
    ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(41/100 : ℝ)) →
        x.F.energy.graphBound m (V n v) (|G n| *((2 : ℝ)^j)^m*‖v‖) := by
  let P (n : ℕ) (A : ℝ) := ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) → ∀ v,
    rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(41/100 : ℝ)) →
    x.F.energy.graphBound m (V n v) (A*((2 : ℝ)^j)^m*‖v‖)
  refine subpower_of_eventual_prices hL P ?_ ?_
  · exact Eventually.of_forall fun n A C _ hAC hA j hj v hv => by
      obtain ⟨z,hz,hzN⟩ := hA j hj v hv
      exact ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAC (by positivity)) (norm_nonneg _))⟩
  intro ξ hξ
  let q := max 1 m
  have hq : 1 ≤ q := le_max_left _ _
  have hmq : (m : ℝ) ≤ q := by exact_mod_cast le_max_right 1 m
  obtain ⟨k,_,hGraph⟩ := h q hq ξ hξ
  refine ⟨2*(2 : ℝ)^k,by positivity,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hGraph] with n hn hGraph
  intro j hj v hv
  let R := (2 : ℝ)^j
  let D := (2 : ℝ)^k*‖v‖
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hD : ‖v‖ ≤ D := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have hTop := hGraph hR hj hD (broad_band_input hR hv k)
  have hNorm : ‖V n v‖ ≤ (L n)^ξ*D := by
    rw [LinearIsometryEquiv.norm_map]
    exact hD.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hD) (Real.one_le_rpow hn hξ.le))
  obtain ⟨y,hy,hyN⟩ := softBall_intermediate x.F.energy
    (freeOrbit x.F c.quantum).positive hR hNorm hTop (Nat.cast_nonneg m) hmq
  refine ⟨y,hy,hyN.trans_eq ?_⟩
  change 2*((L n)^ξ*D)*R^(m : ℝ) = (2*(2 : ℝ)^k*(L n)^ξ)*R^m*‖v‖
  rw [Real.rpow_natCast]
  dsimp only [D]
  ring

/-- A common subpower coefficient controls every retained band at each graph order. -/
theorem BroadComparison.bands {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadComparison x L U V) :
    ∀ m : ℕ, ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(41/100 : ℝ)) →
        let R := (2 : ℝ)^j
        ‖U n v - V n v‖ ≤ (L n)^(-(9/10 : ℝ))*R^(3/2 : ℝ)*‖v‖ ∧
          x.F.energy.graphBound m (V n v) (|G n| *R^m*‖v‖) := by
  intro m
  obtain ⟨G,hG,hGraph⟩ := broad_transport_bands hL h.graph m
  obtain ⟨k,_,hPrice⟩ := h.price (1/100) (by norm_num)
  have hGrowth := Tendsto.eventually_ge_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/50)).comp hL) ((2 : ℝ)^k)
  refine ⟨G,hG,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hGraph,hPrice,hGrowth] with n hn hGraph hPrice hGrowth
  intro j hj v hv
  let R := (2 : ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hD : ‖v‖ ≤ (2 : ℝ)^k*‖v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have hBound := hPrice hR hj hD (broad_band_input hR hv k)
  refine ⟨hBound.trans ?_,hGraph j hj v hv⟩
  change (2 : ℝ)^k ≤ (L n)^(1/50 : ℝ) at hGrowth
  calc
    _ = ((L n)^(-93/100+1/100 : ℝ)*(2 : ℝ)^k)*R^(3/2 : ℝ)*‖v‖ := by ring
    _ ≤ ((L n)^(-93/100+1/100 : ℝ)*(L n)^(1/50 : ℝ))*R^(3/2 : ℝ)*‖v‖ := by gcongr
    _ = _ := by dsimp only [R]; rw [← Real.rpow_add (zero_lt_one.trans_le hn)]; norm_num

end QG.Scalar.Dynamics.Radiation
