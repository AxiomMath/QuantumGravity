import QG.Scalar.Scattering.DatedPackets.DatedColourProduct
import QG.Scalar.Scattering.DatedPackets.DatedColourSingle

/-! Taylor estimates for the physical chronological product on the
same two filtered spectra. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

open Finset

/-- Each colour contributes its own degree, with one exponent loss
for the entire ordered pair. -/
theorem DatedRotation.pair (h : DatedRotation x S Z Γ) (n d i j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, DatedDegree S n d v → boundedEnergy x (c.hbar * (1/L)) v →
      let y := datedColourPair c Γ i j v
      DatedDegree S n (d+i+j) y ∧ boundedEnergy x (c.hbar * L ^ (-1+ε)) y ∧
        ‖y‖ ≤ (L ^ (-1+ε))^(i+j) * ‖v‖ := by
  obtain ⟨η,hη,hpos,hr⟩ := datedScale_pair hε
  filter_upwards [(h.step 0).term n d i hη,
    (tendsto_rpow_atTop hpos).eventually ((h.step 1).term n (d+i) j hη),
    eventually_ge_atTop (1 : ℝ)] with L h0 h1 hL v hv hE
  obtain ⟨he,hb,ht⟩ := hr L hL
  have hL' : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hd,he',hn⟩ := h0 v hv hE
  rw [he] at h1
  obtain ⟨hd₁,he₁,hn₁⟩ := h1 _ hd he'
  refine ⟨hd₁,boundedEnergy_mono (mul_le_mul_of_nonneg_left ht c.quantum.le) he₁,hn₁.trans ?_⟩
  rw [Nat.add_comm i j, pow_add, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht j)
    (hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb i)
      (norm_nonneg _))) (norm_nonneg _) (by positivity)

/-- At fixed total degree there are k+1 possible first omissions in
the second colour, plus the one in the first. Unitarity pays the latter. -/
theorem DatedRotation.remainder (h : DatedRotation x S Z Γ) (n d k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, DatedDegree S n d v → boundedEnergy x (c.hbar * (1/L)) v →
      ‖Z v - datedColourSum c Γ k v‖ ≤ ((k : ℝ)+2) * ((L ^ (-1+ε))^(k+1) * ‖v‖) := by
  obtain ⟨V,hZ,hs⟩ := h.stone
  obtain ⟨η,hη,hpos,hr⟩ := datedScale_pair hε
  let I := range (k+1)
  filter_upwards [(h.step 0).remainder (hs 0) (n+d) k hε,
    (eventually_all_finset I).mpr (fun i _ => (h.step 0).term n d i hη),
    (tendsto_rpow_atTop hpos).eventually ((eventually_all_finset I).mpr
      (fun i _ => (h.step 1).remainder (hs 1) (n+(d+i)) (k-i) hη)),
    eventually_ge_atTop (1 : ℝ)] with L h0 hterms h1 hL v hv hE
  let u (i : ℕ) := datedColourTerm c (Γ 0) i v
  let y (i : ℕ) := ∑ j ∈ range (k-i+1), datedColourPair c Γ i j v
  let a := L ^ (-1+ε)
  let B := a^(k+1) * ‖v‖
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ a := Real.rpow_nonneg hL'.le _
  obtain ⟨he,hb,ht⟩ := hr L hL
  have herror (i : ℕ) (hi : i ∈ I) : ‖V 1 1 (u i) - y i‖ ≤ B := by
    obtain ⟨hd,he',hn⟩ := hterms i hi v hv hE
    have hh := h1 i hi
    rw [he] at hh
    have hik := mem_range.mp hi
    refine (hh _ hd.low he').trans ?_
    calc
      _ ≤ a^(k-i+1) * (a^i * ‖v‖) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) ht _)
          (hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb i)
            (norm_nonneg _))) (norm_nonneg _) (pow_nonneg ha _)
      _ = B := by rw [← mul_assoc, ← pow_add, show k-i+1+i = k+1 by omega]
  have ht₀ : ‖Z v - V 1 1 (∑ i ∈ I, u i)‖ ≤ B := by
    rw [hZ, LinearIsometryEquiv.trans_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h0 v hv.low hE
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V 1 1 (∑ i ∈ I, u i)) _).trans ?_
  change _ ≤ ((k : ℝ)+2) * B
  calc
    _ ≤ B + ∑ _i ∈ I, B := by
      refine add_le_add ht₀ ?_
      change ‖V 1 1 (∑ i ∈ I, u i) - ∑ i ∈ I, y i‖ ≤ _
      rw [map_sum, ← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum herror)
    _ = _ := by rw [sum_const, nsmul_eq_mul, show I.card = k+1 from card_range _, Nat.cast_add,
        Nat.cast_one]; ring

end QG.Scalar.Scattering
