import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! The signed wait on normalized free graphs. The forward and inverse
identifications each consume finitely many input orders. Free
propagation in between is isometric at every order and every time. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private energyMap_wait undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {U V : Unitary x.H x.H}

private theorem ComovingPrice.through (hU : ComovingPrice x U) (m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L R M : ℝ}, 1 ≤ R → R ≤ L → 0 ≤ M →
      ∀ {v : x.H.E}, (∀ j : ℕ, j ≤ k → x.F.energy.graphBound j v (R^j * M)) →
      ∀ i : ℕ, i ≤ m →
        x.F.energy.graphBound i ((x.F.scaling L).symm (U (x.F.scaling L v))) (R^i * (C*M)) := by
  choose p hp D hD h using hU
  let I := Finset.range (m+1)
  let k := I.sup p
  let C := ∑ j ∈ I, D j
  have hI (i : ℕ) (hi : i ≤ m) : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hk (i : ℕ) (hi : i ≤ m) : p i ≤ k := Finset.le_sup (f := p) (hI i hi)
  have hC (i : ℕ) (hi : i ≤ m) : D i ≤ C :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hD j)) (hI i hi)
  refine ⟨k, (hp m).trans (hk m le_rfl), C, (hD m).trans (hC m le_rfl), ?_⟩
  intro L R M hR hRL hM v hv i hi
  exact bound_enlarge (h i hR hRL hM (v := v) (fun j hj => hv j (hj.trans (hk i hi))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC i hi) hM)
      (pow_nonneg (zero_le_one.trans hR) _))

theorem ComovingPrice.trans (hU : ComovingPrice x U) (hV : ComovingPrice x V) :
    ComovingPrice x (U.trans V) := by
  intro m
  obtain ⟨j, hj, D, hD, h₂⟩ := hV m
  obtain ⟨k, hk, C, hC, h₁⟩ := hU.through j
  refine ⟨k, hj.trans hk, D*C, one_le_mul_of_one_le_of_one_le hD hC, ?_⟩
  intro L R M hR hRL hM v hv
  have h := h₂ hR hRL (mul_nonneg (zero_le_one.trans hC) hM) (h₁ hR hRL hM hv)
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    mul_assoc] using h

theorem comoving_waits (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hForward : ComovingPrice x (x.J.trans x.energyMap))
    (hInverse : ComovingPrice x (x.J.trans x.energyMap).symm) :
    ComovingWaits x := by
  intro m
  obtain ⟨j, hj, D, hD, h₂⟩ := hInverse.through m
  obtain ⟨k, hk, C, hC, h₁⟩ := hForward.through j
  have hDC := one_le_mul_of_one_le_of_one_le hD hC
  refine ⟨k, hj.trans hk, D*C, hDC, ?_⟩
  intro L R M hR hRL t u hu
  have hL : 0 < L := zero_lt_one.trans_le (hR.trans hRL)
  let V := x.F.scaling L
  let v := V.symm (x.energyMap u)
  have hIn (i : ℕ) (hi : i ≤ j) : x.F.energy.graphBound i v (R^i * (C*M)) := by
    simpa only [v, V, cutEntry, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.apply_symm_apply] using h₁ hR hRL hu.1 hu.2 i hi
  have hFree (i : ℕ) (hi : i ≤ j) :
      x.F.energy.graphBound i (V.symm (x.energyMap (x.wait t u))) (R^i * (C*M)) := by
    have hDate : V.symm (x.energyMap (x.wait t u)) = x.F.free (t/L) v := by
      rw [energyMap_wait]
      simpa only [v, V, mul_div_cancel₀ _ hL.ne'] using
        undilate_free S hF hL (t/L) (x.energyMap u)
    obtain ⟨z, hz, hN⟩ := hIn i hi
    obtain ⟨hw, hNorm⟩ := response_free_energyGraph (x := x) i (t/L) hz
    rw [hDate]
    exact ⟨_, hw, hNorm.trans_le hN⟩
  refine ⟨mul_nonneg (zero_le_one.trans hDC) hu.1, fun i hi => ?_⟩
  have h := h₂ hR hRL (mul_nonneg (zero_le_one.trans hC) hu.1) hFree i hi
  simpa only [V, cutEntry, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply, mul_assoc] using h

end QG.Scalar.Fields
