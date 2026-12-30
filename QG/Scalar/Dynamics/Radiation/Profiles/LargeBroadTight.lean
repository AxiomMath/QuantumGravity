import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadApprox

/-! Broad input approximation with an energy ceiling close to the incident radius. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

set_option autoImplicit false

/-- A single core approximation preserves all incident bounds, has rapid
norm error, and fits inside the incident radius times a slowly growing factor. -/
theorem BroadInputs.tight {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∃ (a : ℕ → ℝ) (u : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy),
      (∀ᶠ n in atTop, 1 ≤ a n ∧ boundedEnergy (base c) (R n * a n) (u n).val ∧ ‖(u n).val‖ ≤ D n) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, a n^k ≤ L n) ∧
      BroadInputs (base c) L R D (fun n => (u n).val) ∧
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - (u n).val‖ ≤ L n^(-p) * D n := by
  classical
  let E := (completedSectors.fock c.hbar).energy
  let Ready (n k : ℕ) := E.graphBound (k^2 : ℕ) (v n) (2 * D n * (R n)^(k^2))
  have hReady (k : ℕ) : ∀ᶠ n in atTop, Ready n k := h.2 (k^2)
  let j (n : ℕ) := Nat.findGreatest (Ready n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k, hReady k] with n hn hAvail
    exact Nat.le_findGreatest hn hAvail
  have hSelected : ∀ᶠ n in atTop, Ready n (j n) :=
    (hReady 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  let a (n : ℕ) := (L n)^(1 / (j n : ℝ))
  choose u hu huNorm huGraph using fun n => broad_core_cut c (T := R n * a n) (v n)
  refine ⟨a, u, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [hL.eventually_ge_atTop 1, h.1] with n hl hInput
    refine ⟨Real.one_le_rpow hl (by positivity), ?_, (huNorm n).trans hInput.2.2⟩
    rw [hu n]
    change (E.P (Iic (R n * a n)) * E.P (Iic (R n * a n))) (v n) = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  · intro k
    filter_upwards [hL.eventually_ge_atTop 1, hj.eventually_ge_atTop (max 1 k)] with n hl hn
    have hJpos : 0 < (j n : ℝ) :=
      Nat.cast_pos.mpr ((le_max_left 1 k).trans hn)
    have hK : (k : ℝ) ≤ (j n : ℝ) := Nat.cast_le.mpr ((le_max_right 1 k).trans hn)
    calc
      _ = (L n)^((1 / (j n : ℝ)) * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hl)]
      _ ≤ (L n)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by
        rw [one_div, inv_mul_eq_div]
        exact (div_le_one hJpos).mpr hK)
      _ = _ := Real.rpow_one _
  · exact h.1.mono fun n ⟨hR, hRad, hv⟩ => ⟨hR, hRad, (huNorm n).trans hv⟩
  · intro m
    exact (h.2 m).mono fun n hn => huGraph n m hn
  · intro p hp
    obtain ⟨k, hk⟩ := exists_nat_ge (p+1)
    filter_upwards [hL.eventually_ge_atTop 2, h.1, hSelected, hj.eventually_ge_atTop k]
      with n hn hInput hMoment hOrder
    obtain ⟨hR, _, hNorm⟩ := hInput
    obtain ⟨z, hz, hzNorm⟩ := hMoment
    let l := L n
    let q := j n
    let m := q^2
    let t := R n * a n
    have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
    have hlpos := zero_lt_one.trans_le hl
    have hRpos := zero_lt_one.trans_le hR
    have hJ : p+1 ≤ (q : ℝ) := hk.trans (Nat.cast_le.mpr hOrder)
    have hJpos : 0 < (q : ℝ) := by linarith
    have ht : 0 < t := mul_pos hRpos (Real.rpow_pos_of_pos hlpos _)
    have hD := (norm_nonneg _).trans hNorm
    have hSplit : v n - (u n).val = E.P (Ioi t) (v n) := by
      rw [hu n]
      apply sub_eq_iff_eq_add.2
      rw [add_comm]
      have hComplement := response_projection_complement (x := base c)
        (Iic t) measurableSet_Iic (v n)
      rw [compl_Iic] at hComplement
      exact hComplement.symm
    have hFactor : t^(-(m : ℝ)) * (R n)^m = l^(-(q : ℝ)) := by
      change (R n * l^(1 / (q : ℝ)))^(-(m : ℝ)) * (R n)^m = _
      rw [Real.mul_rpow hRpos.le (Real.rpow_nonneg hlpos.le _), ← Real.rpow_natCast (R n) m,
        mul_right_comm, ← Real.rpow_add hRpos, neg_add_cancel, Real.rpow_zero, one_mul,
        ← Real.rpow_mul hlpos.le]
      congr 1
      change (1 / (q : ℝ)) * -(↑(q^2) : ℝ) = -(q : ℝ)
      rw [Nat.cast_pow]
      field_simp [hJpos.ne']
    rw [hSplit]
    refine (softFlight_high_tail E (Nat.cast_nonneg m) ht.le hz).trans ?_
    calc
      _ ≤ t^(-(m : ℝ)) * (2 * D n * (R n)^m) :=
        mul_le_mul
          (Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_left zero_le_one)
            (neg_nonpos.mpr (Nat.cast_nonneg m)))
          hzNorm (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      _ = (2 * l^(-(q : ℝ))) * D n := by rw [← hFactor]; ring
      _ ≤ (l * l^(-(q : ℝ))) * D n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)) hD
      _ = l^(1 - (q : ℝ)) * D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD

end QG.Scalar.Dynamics.Radiation
