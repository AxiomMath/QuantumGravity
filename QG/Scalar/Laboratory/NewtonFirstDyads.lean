import QG.Scalar.Laboratory.NewtonFirstWindow
import QG.Scalar.Laboratory.NewtonNearCompression
import QG.Scalar.Laboratory.Newton.Densities.NewtonNearPerturb

/-! A first graph on a comparison vector suffices for the five bounded
dyads. The row test itself is on the original regular column. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition Scattering QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {a ζ : ℝ} {C : ℕ → Op x.H}

private theorem first_window_loss {L b t M g : ℝ} (hL : 0 < L) (hb : 0 < b)
    (ht : b * L ≤ t) (hM : 0 ≤ M) (hg : g ≤ M * L^(1/8 : ℝ)) :
    2/t * g ≤ (2*M/b) * L^(-(7/8) : ℝ) := by
  have ht₀ := (mul_pos hb hL).trans_le ht
  have hpow : L^(1/8 : ℝ) = L * L^(-(7/8) : ℝ) := by
    rw [mul_comm L, ← Real.rpow_add_one hL.ne']
    norm_num
  calc
    _ ≤ 2/(b*L) * (M * L^(1/8 : ℝ)) :=
      (mul_le_mul_of_nonneg_left hg (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
          (mul_pos hb hL) ht) (by positivity))
    _ = _ := by rw [hpow]; field_simp

/-- Compare with the first graph on the band [t/2,2t]. Uniformity is
only needed on the near sum and both Hilbert errors. In particular the
true regular column may differ from the displaced comparison vector. -/
theorem newton_first_dyads (D : TrialShellBounds x.F.energy C a ζ)
    (hζ : ζ ≤ 1/200) (Y : Spectral x.H Four) {B : ℝ} (hB : 0 ≤ B)
    (cost : ∀ {q : ℝ}, 0 < q → ∀ (d : ℝ) (v : x.H.E),
      x.F.energy.P (Iic (2*q)) v = v →
      ∃ y, Graph (Y.mult fun p => ((p.1 - d : ℝ) : ℂ)) v y ∧
        ‖y‖ ≤ B * ‖v‖ + ‖(coarseFreeEnergy x q + D.compression (32*q)) v - d • v‖)
    {b A M : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ K ≥ (0 : ℝ), ∀ {L t d : ℝ}, 1 ≤ L → b*L ≤ t → t ≤ A*L → |d| ≤ A*L →
      ∀ {u z v y : x.H.E}, ‖u‖ ≤ 1 →
        ‖u-v‖ ≤ M * L^(-(7/8) : ℝ) → ‖z-v‖ ≤ M * L^(-(7/8) : ℝ) →
        Graph x.F.energy.operator v y → ‖y - t • v‖ ≤ M * L^(1/8 : ℝ) →
        (∀ I : Finset ℕ, I.card ≤ 5 →
          (∀ i, i ∈ I ↔ t/4 ≤ a*(2:ℝ)^i ∧ a*(2:ℝ)^i ≤ 4*t) →
          ‖(∑ i ∈ I, C i u) - (d-t) • u‖ ≤ M * L^(1/8 : ℝ)) →
        ∃ w r, ‖z-w‖ ≤ K * L^(-(7/8) : ℝ) ∧
          Graph (Y.mult fun p => ((p.1 - d : ℝ) : ℂ)) w r ∧ ‖r‖ ≤ K * L^(1/8 : ℝ) := by
  let N := M + 2*M/b
  have hN : 0 ≤ N := by unfold N; positivity
  let K := B*(1+N) + (M + (M + 3*A*N))
  refine ⟨max N K, hN.trans (le_max_left _ _), ?_⟩
  intro L t d hL hlo hhi hd u z v y hu hv hz hy hg hRows
  have hL₀ := zero_lt_one.trans_le hL
  have ht := (mul_pos hb hL₀).trans_le hlo
  let P := x.F.energy.P (Icc (t/2) (2*t))
  let w := P v
  obtain ⟨loss, _, center⟩ := newton_first_window ht hy
  have close (q : x.H.E) (hq : ‖q-v‖ ≤ M * L^(-(7/8) : ℝ)) :
      ‖q-w‖ ≤ N * L^(-(7/8) : ℝ) := by
    rw [show N = M + 2*M/b from rfl, add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub q v w).trans
      (add_le_add hq (loss.trans (first_window_loss hL₀ hb hlo hM hg)))
  have hw : ‖w‖ ≤ 1 + N := by
    apply (norm_le_norm_add_norm_sub u w).trans
    exact add_le_add hu ((close u hv).trans
      (mul_le_of_le_one_right hN (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))))
  obtain ⟨I, hCard, hNear, exactRows⟩ := newton_near_compression x D ht
  obtain ⟨cut, hEq⟩ := exactRows hy
  obtain ⟨r, hr, hrN⟩ := cost ht d w cut
  refine ⟨w,r,(close z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hr,hrN.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))⟩
  have hRow := newton_near_perturb D hζ ht I hCard
    (fun i hi => ((hNear i).mp hi).2) (d-t) u w
  have hScale : t + |d-t| ≤ 3*A*L := by
    have h := abs_sub d t
    rw [abs_of_pos ht] at h
    linarith only [h, hhi, hd]
  have price : (t + |d-t|) * ‖u-w‖ ≤ 3*A*N * L^(1/8 : ℝ) := by
    refine (mul_le_mul hScale (close u hv) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1/8 : ℝ) = -(7/8) + 1 by norm_num, Real.rpow_add_one hL₀.ne']
    ring
  have hSplit : (coarseFreeEnergy x t + D.compression (32*t)) w - d • w =
      (P y - t • w) + ((∑ i ∈ I, C i w) - (d-t) • w) := by
    change (coarseFreeEnergy x t + D.compression (32*t)) (P v) - d • w = _
    rw [hEq, sub_smul]
    change P y + (∑ i ∈ I, C i w) - d • w = _
    abel
  rw [hSplit]
  unfold K
  simp only [add_mul]
  refine add_le_add ?_ ((norm_add_le _ _).trans
    (add_le_add (center.trans hg) (hRow.trans (add_le_add (hRows I hCard hNear) price))))
  exact (mul_le_mul_of_nonneg_left hw hB).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by norm_num)))

end QG.Scalar.Laboratory
