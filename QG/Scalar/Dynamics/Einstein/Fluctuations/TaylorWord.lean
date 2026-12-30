import QG.Scalar.Dynamics.Einstein.Fluctuations.TaylorColumn

/-! Propagation through arbitrary subwords of the physical experiment
and the gain from a single marked probe minus identity. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open QG.Scalar.Measurements.Laboratory.PlanePrice
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f)

include hx hF h in
theorem mid_push_word (s : TestsAtMarks) (n m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ r : List (ResponseLetter x), r.length ≤ n →
      (∀ i ∈ r, i ∈ s.flatMap (responseActualMarkLetters w L)) →
      ∀ {A : ℝ} {v : ℝ → x.H.E}, MidTaylor x L k A v →
        MidTaylor x L m (C * L^ε * A) (fun b => responseWordUnitary w b r (v b)) := by
  induction n generalizing m ε with
  | zero =>
    refine ⟨m,le_rfl,1,le_rfl,fun {L} hL r hr _ {A v} hv => ?_⟩
    have hA := bound_nonneg hv.1
    have hnil : r = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    subst r
    exact hv.enlarge (le_mul_of_one_le_left hA
      (by simpa only [one_mul] using Real.one_le_rpow hL hε.le)) (zero_le_one.trans hL)
  | succ n ih =>
    obtain ⟨j,hj,D,hD,hLetter⟩ := mid_push_letter w a S B hx hF h s m (half_pos hε)
    obtain ⟨k,hk,C,hC,hWord⟩ := ih j (half_pos hε)
    have hDC := one_le_mul_of_one_le_of_one_le hD hC
    refine ⟨k,hj.trans hk,D*C,hDC,fun {L} hL r hr hi {A v} hv => ?_⟩
    cases r with
    | nil =>
      have hA := bound_nonneg hv.1
      exact (hv.lower (hj.trans hk)).enlarge (le_mul_of_one_le_left hA
        (one_le_mul_of_one_le_of_one_le hDC (Real.one_le_rpow hL hε.le))) (zero_le_one.trans hL)
    | cons i r =>
      have hRest := hWord hL r (Nat.le_of_succ_le_succ hr)
        (fun b hb => hi b (List.mem_cons_of_mem i hb)) hv
      have hNext := hLetter hL i (hi i List.mem_cons_self) hRest
      have he : D * L^(ε/2) * (C * L^(ε/2) * A) = D * C * L^ε * A := by
        rw [show D * L^(ε/2) * (C * L^(ε/2) * A) =
          D*C*(L^(ε/2)*L^(ε/2))*A by ring, ← Real.rpow_add (zero_lt_one.trans_le hL),
          add_halves]
      rw [he] at hNext
      exact hNext

include hx hF in
theorem mid_push_probe_difference (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {A : ℝ} {v : ℝ → x.H.E},
      MidTaylor x L (m+1) A v →
      let U := w.W (responseProbe L (amplitude c.hbar z))
      MidTaylor x L m (C / Real.sqrt L * A) (fun b => U (v b) - v b) := by
  obtain ⟨C,hC,hIncrement⟩ := mid_probe_increment w a S B hx hF z m
  refine ⟨C,hC,?_⟩
  intro L hL A v hv U
  have hPush {u : x.H.E} {M : ℝ}
      (hu : x.F.energy.graphBound ((m+1 : ℕ) : ℝ) (x.J.symm u) M) :
      x.F.energy.graphBound m (x.J.symm (U u - u)) (C / Real.sqrt L * M) := by
    obtain ⟨y,hy,hyN⟩ := hu
    exact bound_enlarge (hIncrement hL hy) (by gcongr)
  obtain ⟨hv₀,d,hd,hR⟩ := hv
  refine ⟨hPush hv₀,U d - d,?_,?_⟩
  · simpa only [mul_assoc] using hPush hd
  · intro b hb
    have hEq : U (v b) - v b - (U (v 0) - v 0) - b • (U d - d) =
        U (v b - v 0 - b • d) - (v b - v 0 - b • d) := by
      rw [map_sub, map_sub, map_real_smul U U.continuous, smul_sub]
      abel
    change x.F.energy.graphBound m (x.J.symm
      (U (v b) - v b - (U (v 0) - v 0) - b • (U d - d))) _
    rw [hEq]
    simpa only [mul_assoc] using hPush (hR b hb)

end QG.Scalar.Fields
