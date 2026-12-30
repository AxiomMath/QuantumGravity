import QG.Scalar.Fields.Operators.MarkedCentering
import QG.Scalar.Fields.Operators.MarkedInstantaneous
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel
import QG.Scalar.Fields.Operators.OrientedSource
import QG.Scalar.Fields.Reconstruction.ProbeRemovalStone

/-! Transfer a reached comparison to the graph of the physical marked field. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private affineFieldGraph from QG.Scalar.Fields.Operators.MarkedCentering

variable {c : Constants} {x : Realized c}

/-- The graph price, fitted fluctuation and classical scalar error enter
    separately. The exact vector has norm one, so no norm bound on the
    fitted comparison vector is needed. -/
theorem marked_rms_of_comparison (w : Field x) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {u v g y : x.H.E} {b m ε : ℝ}
    (hu : ‖u‖ = 1)
    (hg : Graph (shifted (w.Φ (dilate L f)) (L * m)) v g)
    (hy : Graph (w.Φ (responseProbe L f)).operator (u - v) y)
    (hε : ‖g‖ / L + ‖y‖ + |m| * ‖u - v‖ + |m - b| < ε) :
    rms (w.Φ (responseProbe L f)) u b ε := by
  let A := w.Φ (responseProbe L f)
  let z := L⁻¹ • g + m • v
  have hScale : L • (z - m • v) = g := by
    dsimp [z]
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hz' := (marked_affine_graph w hL hf m v g).mpr hg
  have hz : Graph A.operator v z :=
    (affineFieldGraph A hL.ne' m v z).mp (hScale.symm ▸ hz')
  have hAdd : Graph A.operator u (z + y) := by
    have h := graphMem.mpr (A.operator.graph.add_mem (graphMem.mp hz) (graphMem.mp hy))
    simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel] using h
  refine ⟨z + y, hAdd, ?_⟩
  have hRewrite : z + y - b • u = (L⁻¹ • g + y) + (-m • (u-v) + (m-b) • u) := by
    simp only [z, smul_sub, sub_smul, neg_smul]
    abel
  rw [hRewrite]
  refine (norm_add_le _ _).trans_lt ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_lt ?_
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), Real.norm_eq_abs,
    abs_neg, hu, mul_one, ← div_eq_inv_mul]
  linarith only [hε]

/-- A signed comparison through any partial stored wait. The initial error
    is measured against the literal kicked column, and the date is its actual
    signed elapsed time. This also covers the degenerate stored wait. -/
theorem marked_atDate_residual_bound (w : Field x) (L : ℝ) (d : History) {i : ℕ}
    (hi : i < d.length) {t C : ℝ} (ht : t ∈ uIcc 0 (waitTime d i))
    {v v' k : ℝ → x.H.E}
    (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (v' s) s)
    (hk : ∀ s ∈ uIcc 0 t, Graph x.D.energy.operator (v s) (k s))
    (hR : ∀ s ∈ uIcc 0 t, ‖v' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ C) :
    ‖run w L (atDate d i t) x.o - v t‖ ≤
      ‖run w L (atDate d i 0) x.o - v 0‖ + |t| * C := by
  by_cases hτ : waitTime d i = 0
  · have ht₀ : t = 0 := by simpa [hτ] using ht
    simp [ht₀]
  · rw [run_atDate_wait w L d i hi hτ]
    let U := x.wait (L * t)
    let u₀ := run w L (atDate d i 0) x.o
    change ‖U u₀ - v t‖ ≤ ‖u₀ - v 0‖ + |t| * C
    calc
      _ ≤ ‖U u₀ - U (v 0)‖ + ‖U (v 0) - v t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖u₀ - v 0‖ + ‖v t - U (v 0)‖ := by rw [← U.map_sub, U.norm_map, norm_sub_rev (U (v 0))]
      _ ≤ _ := add_le_add le_rfl (by
        simpa only [sub_zero] using marked_wait_residual_bound x L 0 t hv hk hR)

private theorem prefixAt_eq_atDate (d : History) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    let t := s * waitTime d i
    t ∈ uIcc 0 (waitTime d i) ∧ prefixAt d i s = atDate d i t := by
  dsimp only
  have hMem : s * waitTime d i ∈ uIcc 0 (waitTime d i) := by
    rcases le_total 0 (waitTime d i) with hd | hd
    · rw [uIcc_of_le hd]
      exact ⟨mul_nonneg hs.1 hd, mul_le_of_le_one_left hd hs.2⟩
    · rw [uIcc_of_ge hd]
      exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonpos_right hs.2 hd,
        mul_nonpos_of_nonneg_of_nonpos hs.1 hd⟩
  refine ⟨hMem, ?_⟩
  by_cases hd : waitTime d i = 0
  · by_cases hi : i < d.length
    · have hzero : d[i].2 = 0 := by simpa [waitTime, hi] using hd
      simp [atDate, prefixAt, List.take_one_drop_eq_of_lt_length hi, hzero]
    · have hdrop : d.drop i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt hi)
      simp [atDate, prefixAt, hdrop]
  · rw [atDate, mul_div_cancel_right₀ _ hd]

/-- If the signed reached rows satisfy the physical comparison and fitted
    scalar bounds uniformly, so does the field reading at every mark.
    The row premises allow arbitrary populations and do not require a
    rate for convergence of the fitted classical center. -/
theorem marked_field_rms_of_reached_rows (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Probe c f) (D : Set History)
    (hEmpty : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      rms (w.Φ (responseProbe L f)) (run w L [] x.o) (ell c f (Canonical.follow e [])) ε)
    (hRows : ∀ η > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, ∀ i < d.length,
      ∀ t ∈ uIcc 0 (waitTime d i),
        let u := run w L (atDate d i t) x.o
        ∃ (v z g : x.H.E) (m : ℝ),
          Graph ((S.fock c.hbar).energy.power 2) (x.J.symm (u - v)) z ∧
          Graph (shifted (w.Φ (dilate L f)) (L * m)) v g ∧
          ‖u - v‖ * ‖z‖ < L * η ^ 2 ∧ ‖g‖ / L < η ∧
          |m| * ‖u - v‖ < η ∧ |m - ell c f (Canonical.segment e d i t)| < η) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L ε d f := by
  obtain ⟨K, hK, hPrice⟩ := marked_probe_error_price w a S B hx hf
  intro ε hε
  let η := ε / (K + 3)
  have hDen : 0 < K + 3 := by linarith
  have hη : 0 < η := div_pos hε hDen
  filter_upwards [eventually_ge_atTop (1 : ℝ), hEmpty ε hε, hRows η hη] with L hL hE hR
  intro d hd h hm
  rcases hm with rfl | ⟨i, hi, s, hs, rfl⟩
  · exact hE
  · obtain ⟨ht, hp⟩ := prefixAt_eq_atDate d i hs
    rw [hp, Geometry.followAtDate e hi ht]
    let u := run w L (atDate d i (s * waitTime d i)) x.o
    obtain ⟨v,z,g,m,hz,hg,hzn,hgn,hM,hB⟩ := hR d hd i hi (s * waitTime d i) ht
    obtain ⟨y,hy,hyn⟩ := hPrice hL hz
    have hRoot : 0 < Real.sqrt L := Real.sqrt_pos.2 (zero_lt_one.trans_le hL)
    have hSqrt : Real.sqrt (‖u - v‖ * ‖z‖) ≤ Real.sqrt L * η := by
      rw [← Real.sqrt_sq hη.le, ← Real.sqrt_mul (zero_le_one.trans hL)]
      exact Real.sqrt_le_sqrt hzn.le
    have hY : ‖y‖ ≤ K * η := by
      calc
        _ ≤ (K / Real.sqrt L) * (Real.sqrt L * η) :=
          hyn.trans (mul_le_mul_of_nonneg_left hSqrt (div_nonneg hK hRoot.le))
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hRoot.ne']
    have hBudget : (K + 3) * η = ε := by rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
    have hu : ‖u‖ = 1 := ((run w L _).norm_map _).trans (vacuum_norm x)
    refine marked_rms_of_comparison w (zero_lt_one.trans_le hL) hf.1 hu hg hy ?_
    linarith only [hgn,hY,hM,hB,hBudget]

/-- A moving comparison can supply the reached Hilbert error by its signed
    Schrödinger residual. The other inputs concern the exact cut-energy graph
    of the error, the fitted field graph, and the canonical reached center. -/
theorem marked_field_rms_of_signed_waits (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hJ : x.J S.vac = S.vac)
    {f : Amp} (hf : Probe c f) (D : Set History)
    (hRows : ∀ η > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, ∀ i < d.length,
      ∀ t ∈ uIcc 0 (waitTime d i),
        let u := run w L (atDate d i t) x.o
        ∃ (v v' k : ℝ → x.H.E) (z g : x.H.E) (m R : ℝ),
          let δ := ‖run w L (atDate d i 0) x.o - v 0‖ + |t| * R
          (∀ s ∈ uIcc 0 t, HasDerivAt v (v' s) s ∧
            Graph x.D.energy.operator (v s) (k s) ∧
            ‖v' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
          Graph ((S.fock c.hbar).energy.power 2) (x.J.symm (u - v t)) z ∧
          Graph (shifted (w.Φ (dilate L f)) (L * m)) (v t) g ∧
          δ * ‖z‖ < L * η ^ 2 ∧ ‖g‖ / L < η ∧
          |m| * δ < η ∧ |m - ell c f (Canonical.segment e d i t)| < η) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ D, MarkedFieldRms w e L ε d f := by
  apply marked_field_rms_of_reached_rows w e a S B hx hf D
  · intro ε hε
    filter_upwards [marked_instantaneous_field_rms w a S B hx e hJ hf.1 hε] with L h
    exact h [] (fun i => Fin.elim0 i) (by simp)
  · intro η hη
    filter_upwards [hRows η hη] with L h
    intro d hd i hi t ht
    obtain ⟨v,v',k,z,g,m,R,hv,hz,hg,hPrice,hgNorm,hM,hB⟩ := h d hd i hi t ht
    have hNorm := marked_atDate_residual_bound w L d hi ht
      (fun s hs => (hv s hs).1) (fun s hs => (hv s hs).2.1) (fun s hs => (hv s hs).2.2)
    exact ⟨v t,z,g,m,hz,hg,(mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_lt hPrice,
      hgNorm,(mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)).trans_lt hM,hB⟩

end QG.Scalar.Fields
