import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingGraph
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTaylor

/-! Signed Taylor bounds at a uniform comoving energy radius. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Dynamics.Einstein (cutEntry)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private mid_cut_segment_bound mid_unit_interval_product from QG.Scalar.Dynamics.Einstein.Fluctuations.KickTaylor

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem comoving_half_of_succ {L R M : ℝ} {n j : ℕ} {u : x.H.E}
    (hR : 1 ≤ R) (hu : ComovingGraph x L R n M u) (hj : j+1 ≤ n) :
    x.F.energy.graphBound ((j : ℝ) + 1/2) ((cutEntry x L).symm u)
      (R^((j : ℝ) + 1/2) * M) := by
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨v, hv, hvN⟩ := hu.2 j (by omega)
  obtain ⟨y, hy, hyN⟩ := hu.2 (j+1) hj
  have hj' : (j : ℝ) ≤ ((j+1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ j)
  obtain ⟨q, hq, hqN⟩ := powerMidpoint (freeOrbit x.F c.quantum).positive hj' hv hy
  rw [show ((j : ℝ) + ((j+1 : ℕ) : ℝ)) / 2 = (j : ℝ) + 1/2 by push_cast; ring] at hq
  refine ⟨q, hq, (sq_le_sq₀ (norm_nonneg _) (by positivity [hu.1])).mp ?_⟩
  refine hqN.trans ((mul_le_mul hvN hyN (norm_nonneg _) (by positivity [hu.1])).trans_eq ?_)
  rw [Real.rpow_add hRp, Real.rpow_natCast, ← Real.sqrt_eq_rpow, pow_succ R j]
  calc
    _ = (R^j * M)^2 * R := by ring
    _ = (R^j * M)^2 * (Real.sqrt R)^2 := by rw [Real.sq_sqrt hRp.le]
    _ = _ := by ring

/-- A kick of strength at most `1/L` has a signed second-order expansion
on the order `m` comoving free-energy graph. -/
theorem response_comoving_taylor (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (z : Label) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| = L →
      ∀ {R M : ℝ}, 1 ≤ R → R ≤ L → ∀ {u : x.H.E}, ComovingGraph x L R (m+2) M u →
      let g := t • dilate L (amplitude c.hbar z)
      ∃ d, Graph (w.Φ g).operator u d ∧
        ComovingGraph x L R m (C * (L * Real.sqrt R) * M) d ∧
        ∀ b : ℝ, |b| * L ≤ 1 →
          ComovingGraph x L R m (C * |b| * (L * Real.sqrt R) * M)
            (w.W (b • g) u - u) ∧
          ComovingGraph x L R m (C * b^2 * (L * Real.sqrt R)^2 * M)
            (w.W (b • g) u - u - b • (Complex.I • d)) := by
  choose D hD hGenerator using fun j => response_comoving_generator w hx hF z j
  choose P hP hIncrement using fun j => response_comoving_increment w hx hF z j
  let orders := Finset.range (m+2)
  let K := ∑ j ∈ orders, (D j + P j)
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => add_nonneg (hD j) (hP j)
  have hMem {j : ℕ} (hj : j ≤ m+1) : j ∈ orders :=
    Finset.mem_range.mpr (by omega)
  have hDK {j : ℕ} (hj : j ≤ m+1) : D j ≤ K :=
    (le_add_of_nonneg_right (hP j)).trans
      (Finset.single_le_sum (fun i _ => add_nonneg (hD i) (hP i)) (hMem hj))
  have hPK {j : ℕ} (hj : j ≤ m+1) : P j ≤ K :=
    (le_add_of_nonneg_left (hD j)).trans
      (Finset.single_le_sum (fun i _ => add_nonneg (hD i) (hP i)) (hMem hj))
  let C := K + K^2
  have hKC : K ≤ C := le_add_of_nonneg_right (sq_nonneg K)
  have hKsqC : K^2 ≤ C := le_add_of_nonneg_left hK
  refine ⟨C, hK.trans hKC, ?_⟩
  filter_upwards [(eventually_all_finset orders).mpr (fun j _ => hGenerator j),
    (eventually_all_finset orders).mpr (fun j _ => hIncrement j)] with L hGen hInc
  intro t ht R M hR hRL u hu g
  have hR₀ := zero_le_one.trans hR
  have hLp := (zero_lt_one.trans_le hR).trans_le hRL
  have hg : Amplitude g := line_valid (dilate_valid hLp (amplitude_valid c.quantum z)) t
  let U := cutEntry x L
  let E := x.F.energy
  let N := L * Real.sqrt R
  have hN : 0 ≤ N := mul_nonneg hLp.le (Real.sqrt_nonneg _)
  have hM := hu.1
  have hGenAt (j : ℕ) (hj : j ≤ m+1) :
      ∃ d, Graph (w.Φ g).operator u d ∧ E.graphBound j (U.symm d) (R^j * (K*N*M)) := by
    obtain ⟨a, ha, hBound⟩ := hGen j (hMem hj) t hR hRL hM
      (comoving_half_of_succ hR hu (show j+1 ≤ m+2 by omega)) (hu.2 (j+1) (by omega))
    refine ⟨U a, ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.apply_symm_apply] using ha
    · rw [LinearIsometryEquiv.symm_apply_apply]
      refine bound_enlarge hBound ?_
      rw [ht]
      calc
        _ ≤ K * L * Real.sqrt R * R^j * M := by gcongr; exact hDK hj
        _ = _ := by dsimp only [N]; ring
  obtain ⟨d, hd, _⟩ := hGenAt (m+1) le_rfl
  have hdBound : ComovingGraph x L R (m+1) (K*N*M) d := by
    refine ⟨by positivity, fun j hj => ?_⟩
    obtain ⟨d', hd', hBound⟩ := hGenAt j hj
    rwa [graphUnique hd' hd] at hBound
  have hIncAt {v : x.H.E} {M' : ℝ} {j : ℕ} (hj : j ≤ m)
      (hv : ComovingGraph x L R (j+1) M' v) (b' : ℝ) (hb' : |b'| * L ≤ 1) :
      E.graphBound j (U.symm (w.W (b' • g) v - v)) (R^j * (K * |b'| * N * M')) := by
    have hbt : |b'*t| ≤ 1 := by rwa [abs_mul, ht]
    have hBound := hInc j (hMem (by omega)) (b'*t) hbt hR hRL hv.1
      (comoving_half_of_succ hR hv le_rfl) (hv.2 (j+1) le_rfl)
    dsimp only at hBound
    have hBound' : E.graphBound j (U.symm (w.W (b' • g) v - v))
        (P j * (|b'| * L) * Real.sqrt R * R^j * M') := by
      simpa only [U, g, smul_smul, LinearIsometryEquiv.apply_symm_apply, abs_mul, ht] using hBound
    refine bound_enlarge hBound' ?_
    have hM' := hv.1
    calc
      _ ≤ K * (|b'| * L) * Real.sqrt R * R^j * M' := by gcongr; exact hPK (by omega)
      _ = _ := by dsimp only [N]; ring
  refine ⟨d, hd, ⟨by positivity, fun j hj =>
    bound_enlarge (hdBound.2 j (by omega)) (by gcongr)⟩, fun b hb => ⟨?_, ?_⟩⟩
  · refine ⟨by positivity, fun j hj => ?_⟩
    have hu' : ComovingGraph x L R (j+1) M u := ⟨hM, fun k hk => hu.2 k (by omega)⟩
    exact bound_enlarge (hIncAt hj hu' b hb) (by gcongr)
  · let W (s : ℝ) := w.W ((b*s) • g)
    let F (s : ℝ) := W s u - (b*s) • (Complex.I • d)
    let V (s : ℝ) := W s d - d
    have hDer (s : ℝ) : HasDerivAt F (b • (Complex.I • V s)) s := by
      have hTime : HasDerivAt (fun r : ℝ => b*r) b s :=
        by simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul b
      have hW : HasDerivAt (fun r => W r u) (b • (Complex.I • W s d)) s :=
        (stoneAlong (w.physical g hg) hd (b*s)).2.scomp s hTime
      change HasDerivAt F (b • (Complex.I • (W s d - d))) s
      rw [smul_sub, smul_sub]
      exact hW.sub (hTime.smul_const (Complex.I • d))
    let T := U.symm.trans x.J
    have hDerT (s : ℝ) :
        HasDerivAt (fun r => T (F r)) (b • (Complex.I • T (V s))) s := by
      have h := Cutoffs.fixedDerivative (unitaryOp T) (hDer s)
      have hMap : T (b • (Complex.I • V s)) = b • (Complex.I • T (V s)) := by
        change T ((b : ℂ) • (Complex.I • V s)) = (b : ℂ) • (Complex.I • T (V s))
        rw [map_smul, map_smul]
      change HasDerivAt (fun r => T (F r)) (T (b • (Complex.I • V s))) s at h
      rwa [hMap] at h
    have hT (v : x.H.E) : x.J.symm (T v) = U.symm v := by
      simp only [T, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    have hZero : w.W (0 : Amp) u = u := by
      simpa only [zero_smul] using fieldLine_zero w hg u
    have hEnd : F 1 - F 0 = w.W (b • g) u - u - b • (Complex.I • d) := by
      simp only [F, W, mul_one, mul_zero, hZero, zero_smul, sub_zero]
      abel
    refine ⟨by positivity, fun j hj => ?_⟩
    have hd' : ComovingGraph x L R (j+1) (K*N*M) d :=
      ⟨hdBound.1, fun k hk => hdBound.2 k (by omega)⟩
    have hGraph (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        E.graphBound j (x.J.symm (T (V s))) (R^j * (K * |b| * N * (K*N*M))) := by
      rw [hT]
      have hSmall := mid_unit_interval_product hLp.le hb hs
      have hAbs : |b*s| ≤ |b| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hs.2
      apply bound_enlarge (hIncAt hj hd' (b*s) hSmall)
      gcongr
    have hRem := mid_cut_segment_bound j b (R^j * (K * |b| * N * (K*N*M)))
      (fun s => T (F s)) (fun s => T (V s)) hDerT hGraph
    rw [← map_sub, hT, hEnd] at hRem
    refine bound_enlarge hRem ?_
    calc
      _ = R^j * (K^2 * b^2 * N^2 * M) := by rw [← sq_abs b]; ring
      _ ≤ _ := by gcongr

end QG.Scalar.Fields
