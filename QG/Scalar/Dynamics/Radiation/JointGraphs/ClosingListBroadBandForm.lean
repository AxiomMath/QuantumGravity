import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell

/-! Weighted free-energy forms of finite-transfer quadratic columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private wickVertexDyadic_bounded_finsetSum
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyPartition
open private boundedSmul from QG.Spectral.Continuous
open private pulseWick_clipped_borel pulseWick_multiplierGraph
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

private theorem broad_band_scaled_cap {H : Hilbert} (S : Sectors H) (c : Constants)
    {L n : ℝ} (hL : 0 < L) {v : H.E}
    (hv : (S.fock (L * c.hbar)).energy.P (Iic n) v = v) :
    (S.fock c.hbar).energy.P (Iic (n / L)) v = v := by
  let F := (S.fock c.hbar).energy
  have hScale {j : ℕ} (k : Shell j) : (freeTotal (L * c.hbar) k).1 = L * (freeTotal c.hbar k).1 := by
    simp only [freeTotal_time, Finset.mul_sum, mul_assoc]
  have hInd (e : ℝ) : ind (Iic n) (L * e) = ind (Iic (n / L)) e := by
    have he : L * e ∈ Iic n ↔ e ∈ Iic (n / L) := by
      simp only [mem_Iic, le_div_iff₀ hL, mul_comm L e]
    simp only [ind, indicator_apply, Pi.one_apply, he]
  have hb := graphBounded (S.fock (L * c.hbar)).energy (indBB (measurableSet_Iic (a := n))) v
  rw [boundedInd _ measurableSet_Iic, hv] at hb
  have hGraph : Graph (F.mult (ind (Iic (n / L)))) v v := by
    apply (S.energy_graph (hbar := c.hbar) (indBB measurableSet_Iic).1 _ _).mpr
    intro j
    have hw := (S.energy_graph (hbar := L * c.hbar) (indBB measurableSet_Iic).1 _ _).mp hb j
    simpa only [hScale, hInd] using hw
  have he := graphUnique (graphBounded F (indBB measurableSet_Iic) v) hGraph
  rwa [boundedInd F measurableSet_Iic] at he

theorem broad_band_form (p : ℕ) (d : ℝ) (hd : 1 ≤ d) :
    ∃ K ≥ (0 : ℝ), ∀ {H : Hilbert} {c : Constants} {S : Sectors H}
      {Q : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E} {r C : ℝ},
      PulseQuadraticBand S c Q r d C → ∀ {L : ℝ}, 0 < L →
      ∀ v : (idealColourEnergyPower S c).domain,
        let E := (S.fock (L * c.hbar)).energy
        ∀ {n : ℝ}, 0 ≤ n → E.P (Iic n) v = (v : H.E) →
          ∀ y z, Graph (E.power p) v y → Graph (E.power ((p : ℝ) + p)) v z →
            |(⟪z, Q v⟫_ℂ).im| ≤ K * C * (1 + L / r) ^ p * ‖y‖ ^ 2 := by
  classical
  choose K hK hComm using fun q : ℕ => pulse_banded_clipped_commutator (q + 1)
    (Nat.succ_le_succ (Nat.zero_le q)) d hd
  let I := Finset.range (p + 1)
  let A (q : ℕ) := K (q - 1)
  let B := ∑ q ∈ I, (p.choose q : ℝ) * (2 * A q)
  have hA (q : ℕ) : 0 ≤ A q := hK _
  have hB : 0 ≤ B := Finset.sum_nonneg fun q _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (hA q))
  refine ⟨B, hB, ?_⟩
  intro H c S Q r C hBand L hL v E n hn hv y z hy hz
  let D := (idealColourEnergyPower S c).domain
  let F := (S.fock c.hbar).energy
  let t := (1 + n) / L
  let g (q : ℕ) := wickVertexDyadic_homogeneousCut (q : ℝ) (t ^ q)
  let a (q : ℕ) : ℝ := p.choose q
  let f (q : ℕ) : ℝ → ℂ := ((a q * L ^ q : ℝ) : ℂ) • g q
  let Wq (q : ℕ) := F.bounded (g q)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hg (q : ℕ) : IsBoundedBorel (g q) := pulseWick_clipped_borel q (pow_nonneg ht q)
  have hf (q : ℕ) : IsBoundedBorel (f q) := bbSmul _ (hg q)
  obtain ⟨hSumBorel, hSum⟩ := wickVertexDyadic_bounded_finsetSum F I f hf
  let W := F.bounded (∑ q ∈ I, f q)
  let W₀ : D →ₗ[ℂ] D := pulseWick_multiplierGraph S c hSumBorel
  let Wq₀ (q : ℕ) : D →ₗ[ℂ] D := pulseWick_multiplierGraph S c (hg q)
  have hW (u : H.E) : W u = ∑ q ∈ I, ((a q * L ^ q : ℝ) : ℂ) • Wq q u := by
    refine (hSum u).trans (Finset.sum_congr rfl fun q _ => ?_)
    exact boundedSmul F _ (hg q) u
  have hW₀ (u : D) : W₀ u = ∑ q ∈ I, ((a q * L ^ q : ℝ) : ℂ) • Wq₀ q u := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact hW (u : H.E)
  have hSumReal : star (∑ q ∈ I, f q) = ∑ q ∈ I, f q := by
    funext e
    rw [Pi.star_apply, Finset.sum_apply, Complex.star_def, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      simp only [f, Pi.smul_apply, smul_eq_mul, g, wickVertexDyadic_homogeneousCut,
        map_mul, Complex.conj_ofReal]
  have hAdj : W.adjoint = W := (boundedAdj F hSumBorel).trans (congrArg F.bounded hSumReal)
  have hClip {e : ℝ} (he : 0 ≤ e) (he' : e ≤ n / L) (q : ℕ) :
      g q e = ((e ^ q : ℝ) : ℂ) := by
    have hle : e ≤ t := he'.trans (div_le_div_of_nonneg_right (by linarith) hL.le)
    change ((min (|e| ^ (q : ℝ)) (t ^ q) : ℝ) : ℂ) = _
    rw [abs_of_nonneg he, Real.rpow_natCast,
      min_eq_left (pow_le_pow_left₀ he hle q)]
  have hF : F.nonnegative := (S.energyScale c.quantum).nonnegative
  have hE : E.nonnegative := (S.energyScale (mul_pos hL c.quantum)).nonnegative
  have hSupport {u : H.E} (hu : E.P (Iic n) u = u) : ∀ᵐ e ∂F.law u, e ∈ Iic (n / L) := by
    have hu' := broad_band_scaled_cap S c hL hu
    rw [← hu', projLaw F measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hScaledMeas : Measurable (fun e => powerSymbol (p : ℝ) (L * e)) :=
    (powerMeas p).comp (measurable_const.mul measurable_id)
  have hAgree {u b : H.E} (hu : E.P (Iic n) u = u) (hGraph : Graph (E.power p) u b) : W u = b := by
    have hSymbol : (fun e => powerSymbol (p : ℝ) (L * e)) =ᵐ[F.law u] ∑ q ∈ I, f q := by
      filter_upwards [positiveAE hF u, hSupport hu] with e he he'
      calc
        _ = ((((L * e) + 1) ^ p : ℝ) : ℂ) := by
          rw [powerSymbol, Real.rpow_natCast, add_comm]
        _ = _ := by
          simp only [Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul, hClip he he',
            ← Complex.ofReal_mul, ← Complex.ofReal_sum]
          congr 1
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro q _
          rw [one_pow, mul_one, mul_pow]
          ring
    exact graphUnique (graphBounded F hSumBorel u)
      ((graphCongr F hScaledMeas hSumBorel.1 hSymbol).mp
        ((pulse_scaled_energy_graph S c L p u b).mp hGraph))
  have hyCap : E.P (Iic n) y = y := by
    have hh := projectionGraph (measurableSet_Iic (a := n)) (powerMeas p) hy
    rw [hv] at hh
    exact graphUnique hh hy
  have hWy : W y = z := hAgree hyCap ((powerProduct hE hy p z).mpr hz)
  have hWv : (W₀ v : H.E) = y := hAgree hv hy
  have hvNorm : ‖(v : H.E)‖ ≤ ‖y‖ := powerExpansive hE (Nat.cast_nonneg p) hy
  have hQNorm (q : ℕ) (hq : q ≤ p) : L ^ q * ‖Wq q (v : H.E)‖ ≤ ‖y‖ := by
    let α : ℂ := ((L ^ q : ℝ) : ℂ)
    have hα := bbSmul α (hg q)
    obtain ⟨u, hu, huNorm⟩ := graphOfDomination hα.1 hScaledMeas
      ((pulse_scaled_energy_graph S c L p v y).mp hy) zero_le_one (by
        filter_upwards [positiveAE hF (v : H.E), hSupport hv] with e he he'
        have heL := mul_nonneg hL.le he
        simp only [α, Pi.smul_apply, smul_eq_mul, hClip he he' q, ← Complex.ofReal_mul,
          ← mul_pow, powerSymbol, Real.rpow_natCast, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg heL q),
          Real.norm_of_nonneg (pow_nonneg (add_nonneg zero_le_one heL) p), one_mul]
        exact (pow_le_pow_left₀ heL (le_add_of_nonneg_left zero_le_one) q).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right heL) hq))
    rw [graphUnique hu (graphBounded F hα (v : H.E)), boundedSmul F α (hg q), norm_smul,
      one_mul, show ‖α‖ = L ^ q from Complex.norm_real _ |>.trans
        (Real.norm_of_nonneg (pow_nonneg hL.le q))] at huNorm
    exact huNorm
  let δ (q : ℕ) := Wq q (Q v) - Q (Wq₀ q v)
  let R := (1 + L / r) ^ p
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hL.le hBand.radius.le))
  have hδ (q : ℕ) (hq : q ≤ p) : L ^ q * ‖δ q‖ ≤ (2 * A q) * C * R * ‖y‖ := by
    cases q with
    | zero =>
      have hg0 : g 0 = 1 := by
        funext e
        simp [g, wickVertexDyadic_homogeneousCut]
      have hId (u : H.E) : Wq 0 u = u := by
        change F.bounded (g 0) u = u
        rw [hg0, boundedOne]
      have hId₀ : Wq₀ 0 v = v := Subtype.ext (hId _)
      simp only [δ, hId, hId₀, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hA _)) hBand.nonneg)
        (zero_le_one.trans hR)) (norm_nonneg _)
    | succ q =>
      let j := q + 1
      have hPrice : ‖δ j‖ ≤ A j * C * ((r⁻¹) ^ j * ‖(v : H.E)‖ + ‖Wq j v‖) := by
        obtain ⟨_, hOut⟩ := hComm q Q hBand.graph hBand.radius
          (div_lt_div_of_pos_right (sub_lt_self _ zero_lt_one) hBand.radius) hBand.nonneg
          hBand.symmetric hBand.transfer hBand.cap (pow_nonneg ht j) v
        change ‖δ j‖ ≤ K q * C * ((r⁻¹) ^ j * ‖(v : H.E)‖ + ‖Wq j v‖) at hOut
        simpa only [A, j, Nat.add_sub_cancel] using hOut
      have hRadius : (L / r) ^ j ≤ R :=
        (pow_le_pow_left₀ (div_nonneg hL.le hBand.radius.le)
          (le_add_of_nonneg_left zero_le_one) j).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (div_nonneg hL.le hBand.radius.le)) hq)
      have hPriceNonneg := mul_nonneg (hA j) hBand.nonneg
      calc
        _ ≤ L ^ j * (A j * C * ((r⁻¹) ^ j * ‖(v : H.E)‖ + ‖Wq j v‖)) :=
          mul_le_mul_of_nonneg_left hPrice (pow_nonneg hL.le j)
        _ = (A j * C) * ((L / r) ^ j * ‖(v : H.E)‖ + L ^ j * ‖Wq j v‖) := by
          rw [div_eq_mul_inv, mul_pow]
          ring
        _ ≤ (A j * C) * (R * ‖y‖ + R * ‖y‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hRadius hvNorm (norm_nonneg _)
              (zero_le_one.trans hR)) ((hQNorm j hq).trans
              (le_mul_of_one_le_left (norm_nonneg _) hR))) hPriceNonneg
        _ = _ := by ring
  have hDelta : W (Q v) - Q (W₀ v) = ∑ q ∈ I, ((a q * L ^ q : ℝ) : ℂ) • δ q := by
    rw [hW (Q v), hW₀, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_sub]
  have hDeltaNorm : ‖W (Q v) - Q (W₀ v)‖ ≤ B * C * R * ‖y‖ := by
    rw [hDelta]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ I, a q * ((2 * A q) * C * R * ‖y‖) := by
        apply Finset.sum_le_sum
        intro q hq
        have ha : 0 ≤ a q := Nat.cast_nonneg _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha (pow_nonneg hL.le q)),
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (hδ q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) ha
      _ = _ := by
        simp only [B, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        change a q * ((2 * A q) * C * R * ‖y‖) = a q * (2 * A q) * C * R * ‖y‖
        ring
  have hPure : (⟪y, Q (W₀ v)⟫_ℂ).im = 0 := by
    rw [← hWv]
    have hs := congrArg Complex.im (hBand.symmetric (W₀ v) (W₀ v))
    have he := inner_im_symm (𝕜 := ℂ) (Q (W₀ v)) (W₀ v : H.E)
    change (⟪Q (W₀ v), (W₀ v : H.E)⟫_ℂ).im = -(⟪(W₀ v : H.E), Q (W₀ v)⟫_ℂ).im at he
    linarith
  have hPair : ⟪y, W (Q v)⟫_ℂ = ⟪z, Q v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj, hWy]
  calc
    _ = |(⟪y, W (Q v) - Q (W₀ v)⟫_ℂ).im| := by
      rw [inner_sub_right, Complex.sub_im, hPure, sub_zero, hPair]
    _ ≤ ‖⟪y, W (Q v) - Q (W₀ v)⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ ‖y‖ * ‖W (Q v) - Q (W₀ v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (B * C * R * ‖y‖) := mul_le_mul_of_nonneg_left hDeltaNorm (norm_nonneg _)
    _ = _ := by dsimp only [R]; ring

end QG.Scalar.Dynamics.Radiation
