import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftTranslate
import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! The same hard shift on growing input counts, retaining the Gaussian outgoing row gate. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap NormedSpace
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Canonical.HardShift Recognition

open private gatedShiftBlock gatedShiftBlock_summable hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private rareReturn_summable_gaussian_fraction from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand
open private rareReturn_shiftPrice rareReturn_shiftIntegral_sharp
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftGate
open private rareReturn_energy_wave rareReturn_cut_energy from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftSupport
open private rareReturn_norm_le_of_inner from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftNorm
open private rareReturn_exp_homogeneous from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lowerClock_free_finiteCount lowerClock_free_boundedEnergy
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private fock_graph_bounded from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem rareReturn_shiftPrice_power (c : Constants) {ρ D t : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hD : 0 < D) (ht : 0 < t) (htD : t ≤ D) (htm : t ≤ c.mass)
    (n : ℕ) (htn : t ≤ c.mass * Real.exp (-((n : ℝ)+2)^2)) :
    rareReturn_shiftPrice c t ≤ ((1 + (ρ/2)⁻¹)/2 * c.mass^ρ) *
      (D^(1-ρ) * Real.exp (-(ρ/2) * ((n : ℝ)+2)^2)) := by
  let z := t/c.mass
  let r := ρ/2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hm := planck_pos c
  have hz : 0 < z := div_pos ht hm
  have hz₁ : z ≤ 1 := (div_le_one hm).mpr htm
  have hzGauss : z ≤ Real.exp (-((n : ℝ)+2)^2) := (div_le_iff₀ hm).mpr (htn.trans_eq (mul_comm _ _))
  have hlog : |Real.log z| * z^r ≤ r⁻¹ := by
    simpa only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.le r), one_div] using
      (Real.abs_log_mul_self_rpow_lt z r hz hz₁ hr).le
  have hz' : z^r ≤ 1 := by simpa using Real.rpow_le_rpow hz.le hz₁ hr.le
  have habs : (1+|Real.log z|) * z^r ≤ 1 + r⁻¹ := by linarith only [hlog,hz',add_mul 1 |Real.log z| (z^r)]
  have hG : z^r ≤ Real.exp (-r * ((n : ℝ)+2)^2) := by
    refine (Real.rpow_le_rpow hz.le hzGauss hr.le).trans_eq ?_
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  have hsplit : t = t^(1-ρ) * c.mass^ρ * (z^r * z^r) := by
    rw [← Real.rpow_add hz, show r + r = ρ by dsimp [r]; ring, Real.div_rpow ht.le hm.le]
    have hm₀ : c.mass^ρ ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    rw [mul_assoc, mul_div_cancel₀ _ hm₀, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  have hh := Real.rpow_le_rpow ht.le htD (sub_nonneg.mpr hρ₁)
  unfold rareReturn_shiftPrice
  change t / 2 * (1+|Real.log z|) ≤ _
  rw [hsplit]
  calc
    _ = (c.mass^ρ/2) * (t^(1-ρ) * (z^r * ((1+|Real.log z|) * z^r))) := by ring
    _ ≤ (c.mass^ρ/2) * (D^(1-ρ) * (Real.exp (-r * ((n : ℝ)+2)^2) * (1+r⁻¹))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hh (mul_le_mul hG habs (by positivity) (Real.exp_nonneg _)) (by positivity)
          (Real.rpow_nonneg hD.le _)) (by positivity [hm.le])
    _ = _ := by dsimp only [r]; ring

private theorem rareReturn_shift_entry_uniform (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {x : Realized c} {B D : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass / 2),
        0 < D → D ≤ c.mass → ∀ (u v : x.H.E), boundedEnergy x D v →
        ‖⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ‖ ≤ K * D^(1-ρ) * ‖u‖ * ‖v‖ := by
  obtain ⟨C,hC,hBound⟩ := rareReturn_shiftIntegral_sharp c
  let A (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * Real.exp (-(ρ/2) * ((n : ℝ)+2)^2)
  let F := ((1 + (ρ/2)⁻¹)/2 * c.mass^ρ) * (C*(2 : ℝ)^5)
  have hA (n : ℕ) : 0 ≤ A n := by dsimp only [A]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity [(planck_pos c).le]
  have hsA : Summable A := rareReturn_summable_gaussian_fraction (by positivity)
  refine ⟨(∑' n, A n)*F, mul_nonneg (tsum_nonneg hA) hF, ?_⟩
  intro x B D hB hsmall hD hDc u v hv
  have hb (n : ℕ) : ‖gatedShiftBlock hB hsmall n u v‖ ≤
      A n * (F * D^(1-ρ) * ‖u‖ * ‖v‖) := by
    let P := LowerClock.cut x B (n+3)
    let t := gateActiveCap c D n
    have ht : 0 < t := gateActiveCap_pos hD n
    have htD : t ≤ D := gateActiveCap_le n
    have htn : t ≤ c.mass * Real.exp (-((n : ℝ)+2)^2) := min_le_right _ _
    let V := x.F.energy.P (Iic t) (P v)
    have hV : boundedEnergy x t V := by
      change (x.F.energy.P (Iic t) * x.F.energy.P (Iic t)) (P v) = _
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hVn : ‖V‖ ≤ ‖v‖ :=
      ((fromSpectral x.F.energy).toEvents.contract measurableSet_Iic (P v)).trans
        (lowerClock_cut_contract B _ v)
    have hw : x.F.wave (3+n) (P v) =ᵐ[volume] x.F.wave (3+n) V := by
      filter_upwards [rareReturn_energy_wave measurableSet_Iic (3+n) (P v),
        LowerClock.cut_wave x B (n+3) (3+n) v, (boundedEnergy_iff D v).mp hv (3+n)]
        with k hz hP hvk
      change x.F.wave (3+n) V k = _ at hz
      rw [hz]
      simp only [mem_Iic]
      by_cases he : (freeTotal c.hbar k).1 ≤ t
      · rw [ite_eq_left he]
      rw [ite_eq_right he, hP]
      split_ifs with h
      · have hs := h.2
        rw [LowerClock.energySlice_eq (c := c) B (3+n) (by omega)] at hs
        have hs' : (freeTotal c.hbar k).1 ≤ c.mass * Real.exp (-((n : ℝ)+2)^2) := by
          refine hs.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (planck_pos c).le)
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        by_cases hDk : (freeTotal c.hbar k).1 ≤ D
        · exact (he (le_min hDk hs')).elim
        · exact hvk (lt_of_not_ge hDk)
      · rfl
    unfold gatedShiftBlock
    rw [lowerClock_shiftLift_congr _ n (EventuallyEq.rfl : x.F.wave (2+n) (P u) =ᵐ[volume]
      x.F.wave (2+n) (P u)) hw]
    unfold RadialForms.lifted
    have h₀ : 0 ≤ RadialForms.coefficient 2 3 n := by unfold RadialForms.coefficient; positivity
    have hp := rareReturn_shiftPrice_power c hρ hρ₁ hD ht htD (htD.trans hDc) n htn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    calc
      _ ≤ RadialForms.coefficient 2 3 n * ∑ a : Spins n,
          ‖∫ k, LowerClock.shiftPair (hardShiftData c hB hsmall) (spectator x (P u) k a)
            (spectator x V k a)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) h₀
      _ ≤ RadialForms.coefficient 2 3 n * ∑ _ : Spins n,
          C * (((1 + (ρ/2)⁻¹)/2 * c.mass^ρ) *
            (D^(1-ρ) * Real.exp (-(ρ/2) * ((n : ℝ)+2)^2))) * ‖u‖ * ‖v‖ := by
        apply mul_le_mul_of_nonneg_left _ h₀
        apply Finset.sum_le_sum
        intro a _
        refine (hBound hB hsmall ht (htD.trans hDc) n (P u) V a hV).trans ?_
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hp hC) (lowerClock_cut_contract B _ u)
            (norm_nonneg _) (by positivity [(planck_pos c).le]))
          hVn (norm_nonneg _) (by positivity [(planck_pos c).le])
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (coefficient_le_exp_count 2 3 n) (by
          positivity [(planck_pos c).le])).trans_eq ?_
        simp only [A,F,show 2+3+n=5+n by rfl,pow_add]
        ring
  have hsum : Summable (fun n => ‖gatedShiftBlock hB hsmall n u v‖) :=
    (hsA.mul_right (F * D^(1-ρ) * ‖u‖ * ‖v‖)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [hardShiftGatedRaising_series]
  calc
    _ ≤ ∑' n, ‖gatedShiftBlock hB hsmall n u v‖ :=
      norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, A n * (F * D^(1-ρ) * ‖u‖ * ‖v‖) :=
      hsum.tsum_le_tsum hb (hsA.mul_right _)
    _ = _ := by rw [tsum_mul_right]; ring

/-- Uniformly in count, the exact raising block and its Hilbert adjoint
have a sharp low-energy Hilbert price and a homogeneous graph bound.
Both use the same lab free-energy law as the physical gate. -/
theorem rareReturn_hardShift_gated_uniform (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Realized c} {B D q : ℝ}
      (hB : 0 < B) (hsmall : B ≤ c.mass / 2),
      0 < D → 2*D ≤ c.mass → 0 ≤ q →
      ∀ {u : x.H.E}, boundedEnergy x D u →
      let R := hardShiftGatedRaising (x := x) hB hsmall
      (‖R u‖ ≤ C * D^(1-ρ) * ‖u‖ ∧
       ‖R.adjoint u‖ ≤ C * D^(1-ρ) * ‖u‖) ∧
      ∃ zr zl,
        Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R u) zr ∧
        Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.adjoint u) zl ∧
        ‖zr‖ ≤ (2*D)^q * (C * D^(1-ρ) * ‖u‖) ∧
        ‖zl‖ ≤ (2*D)^q * (C * D^(1-ρ) * ‖u‖) := by
  obtain ⟨K,hK,hBound⟩ := rareReturn_shift_entry_uniform c hρ hρ₁
  let C := K * 2^(1-ρ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x B D q hB hsmall hD hDc hq u he R
  obtain ⟨hr,hl⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall he
  let M := C * D^(1-ρ) * ‖u‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hR : ‖R u‖ ≤ M := by
    apply rareReturn_norm_le_of_inner hM
    refine (hBound hB hsmall (by positivity) hDc u (R u) hr).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le]
    dsimp only [M,C]
    ring
  have hL : ‖R.adjoint u‖ ≤ M := by
    apply rareReturn_norm_le_of_inner hM
    rw [R.adjoint_inner_right, ← inner_conj_symm (R (R.adjoint u)) u, RCLike.norm_conj]
    refine (hBound hB hsmall hD (by linarith) (R.adjoint u) u he).trans ?_
    have hKC : K ≤ C := le_mul_of_one_le_right hK (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hρ₁))
    rw [show M * ‖R.adjoint u‖ = C * D^(1-ρ) * ‖R.adjoint u‖ * ‖u‖ by dsimp only [M]; ring]
    gcongr
  obtain ⟨zr,hzr,hr'⟩ := hardShiftHomogeneousGraph_of_cut (by positivity) hq hr
  obtain ⟨zl,hzl,hl'⟩ := hardShiftHomogeneousGraph_of_cut (by positivity) hq hl
  have hp : 0 ≤ (2*D)^q := Real.rpow_nonneg (by positivity) _
  exact ⟨⟨hR,hL⟩,zr,zl,hzr,hzl,hr'.trans (mul_le_mul_of_nonneg_left hR hp),
    hl'.trans (mul_le_mul_of_nonneg_left hL hp)⟩

/-- Uniformly for both signed unit times and all times between them,
the exact hard-shift exponential has a sharp increment uniformly in count
on the given lab energy sublevel. -/
theorem rareReturn_hardShift_flow_uniform {B q : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hq : 0 ≤ q) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D t : ℝ}, 0 < D → 2*D ≤ c.mass → |t| ≤ 1 →
      ∀ {u : x.H.E}, boundedEnergy x D u →
      let d := (hardShiftGatedFlow hB hsmall).run t u - u
      ‖d‖ ≤ C * D^(1-ρ) * ‖u‖ ∧
      ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) d z ∧
        ‖z‖ ≤ D^q * (C * D^(1-ρ) * ‖u‖) := by
  obtain ⟨K,hK,hFirst⟩ := rareReturn_hardShift_gated_uniform c hρ hρ₁
  let J := hardShiftGatedSkew (x := x) hB hsmall
  let L := (2 : ℝ)^q
  have hL : 1 ≤ L := Real.one_le_rpow (by norm_num) hq
  let C := (2*K) * L * Real.exp (L * ‖J‖)
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,?_⟩
  intro D t hD hDc ht u hu d
  let A := t • J
  let M := (2*K) * D^(1-ρ) * ‖u‖
  have hM : 0 ≤ M := by positivity
  have hNorm : ‖A‖ ≤ ‖J‖ := by
    change ‖t • J‖ ≤ ‖J‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hAction {E : ℝ} {v : x.H.E} (hv : boundedEnergy x E v) :
      boundedEnergy x (2*E) (A v) := by
    obtain ⟨hr,hl⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall hv
    change x.F.energy.P (Set.Iic (2*E)) _ = _ at hr hl ⊢
    let R := hardShiftGatedRaising (x := x) hB hsmall
    change x.F.energy.P (Set.Iic (2*E)) (t • (R v - R.adjoint v)) =
      t • (R v - R.adjoint v)
    rw [map_smul_of_tower, map_sub, hr, hl]
  have hFirst' : ‖A u‖ ≤ M := by
    obtain ⟨⟨hr,hl⟩,_⟩ := hFirst hB hsmall hD hDc hq hu
    change ‖t • (hardShiftGatedRaising hB hsmall u -
      (hardShiftGatedRaising hB hsmall).adjoint u)‖ ≤ M
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add hr hl).trans_eq (by dsimp [M]; ring)
  obtain ⟨hn,z,hz,hzn⟩ := rareReturn_exp_homogeneous A hAction hD hq hu hFirst'
  have hh : Real.exp ‖A‖ ≤ L * Real.exp (L * ‖J‖) :=
    (Real.exp_le_exp.mpr (hNorm.trans (le_mul_of_one_le_left (norm_nonneg _) hL))).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) hL)
  have hf : L * Real.exp (L * ‖A‖) ≤ L * Real.exp (L * ‖J‖) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNorm (by positivity)))
      (by positivity)
  have hPrice : L * Real.exp (L * ‖J‖) * M =
      C * D^(1-ρ) * ‖u‖ := by dsimp [C,M]; ring
  have hd : d = exp A u - u := by dsimp [d,A,J]; rw [hardShiftGatedFlow_apply]
  rw [hd]
  refine ⟨hn.trans ((mul_le_mul_of_nonneg_right hh hM).trans_eq hPrice), z, hz, hzn.trans ?_⟩
  rw [← hPrice]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hM) (Real.rpow_nonneg hD.le _)

end QG.Scalar.Fields
