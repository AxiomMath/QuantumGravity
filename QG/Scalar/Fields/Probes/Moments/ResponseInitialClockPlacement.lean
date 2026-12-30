import QG.Scalar.Fields.Probes.Moments.ResponseInitialPhysicalPrice

/-! Extraction on the placed bin of the full late-clock component. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open QG.Scalar.Microscopic QG.Boson
open RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Binding.MovingShiftGraph (kineticBand)
open private mass_pos freeTotal_eq_mass_mul energyProjection_of_shell
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private cut_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

variable {c : Constants} {x : Realized c} {f : Factors x}
  {S : PhysicalSources x} {E : FactorInputs S} (A : PhysicalClockFactor.Inputs E f)

/-- The whole placed late range is tested on the actual cut put, with both
signs and all its multiplicities. The band is on physical Fock energy in
the coordinates before inverse placement. -/
private theorem response_placedClock_support
    {J : ℝ} (G : QG.Canonical.BH.HighClock x f J)
    (hFull : ∀ j v, PhysicalClockFactor.Q A j v = lateProjection G j v)
    {lo hi : ℝ} (hPut : ∀ j ≥ G.s.floor, ∀ u : (G.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (OpeningSourceBands.cutPut G j u) k σ ≠ 0 →
        Body.energy c k ∈ Icc (lo * r j) (hi * r j)) :
    ∀ j v, x.F.energy.P (kineticBand c lo hi (r j))
      (f.placement (f.binding (PhysicalClockFactor.Q A j v))) =
        f.placement (f.binding (PhysicalClockFactor.Q A j v)) := by
  intro j
  let P := x.F.energy.P (kineticBand c lo hi (r j))
  simp only [hFull]
  apply (OpeningSourceBands.forall_lateProjection_iff G
    (p := fun w => P (f.placement (f.binding w)) = f.placement (f.binding w))
    (by simp only [map_zero])).mpr
  intro hj u
  simp only [OpeningSourceBands.transported, OpeningSourceBands.inversePlaced,
    f.binding.apply_symm_apply, f.placement.apply_symm_apply]
  apply energyProjection_of_shell x measurableSet_Icc
  intro n
  filter_upwards [hPut j hj u n] with k hk σ hσ
  obtain ⟨hl, hu⟩ := hk σ hσ
  rw [freeTotal_eq_mass_mul, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hl mass_pos.le, mul_le_mul_of_nonneg_left hu mass_pos.le⟩

/-- Project onto placed dyadic carriers before applying their inverse
placement. Both signs of the clock may be included in a single projection. -/
theorem response_initial_placed_projection_square
    (U : Unitary x.H x.H) (Q : ℕ → Op x.H) (hQ : ∀ j, IsStarProjection (Q j))
    {lo hi : ℝ} (hlo : 0 < lo)
    (hPlaced : ∀ j w, x.F.energy.P (kineticBand c lo hi (r j)) (U (Q j w)) = U (Q j w))
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ (pre y : x.H.E), Graph (x.F.energy.power q) pre y →
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ q)^2 * ‖Q j (U.symm pre)‖^2 ≤ (C * ‖y‖)^2 := by
  let bins (j : ℕ) := kineticBand c lo hi (r j)
  let P (j : ℕ) := x.F.energy.P (bins j)
  let a := c.mass * lo
  let b := c.mass * hi
  let K := (a^q)⁻¹
  have ha : 0 < a := mul_pos mass_pos hlo
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.rpow_nonneg ha.le _)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (b / a) (show (1 : ℝ) < 2 by norm_num)
  have hBound : BandMultiplicity bins (L : ℝ) :=
    ClockBlocks.dyadicBandMultiplicity (fun j => a * r j) (fun j => b * r j) ha
      (by simpa only [mul_comm a] using (div_lt_iff₀ ha).mp hL)
      (fun _ => le_rfl) (fun _ => le_rfl)
  have hMeas (j : ℕ) : MeasurableSet (bins j) := measurableSet_Icc
  have hProjected (j : ℕ) (w : x.H.E) : Q j (U.symm w) = Q j (U.symm (P j w)) := by
    have hQ : (Q j).adjoint = Q j := (hQ j).isSelfAdjoint.adjoint_eq
    have hP : (P j).adjoint = P j := (x.F.energy.symm _ (hMeas j)).adjoint_eq
    apply ext_inner_left ℂ
    intro e
    rw [← (Q j).adjoint_inner_left, ← (Q j).adjoint_inner_left, hQ,
      ← U.inner_map_map (Q j e) (U.symm w), ← U.inner_map_map (Q j e) (U.symm (P j w)),
      U.apply_symm_apply, U.apply_symm_apply]
    calc
      _ = ⟪P j (U (Q j e)), w⟫_ℂ := by rw [hPlaced]
      _ = _ := by rw [← (P j).adjoint_inner_right, hP]
  refine ⟨K * Real.sqrt L, by positivity, ?_⟩
  intro pre y hy I
  let u := U.symm pre
  have hQNorm (j : ℕ) : ‖Q j u‖ ≤ ‖P j pre‖ := by
    change ‖Q j (U.symm pre)‖ ≤ _
    rw [hProjected]
    simpa only [U.symm.norm_map, one_mul] using
      (Q j).le_of_opNorm_le (hQ j).norm_le (U.symm (P j pre))
  have hLocal (j : ℕ) : r j ^ q * ‖Q j u‖ ≤ K * ‖P j y‖ := by
    have hr : 0 ≤ r j := by unfold r; positivity
    have hlow : 0 ≤ a * r j := mul_nonneg ha.le hr
    have hGraph := projectionGraph (hMeas j) (powerMeas q) hy
    have hCut := cut_norm_le x.F.energy (u := b * r j) hq hlow hGraph
    have hP2 : P j (P j pre) = P j pre := by
      change (P j * P j) pre = P j pre
      rw [← x.F.energy.inter _ _ (hMeas j) (hMeas j), inter_self]
    change ‖P j (P j pre)‖ ≤ (1 + a * r j)^(-q) * ‖P j y‖ at hCut
    rw [hP2] at hCut
    have hpos : 0 < 1 + a * r j := by positivity
    have hPower : a^q * r j^q ≤ (1 + a * r j)^q := by
      rw [← Real.mul_rpow ha.le hr]
      exact Real.rpow_le_rpow hlow (by linarith) hq
    have hWeight : r j ^ q * (1 + a * r j)^(-q) ≤ K := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
      calc
        _ = K * (a^q * r j^q) := by
          rw [← mul_assoc, show K * a^q = 1 from inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne',
            one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPower hK
    calc
      _ ≤ r j ^ q * ‖P j pre‖ :=
        mul_le_mul_of_nonneg_left (hQNorm j) (Real.rpow_nonneg hr _)
      _ ≤ (r j ^ q * (1 + a * r j)^(-q)) * ‖P j y‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hCut (Real.rpow_nonneg hr _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
  calc
    _ = ∑ j ∈ I, (r j ^ q * ‖Q j u‖)^2 := by
      simp only [mul_pow, u]
    _ ≤ ∑ j ∈ I, (K * ‖P j y‖)^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (by unfold r; positivity) (hLocal j) 2
    _ = K^2 * ∑ j ∈ I, ‖P j y‖^2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ K^2 * ((L : ℝ) * ‖y‖^2) := mul_le_mul_of_nonneg_left
      (bandAnalysis x.F.energy bins hMeas hBound I y) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), mul_assoc]

/-- Price the two literal initial late-clock outputs from the graph just
before inverse placement. The support test is on the original binned
isometry. Pulling back its projection through the two actual inverses
requires no graph estimate for either inverse on the whole space. -/
theorem response_initial_clock_square_before_placement
    {J : ℝ} (G : QG.Canonical.BH.HighClock x f J)
    (hFull : ∀ j v, PhysicalClockFactor.Q A j v = lateProjection G j v)
    {lo hi : ℝ} (hlo : 0 < lo)
    (hPut : ∀ j ≥ G.s.floor, ∀ u : (G.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (OpeningSourceBands.cutPut G j u) k σ ≠ 0 →
        Body.energy c k ∈ Icc (lo * r j) (hi * r j))
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ (v y : x.H.E),
      let pre := f.regular.symm (f.particle.symm v)
      let u := f.binding.symm (f.placement.symm pre)
      Graph (x.F.energy.power q) pre y →
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ q)^2 *
        (‖f.occupied.symm (PhysicalClockFactor.cosine A j u)‖^2 +
          ‖(A.defect j).second (PhysicalClockFactor.sine A j u)‖^2) ≤ (C * ‖y‖)^2 := by
  obtain ⟨C, hC, hSquare⟩ := response_initial_placed_projection_square
    (f.binding.trans f.placement) (PhysicalClockFactor.Q A) (fun j => (A.defect j).sourceProjection)
    hlo (response_placedClock_support A G hFull hPut) hq
  refine ⟨C, hC, ?_⟩
  intro v y pre u hy I
  simpa only [response_initial_original_clock_norm_sq, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, u] using hSquare pre y hy I

end QG.Scalar.Fields
