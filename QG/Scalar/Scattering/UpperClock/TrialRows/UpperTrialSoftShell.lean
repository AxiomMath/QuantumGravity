import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSaturatedShell

/-! The bounded soft shell acting on the exact canonical upper trial region. -/

noncomputable section
open Set Filter MeasureTheory Polynomial
open scoped Classical Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.CellRegion Canonical.RadialDelay

private theorem trialSoftMultiplierWeight_zero {c : Constants} {W : Windows} {F : Profiles}
    {a start : ℝ} {i n : ℕ} {k : Shell n} (h : ¬dyadRegion c W F a start i k) :
    trialSoftMultiplierWeight c W F a start i k = 0 := by
  simp [trialSoftMultiplierWeight, h]

/-- The physical energy band corresponding to the dimensionless dyadic shell. -/
def trialSoftEnergyProjection {c : Constants} (x : Realized c) (a : ℝ) (i : ℕ) : Op x.H :=
  x.F.energy.P (trialShell (c.mass * a) i)

private theorem trialSoftRegion_energy {c : Constants} {W : Windows} {F : Profiles}
    {a start : ℝ} {i n : ℕ} {k : Shell n} (h : dyadRegion c W F a start i k) :
    (freeTotal c.hbar k).1 ∈ trialShell (c.mass * a) i := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hr : 0 < scale i := by unfold scale; positivity
  obtain ⟨hl, hu⟩ := h.2.2.2.1
  have hlo := (le_div_iff₀ hm).mp ((le_div_iff₀ hr).mp hl)
  have hhi := (div_le_iff₀ hm).mp ((div_le_iff₀ hr).mp hu)
  change _ ≤ (freeTotal c.hbar k).1 at hlo
  change (freeTotal c.hbar k).1 ≤ _ at hhi
  change c.mass * a * scale i / 2 ≤ (freeTotal c.hbar k).1 ∧ _
  constructor
  · convert hlo using 1; ring
  · convert hhi using 1; unfold scale; ring

/-- The multiplier has exact support in the physical dyadic energy projection. -/
theorem trialSoftMultiplier_energy_support {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) :
    trialSoftEnergyProjection x a i * trialSoftMultiplier x d F a start i =
      trialSoftMultiplier x d F a start i := by
  let L := trialSoftMultiplier x d F a start i
  let B := trialShell (c.mass * a) i
  have hB : MeasurableSet B := measurableSet_Icc
  apply ContinuousLinearMap.ext
  intro v
  change x.F.energy.P B (L v) = L v
  rw [← boundedInd _ hB]
  apply wave_extensionality x.F
  intro n
  filter_upwards [fock_energy_bounded_wave x.F (indBB hB) n (L v),
    trialSoftMultiplier_wave x d F ha start i n v] with k he hL
  rw [he]
  by_cases hh : (freeTotal c.hbar k).1 ∈ B
  · simp [ind, hh]
  · have hreg : ¬dyadRegion c d.windows F a start i k := fun h => hh (trialSoftRegion_energy h)
    have hz := trialSoftMultiplierWeight_zero hreg
    rw [hL, hz]
    simp

/-- Exact support in the full canonical active projection once the dyad has started. -/
theorem trialSoftMultiplier_active_support {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    {i : ℕ} (hi : m ≤ i) :
    A.active * trialSoftMultiplier x d A.profiles a A.carrierStart i =
      trialSoftMultiplier x d A.profiles a A.carrierStart i := by
  let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
  apply ContinuousLinearMap.ext
  intro v
  change A.active (L v) = L v
  apply wave_extensionality x.F
  intro n
  filter_upwards [A.wave n (L v), trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n v]
    with k hA hL
  rw [hA]
  split_ifs with h
  · rfl
  · have hreg : ¬dyadRegion c d.windows A.profiles a A.carrierStart i k :=
      fun h' => h ⟨i, hi, h'⟩
    rw [hL, trialSoftMultiplierWeight_zero hreg]
    simp

private theorem trialSoftEnergyProjection_selfAdjoint {c : Constants} (x : Realized c)
    (a : ℝ) (i : ℕ) : IsSelfAdjoint (trialSoftEnergyProjection x a i) :=
  x.F.energy.symm _ measurableSet_Icc

private theorem trialSoft_active_sandwich {H : Hilbert} {P L : Op H}
    (hP : IsSelfAdjoint P) (hL : IsSelfAdjoint L) (h : P * L = L) : L * P = L := by
  simpa only [star_mul, hP.star_eq, hL.star_eq] using congrArg star h

/-- The ordered shell obtained by applying the canonical free multiplier to both
sides of the bounded polynomial in the compressed Wick operator. -/
def trialSoftShell {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    (i : ℕ) (p : ℝ[X]) (N : Op x.H) : Op x.H :=
  trialSaturatedSoftShell p (scale i) (Real.exp (-(d.windows.stage (scale i) : ℝ))) N
    (trialSoftMultiplier x d A.profiles a A.carrierStart i)

/-- Both support restrictions, the uniform norm, and free dispersion for the
ordered shell. The unsaturated compressed Wick operator supplies its spectral
bound and the two strong end limits. -/
theorem trialSoftShell_spec {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
    {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    {i : ℕ} (hi : m ≤ i) (p : ℝ[X]) {N : Op x.H} (hN : IsSelfAdjoint N)
    (hdisp : Canonical.CellFrame.decaysOnFree x N) (hp0 : p.eval 0 = 0)
    {b C : ℝ} (hb : 0 ≤ b) (hNC : ‖N‖ ≤ C)
    (hp : ∀ y ∈ Icc (-C) C, |p.eval y| ≤ 2*b*a^3)
    (hε : 3 * Real.exp (-(d.windows.stage (scale i) : ℝ)) ≤ 1) :
    let T := trialSoftShell x d A i p N
    let P := trialSoftEnergyProjection x a i
    IsSelfAdjoint T ∧ P*T = T ∧ T*P = T ∧ A.active*T = T ∧ T*A.active = T ∧
      ‖T‖ ≤ 8*b*a*scale i ∧ Canonical.CellFrame.decaysOnFree x T := by
  let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
  have hL := trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i
  obtain ⟨he₁, he₂⟩ := trialSaturatedSoftShell_support p (scale i) _
    (trialSoftMultiplier_energy_support x d A.profiles A.a_pos A.carrierStart i)
    (trialSoft_active_sandwich (trialSoftEnergyProjection_selfAdjoint x a i) hL
      (trialSoftMultiplier_energy_support x d A.profiles A.a_pos A.carrierStart i))
  obtain ⟨ha₁, ha₂⟩ := trialSaturatedSoftShell_support p (scale i) _
    (trialSoftMultiplier_active_support x d A hi)
    (trialSoft_active_sandwich A.projection.1 hL (trialSoftMultiplier_active_support x d A hi))
  refine ⟨trialSaturatedSoftShell_selfAdjoint _ _ _ hN hL, he₁, he₂, ha₁, ha₂, ?_, ?_⟩
  · exact trialSaturatedSoftShell_bound p (by unfold scale; positivity) (Real.exp_nonneg _) hε
      A.a_pos hb hN hNC (trialSoftMultiplier_bound x d A.profiles A.a_pos A.carrierStart i) hp
  · exact trialSaturatedSoftShell_decaysOnFree x p hp0 _ _ N L hdisp
      (trialSoftMultiplier_free x d A.profiles A.a_pos A.carrierStart i)

private theorem trialSoftStage_margin {W : Windows} (hs : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (i : ℕ) : 3 * Real.exp (-(W.stage (scale i) : ℝ)) ≤ 1 := by
  have h₃ : (3 : ℝ) ≤ W.stage (scale i) := by
    exact_mod_cast hs (scale i) (by unfold scale; positivity)
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  linarith [Real.add_one_le_exp (W.stage (scale i) : ℝ)]

/-- Given the bounded compressed Wick rows, choose the saturation polynomials
and assemble the entire soft part as a relatively bounded dyadic interaction.
Its size and its two free end limits hold on the original realized carrier. -/
theorem exists_trialSoftShellBounds {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    {b : ℝ} (hb : 0 < b) (N : ℕ → Op x.H) (hN : ∀ i, IsSelfAdjoint (N i))
    (hdisp : ∀ i, Canonical.CellFrame.decaysOnFree x (N i)) :
    ∃ p : ℕ → ℝ[X],
      (∀ i, (p i).eval 0 = 0) ∧
      (∀ i k, k ≤ d.windows.stage (scale i) → ∀ y ∈ Icc (-(b*a^3)) (b*a^3),
        |iteratedDeriv k (p i).eval y - iteratedDeriv k id y| ≤
          Real.exp (-8 * (d.windows.stage (scale i) : ℝ)^4) * b*a^3) ∧
      let C := fun i => if m ≤ i then trialSoftShell x d A i (p i) (N i) else 0
      TrialShellBounds x.F.energy C (c.mass*a) (48*b/c.mass) ∧
        ∀ i, Canonical.CellFrame.decaysOnFree x (C i) := by
  let B := b*a^3
  have ha := A.a_pos
  have hB : 0 < B := mul_pos hb (pow_pos ha _)
  have hP (i : ℕ) := exists_trialSaturation hB (le_max_left B ‖N i‖)
    (show 0 < Real.exp (-8 * (d.windows.stage (scale i) : ℝ)^4) * b*a^3 by positivity)
    (d.windows.stage (scale i))
  choose p hp0 hpbound hpjets using hP
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  refine ⟨p, hp0, hpjets, ⟨mul_pos hm A.a_pos, by positivity, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    split_ifs with hi
    · obtain ⟨_, h₁, h₂, _⟩ := trialSoftShell_spec x d A hi (p i) (hN i) (hdisp i) (hp0 i)
        hb.le (le_max_right B ‖N i‖) (by simpa [B, mul_assoc] using hpbound i)
        (trialSoftStage_margin A.stage_min i)
      exact ⟨h₁, h₂⟩
    · simp
  · intro i
    split_ifs with hi
    · obtain ⟨_, _, _, _, _, hprice, _⟩ := trialSoftShell_spec x d A hi (p i) (hN i) (hdisp i)
        (hp0 i) hb.le (le_max_right B ‖N i‖) (by simpa [B, mul_assoc] using hpbound i)
        (trialSoftStage_margin A.stage_min i)
      refine hprice.trans (le_of_eq ?_)
      simp only [scale]
      field_simp; ring
    · rw [norm_zero]
      positivity
  · intro i
    split_ifs with hi
    · exact trialSaturatedSoftShell_selfAdjoint _ _ _ (hN i)
        (trialSoftMultiplier_selfAdjoint x d A.profiles A.a_pos A.carrierStart i)
    · exact IsSelfAdjoint.zero _
  · intro i
    dsimp only
    split_ifs with hi
    · exact trialSaturatedSoftShell_decaysOnFree x (p i) (hp0 i) _ _ (N i) _ (hdisp i)
        (trialSoftMultiplier_free x d A.profiles A.a_pos A.carrierStart i)
    · intro out v
      simpa only [zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ _)

end QG.Scalar.Scattering
