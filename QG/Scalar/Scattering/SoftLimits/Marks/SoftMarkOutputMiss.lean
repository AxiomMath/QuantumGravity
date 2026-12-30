import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchange
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift

open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

set_option maxHeartbeats 850000 in
/-- A rejected output ordering makes the divided sample eventually zero pointwise. -/
theorem softMark_output_miss {c : Constants} {D : RareGapCut} {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) {P Q : Set (Shell 2)} (hard : Hard P Q)
    {F : Set (Sector 2)} (hf : SmoothPackets c F P) {r R : ℝ} (G : SoftMarkCutoff c P Q r R)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t s d : ℕ → ℝ)
    {u : ℕ → Sector 2} (hu : ∀ j, u j ∈ F)
    (Y : SoftMarkArrow) (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4))
    (hmiss : ∀ (q : Shell 2) (k p : Space3) (L H : ℝ), L ≤ H → ‖k‖ ≤ L →
      let x := Fin.append q (![k] : Shell 1) ∘ ρ
      let y := fastTreeDaughters x p ∘ η
      (‖x 0‖ ≤ L → ‖p‖ ≤ H ∧ ‖x 0-p‖ ≤ H) →
      (∀ i, H < ‖(![y 0,y 1,y 3] : Shell 3) i‖) → False)
    (i : Fin 2) (l : Spins 4) (h : Spins 2) (X : SoftMarkArrow)
    (π : Equiv.Perm (Fin 3)) (m : Spins 2) (σ : Equiv.Perm (Fin 2)) :
    SoftMarkJoined c D B a s d Y ρ η G.weight i l h
      (fun j => softMarkSplitValue c D X π σ m j (a j) (t j) (u j)) := by
  unfold SoftMarkJoined
  refine (SoftMarkSum.zero _).congr (.of_forall fun _ => rfl) ?_
  have hZero := ha.mono_right nhdsWithin_le_nhds
  have hSmall : Tendsto (fun j => a j * G.M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hZero.mul_const G.M
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    hZero.eventually_le_const (zero_lt_one : (0:ℝ) < 1),
    hSmall.eventually_le_const (zero_lt_one : (0:ℝ) < 1),
    ha.eventually (softMark_shift_location (c := c) hB hb hard D hstage
      (ε := 1) (zero_lt_one : (0:ℝ) < 1)),
    ha.eventually (SoftMarkArrow.locality c D hstage (p := 5) (q := 4) (by norm_num) (by norm_num))]
    with j hj hOne hSmall' hLocation hLocal
  funext x p z
  symm
  by_contra hn
  let x' := softMarkExit (a j) ρ x
  let p' := a j • p
  let y := softMarkPoint (a j) ρ η x p
  let k := softMarkSlot c y
  let v := softMarkLegs c y i z ∘ π
  change softMarkOuter c D Y j (a j) (s j) (G.weight x) (x' 0) p' *
    (softMarkEntryFactor c B (d j) k i l h z *
      softMarkSplitValue c D X π σ m j (a j) (t j) (u j) (softMarkLegs c y i z)) ≠ 0 at hn
  obtain ⟨hOuter, hProbe⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hEntry, hSplit⟩ := mul_ne_zero_iff.mp hProbe
  have hWeight : G.weight x ≠ 0 := by
    intro hw
    exact hOuter (by simp only [softMarkOuter, hw, Complex.ofReal_zero, zero_mul])
  have hY : Y.value c D j 1 (p',x' 0-p') ≠ 0 := by
    intro hy
    exact hOuter (by simp only [softMarkOuter, hy, mul_zero])
  have hg : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k z ∧ future (shifted c k i z.1) := by
    by_contra hg
    exact hEntry (by simp only [softMarkEntryFactor, ite_eq_right hg])
  change cis (t j * softMarkSplitGap v) *
    (X.value c D j 1 (v 0,v 1) *
      cartesian c (rescalePacket (a j) (u j)) (fastTreeIncident v ∘ σ) m) ≠ 0 at hSplit
  obtain ⟨hX, hU⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hSplit).2
  have hj₀ : 0 < a j := hj
  have hCut : (a j)⁻¹ • fastTreeIncident v ∈ softMarkPairCut c P := by
    apply softMark_incident_mem hard.1 hf (hu j) (σ := σ) (i := m)
    intro hz
    apply hU
    have hPerm : (a j)⁻¹ • (fastTreeIncident v ∘ σ) =
        ((a j)⁻¹ • fastTreeIncident v) ∘ σ := rfl
    simp only [cartesian_rescale c (a j) hj₀ (u j), dilatedSector, hPerm, hz, mul_zero]
  have hHard : ∀ b, a j ^ 4 < ‖(![y 0,y 1,y 3] : Shell 3) b‖ := by
    have hLocated := (hLocation j X π k (y 3) i z hg.1 hg.2.1 hg.2.2.2.1 hX hCut).1
    have hFirst : firstTwo k = c.hbar • (![y 0,y 1] : Shell 2) := by
      funext b
      fin_cases b <;> rfl
    have hOutput : Fin.snoc (c.hbar⁻¹ • firstTwo k) (y 3) = (![y 0,y 1,y 3] : Shell 3) := by
      rw [hFirst, smul_smul, inv_mul_cancel₀ c.quantum.ne', one_smul]
      funext b
      fin_cases b <;> rfl
    simpa only [hOutput] using hLocated
  have hDaughters (hx : ‖x' 0‖ ≤ a j ^ 5) : ‖p'‖ ≤ a j ^ 4 ∧ ‖x' 0-p'‖ ≤ a j ^ 4 := by
    have hParent : ‖(![p',x' 0-p',p'+(x' 0-p')] : Shell 3) 2‖ ≤ a j ^ (5:ℝ) := by
      change ‖p'+(x' 0-p')‖ ≤ _
      rwa [add_sub_cancel, Real.rpow_ofNat]
    have h₀ := hLocal j Y p' (x' 0-p') 2 0 hY hParent
    have h₁ := hLocal j Y p' (x' 0-p') 2 1 hY hParent
    rw [Real.rpow_ofNat] at h₀ h₁
    exact ⟨h₀,h₁⟩
  let k' := (a j)^6 • x.1 0
  have hk' : ‖k'‖ ≤ a j ^ 5 := by
    have hScaled : a j * ‖x.1 0‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (G.band hWeight).1.2 hj₀.le).trans hSmall'
    change ‖(a j)^6 • x.1 0‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hj₀.le 6), pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg hj₀.le 5) hScaled
  have hExit : x' = Fin.append (a j • x.2) (![k'] : Shell 1) ∘ ρ := by
    have hSoft : (a j)^6 • x.1 = (![k'] : Shell 1) := by
      funext b
      fin_cases b
      rfl
    change Fin.append (a j • x.2) ((a j)^6 • x.1) ∘ ρ = _
    rw [hSoft]
  have hPowers : a j ^ 5 ≤ a j ^ 4 := pow_le_pow_of_le_one hj₀.le hOne (by decide)
  apply hmiss (a j • x.2) k' p' (a j ^ 5) (a j ^ 4) hPowers hk'
  · simpa only [hExit] using hDaughters
  · have hy : y = fastTreeDaughters x' p' ∘ η := rfl
    simpa only [hy, hExit] using hHard

end QG.Scalar.Scattering
