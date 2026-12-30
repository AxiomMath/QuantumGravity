import QG.Scalar.Fields.Newton.Cubic.NewtonCenterMargin

/-! The protected square margin at arbitrary marks and nearby fitted centres. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private newton_center_eq_of_annular_means from QG.Scalar.Fields.Newton.Cubic.NewtonCenterMargin
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem marked_physical_center_bound
    (hAssigned : Assigned x factors) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (D : Set History)
    (hGood : Canonical.GoodFamily e D) :
    ∃ M ≥ (0 : ℝ), 2 * M + 2 < J ∧
      ∀ᶠ L : ℝ in atTop, ∀ (_ : 0 < L) (d : History), d ∈ D → ∀ h, Mark d h →
        normAmp (weightedAmp (centre A (L • dilate L (toAmp c (Canonical.follow e h))))
          (ScalarModel.BH.frequency c)) ^ 2 ≤ M := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  obtain ⟨M, hM, hJ, hFamily⟩ := hProtect.bound
  refine ⟨M, hM, hJ, ?_⟩
  filter_upwards [hFamily D hGood] with L hProtected
  intro hL d hd h hh
  let u := L • dilate L (toAmp c (Canonical.follow e h))
  have hu : Amplitude u := line_valid (dilate_valid hL (mark_toAmp e hGood hd hh)) L
  obtain ⟨g, hg, hMean, _, hBound⟩ := hProtected d hd h hh
  have hCut : x.J.symm (w.W u x.o) = A.W S B u S.vac := by
    rw [← hJVac, field_action x A S B hx w hu, x.J.symm_apply_apply]
  have hCenter : g =ᵐ[volume] centre A u := by
    apply newton_center_eq_of_annular_means hg (centre_valid A hu)
    intro b hb
    have hActual := (hMean b hb).2
    change rawMean (w.freeΦ b) (x.J.symm (w.W u x.o)) = _ at hActual
    rw [hCut] at hActual
    have hOrdinary := (centre_mean A S B hu hb.1 (field_ordinary x A S B hx w hb.1)).2
    linarith [hActual.symm.trans hOrdinary]
  have hWeighted : weightedAmp g (ScalarModel.BH.frequency c) =ᵐ[volume]
      weightedAmp (centre A u) (ScalarModel.BH.frequency c) :=
    hCenter.mono fun k hk => by simp only [weightedAmp, hk]
  change normAmp (weightedAmp (centre A u) (ScalarModel.BH.frequency c)) ^ 2 ≤ M
  rwa [normAmp_congr hWeighted] at hBound

/-- One threshold supplies the normalized square margin at every mark
of every history in the given good family. -/
theorem marked_center_margin
    (hAssigned : Assigned x factors) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (D : Set History)
    (hGood : Canonical.GoodFamily e D) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (d : History), d ∈ D → ∀ h, Mark d h →
      responseCoherentSquareCenter
          (responseLargeKickCenterLabel A hL (toAmp c (Canonical.follow e h))) +
        (c.length ^ 2)⁻¹ ≤ (J / 2) / c.length ^ 2 := by
  have hLength : 0 < c.length ^ 2 :=
    pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2
  obtain ⟨M, _, hJ, hBound⟩ :=
    marked_physical_center_bound hAssigned w e A S B hx hProtect D hGood
  filter_upwards [hBound] with L hProtected
  intro hL d hd h hh
  have hPhysical := hProtected hL d hd h hh
  rw [newton_center_frequency_identity A hL] at hPhysical
  apply (le_div_iff₀ hLength).2
  rw [add_mul, inv_mul_cancel₀ hLength.ne', mul_comm (responseCoherentSquareCenter _)]
  linarith

/-- A vanishing error in the physical frequency-weighted centre norms
preserves half the normalized margin on fitted marked columns. -/
theorem fitted_center_margin
    (hAssigned : Assigned x factors) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (D : Set History)
    (hGood : Canonical.GoodFamily e D)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (d h : ℕ → History) (hd : ∀ n, d n ∈ D) (hh : ∀ n, Mark (d n) (h n))
    (f : ℕ → Amp)
    (hFit : Tendsto (fun n =>
      normAmp (weightedAmp (centre A (L n • dilate (L n) (f n))) (ScalarModel.BH.frequency c)) -
      normAmp (weightedAmp (centre A (L n • dilate (L n) (toAmp c (Canonical.follow e (h n)))))
        (ScalarModel.BH.frequency c))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      responseCoherentSquareCenter (responseLargeKickCenterLabel A (hp n) (f n)) +
        (c.length ^ 2)⁻¹ / 2 ≤ (J / 2) / c.length ^ 2 := by
  have hLength : 0 < c.length ^ 2 :=
    pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2
  obtain ⟨M, hM, hJ, hBound⟩ :=
    marked_physical_center_bound hAssigned w e A S B hx hProtect D hGood
  have hSlack : M < J / 2 - 1 / 2 := by linarith
  let δ := Real.sqrt (J / 2 - 1 / 2) - Real.sqrt M
  have hδ : 0 < δ := sub_pos.mpr (Real.sqrt_lt_sqrt hM hSlack)
  filter_upwards [hL.eventually hBound, hFit.eventually_lt_const hδ] with n hProtected hError
  let actual := normAmp
    (weightedAmp (centre A (L n • dilate (L n) (toAmp c (Canonical.follow e (h n)))))
      (ScalarModel.BH.frequency c))
  let fitted := normAmp
    (weightedAmp (centre A (L n • dilate (L n) (f n))) (ScalarModel.BH.frequency c))
  have hActual : actual ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (hProtected (hp n) (d n) (hd n) (h n) (hh n))
  change fitted - actual < δ at hError
  have hFitted : fitted < Real.sqrt (J / 2 - 1 / 2) := by
    linarith only [hActual, hError, show δ = Real.sqrt (J / 2 - 1 / 2) - Real.sqrt M from rfl]
  have hFittedNonneg : 0 ≤ fitted := Real.sqrt_nonneg _
  have hSquare : fitted ^ 2 ≤ J / 2 - 1 / 2 :=
    (Real.le_sqrt hFittedNonneg (hM.trans hSlack.le)).mp hFitted.le
  dsimp only [fitted] at hSquare
  rw [newton_center_frequency_identity A (hp n)] at hSquare
  apply (le_div_iff₀ hLength).2
  rw [add_mul, div_mul_eq_mul_div, inv_mul_cancel₀ hLength.ne',
    mul_comm (responseCoherentSquareCenter _)]
  linarith

end QG.Scalar.Fields
