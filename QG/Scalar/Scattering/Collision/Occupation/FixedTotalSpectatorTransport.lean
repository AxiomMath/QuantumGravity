import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreDilation
import QG.Scalar.Scattering.Collision.Occupation.OccupationFibreLorentz
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart

/-! Transport the conserving measure, with one Jacobian per shared spectator. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson

open private nullVec_dilate from QG.Scalar.Scattering.Collision.Occupation.OccupationFibreDilation

private def mapLeg (L : Lorentz) (m : ℝ) (k : Space3) : Space3 :=
  momentumMap L (m • k)

private def mapShell (L : Lorentz) (m : ℝ) {n : ℕ} (p : Shell n) : Shell n :=
  fun i => mapLeg L m (p i)

private def mapSpectatorShells (L : Lorentz) (m : ℝ) (a b n : ℕ)
    (q : SpectatorShells a b n) : SpectatorShells a b n :=
  (mapShell L m q.1, mapShell L m q.2)

private theorem measurable_mapLeg (L : Lorentz) (m : ℝ) : Measurable (mapLeg L m) :=
  (continuous_momentumMap L).measurable.comp (measurable_id.const_smul m)

private theorem measurable_mapShell (L : Lorentz) (m : ℝ) (n : ℕ) :
    Measurable (mapShell L m (n := n)) :=
  Measurable.of_eval fun i => (measurable_mapLeg L m).comp (measurable_pi_apply i)

private theorem measurable_mapSpectatorShells (L : Lorentz) (m : ℝ) (a b n : ℕ) :
    Measurable (mapSpectatorShells L m a b n) :=
  ((measurable_mapShell L m _).comp measurable_fst).prodMk
    ((measurable_mapShell L m _).comp measurable_snd)

private theorem mapShell_snoc (L : Lorentz) (m : ℝ) {n : ℕ} (q : Shell n) (k : Space3) :
    mapShell L m (Fin.snoc q k) = Fin.snoc (mapShell L m q) (mapLeg L m k) := by
  funext i
  cases i using Fin.lastCases <;> simp [mapShell]

private theorem mapSpectatorShells_snoc (L : Lorentz) (m : ℝ) (a b n : ℕ)
    (q : SpectatorShells a b n) (k : Space3) :
    mapSpectatorShells L m a b (n+1) (snocSharedSpectator a b n q k) =
      snocSharedSpectator a b n (mapSpectatorShells L m a b n q) (mapLeg L m k) :=
  Prod.ext (mapShell_snoc L m q.1 k) (mapShell_snoc L m q.2 k)

private theorem lintegral_occupationFibre_transform (L : Lorentz) {m : ℝ} (hm : 0 < m)
    (n : ℕ) (P : Four) {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂occupationFibreMeasure n (L.L (m • P))) =
      ENNReal.ofReal (m^(2*n)) * ∫⁻ q, F (mapShell L m q) ∂occupationFibreMeasure n P := by
  have hg : Measurable (fun q : Shell (2+n) => F (fun i => momentumMap L (q i))) :=
    hF.comp (Measurable.of_eval fun i =>
      (continuous_momentumMap L).measurable.comp (measurable_pi_apply i))
  rw [lintegral_occupationFibreMeasure _ _ hF, occupationFibreIntegral_lorentz L n (m • P) hF,
    occupationFibreIntegral_dilate hm n P hg]
  exact congrArg (ENNReal.ofReal (m^(2*n)) * ·)
    (lintegral_occupationFibreMeasure n P (hF.comp (measurable_mapShell L m _))).symm

private theorem lintegral_fixedTotalSpectatorIntegral_transform (L : Lorentz) {m : ℝ} (hm : 0 < m)
    (a b n : ℕ) (P : Four) {F : SpectatorShells a b n → ℝ≥0∞} (hF : Measurable F) :
    fixedTotalSpectatorIntegral a b n (L.L (m • P)) F =
      ENNReal.ofReal (m^(2*(a+b+n))) * fixedTotalSpectatorIntegral a b n P
        (fun q => F (mapSpectatorShells L m a b n q)) := by
  induction n generalizing P with
  | zero =>
    let Q := L.L (m • P)
    let J (u : Shell (2+a)) := ∫⁻ v, F (u,v) ∂occupationFibreMeasure b Q
    have hJ : Measurable J := hF.lintegral_prod_right'
    change (∫⁻ u, J u ∂occupationFibreMeasure a Q) = _
    rw [lintegral_occupationFibre_transform L hm a P hJ]
    have he (u : Shell (2+a)) : J (mapShell L m u) =
        ENNReal.ofReal (m ^ (2*b)) * ∫⁻ v, F (mapShell L m u, mapShell L m v)
          ∂occupationFibreMeasure b P :=
      lintegral_occupationFibre_transform L hm b P (hF.comp (measurable_const.prodMk measurable_id))
    simp only [he, fixedTotalSpectatorIntegral, mapSpectatorShells]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hm.le _), ← pow_add, show 2*a+2*b = 2*(a+b+0) by omega]
  | succ n ih =>
    let Q (k : Space3) := L.L (m • P) - nullVec k
    let G (k : Space3) := fixedTotalSpectatorIntegral a b n (Q k)
      (fun q => F (snocSharedSpectator a b n q k))
    have hQ : Measurable Q := by unfold Q nullVec; fun_prop
    have hFsnoc : Measurable (fun z : Space3 × SpectatorShells a b n =>
        F (snocSharedSpectator a b n z.2 z.1)) :=
      hF.comp ((measurable_snocSharedSpectator a b n).comp measurable_swap)
    have hG : Measurable G := measurable_fixedTotalSpectatorIntegral_param a b n hQ hFsnoc
    change (∫⁻ k, G k ∂radialLegMeasure) = _
    have hLorentz : Measurable (fun k => G (momentumMap L k)) :=
      hG.comp (continuous_momentumMap L).measurable
    rw [lintegral_radialLegMeasure_lorentz L hG, lintegral_radialLegMeasure_dilate hm hLorentz]
    have hGk (k : Space3) : G (mapLeg L m k) =
        ENNReal.ofReal (m ^ (2*(a+b+n))) * fixedTotalSpectatorIntegral a b n (P-nullVec k)
          (fun q => F (mapSpectatorShells L m a b (n+1) (snocSharedSpectator a b n q k))) := by
      have hFk : Measurable (fun q => F (snocSharedSpectator a b n q (mapLeg L m k))) :=
        hFsnoc.comp (measurable_const.prodMk measurable_id)
      dsimp only [G,Q]
      rw [show nullVec (mapLeg L m k) = L.L (m • nullVec k) from by
          rw [mapLeg, ← momentum_null L, nullVec_dilate hm.le],
        ← map_sub, ← smul_sub, ih _ hFk]
      simp only [mapSpectatorShells_snoc]
    change ENNReal.ofReal (m^2) * (∫⁻ k, G (mapLeg L m k) ∂occupationLegMeasure) = _
    simp only [hGk, fixedTotalSpectatorIntegral]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hm.le _), ← pow_add,
      show 2+2*(a+b+n) = 2*(a+b+(n+1)) by omega]

/-- The conserving measure of a fixed-total Wick entry has degree
`2*(a+b+n)`. The two active phase measures contribute `a+b`, and the
`n` shared spectators contribute once. -/
theorem fixedTotalSpectatorMeasure_shellEquiv (a b n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    fixedTotalSpectatorMeasure a b n P = ENNReal.ofReal (invariantMass P^(2*(a+b+n))) •
      Measure.map ((fixedTotalShellEquiv (a+n) P hP).prodCongr
        (fixedTotalShellEquiv (b+n) P hP)) (fixedTotalSpectatorMeasure a b n (1,0)) := by
  let L := pairBoost P hP
  let m := invariantMass P
  let e := (fixedTotalShellEquiv (a+n) P hP).prodCongr (fixedTotalShellEquiv (b+n) P hP)
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have he : (e : SpectatorShells a b n → SpectatorShells a b n) = mapSpectatorShells L m a b n := rfl
  have hP' : L.L (m • ((1 : ℝ), (0 : Space3))) = P := by
    rw [show m • ((1 : ℝ), (0 : Space3)) = (m,0) by simp [Prod.smul_mk]]
    exact boostTo_mass_rest P hP
  ext s hs
  let F : SpectatorShells a b n → ℝ≥0∞ := s.indicator 1
  have hF : Measurable F := measurable_one.indicator hs
  have hFchange : fixedTotalSpectatorIntegral a b n P F =
      ENNReal.ofReal (m^(2*(a+b+n))) * fixedTotalSpectatorIntegral a b n (1,0)
        (F ∘ mapSpectatorShells L m a b n) :=
    (congrArg (fun Q => fixedTotalSpectatorIntegral a b n Q F) hP').symm.trans
      (lintegral_fixedTotalSpectatorIntegral_transform L hm a b n (1,0) hF)
  rw [← lintegral_indicator_one hs, lintegral_fixedTotalSpectatorMeasure _ _ _ _ hF, hFchange,
    Measure.smul_apply, ← lintegral_indicator_one hs, lintegral_map hF e.measurable]
  simp only [smul_eq_mul, he, ← lintegral_fixedTotalSpectatorMeasure _ _ _ _
    (hF.comp (measurable_mapSpectatorShells L m a b n))]
  rfl

/-- Change variables in a Wick entry with the exact conserving measure. -/
theorem integral_fixedTotalSpectatorMeasure_shellEquiv (a b n : ℕ) (P : Four)
    (hP : P ∈ futureCone) {F : SpectatorShells a b n → ℂ} (hF : Measurable F) :
    (∫ q, F q ∂fixedTotalSpectatorMeasure a b n P) = invariantMass P^(2*(a+b+n)) •
      ∫ q : SpectatorShells a b n, F (fixedTotalShellEquiv (a+n) P hP q.1,
        fixedTotalShellEquiv (b+n) P hP q.2) ∂fixedTotalSpectatorMeasure a b n (1,0) := by
  let e := (fixedTotalShellEquiv (a+n) P hP).prodCongr (fixedTotalShellEquiv (b+n) P hP)
  rw [fixedTotalSpectatorMeasure_shellEquiv a b n P hP, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (invariantMass_pos_of_future P hP).le _),
    integral_map e.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

end QG.Scalar.Scattering
