import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadSelectedWeyl

/-! Recovery of a detector overlap from two nearby displaced columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Scalar.Laboratory
open private hit_cut_idem from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
open private wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

/-- The detector overlap bound holds uniformly at sufficiently large real `B`
for every measurable band and every unit detector supported there. -/
theorem broad_separation :
    ∀ᶠ B : ℝ in atTop, ∀ {V : Set Space3} (hV : MeasurableSet V) {m n : ℕ},
      (m : ℝ) ≤ B^(3/2 : ℝ) → (n : ℝ) ≤ B^(3/2 : ℝ) →
      ∀ {f g e : Amp}, Amplitude f → Amplitude g → Amplitude e → pairAmp e e = 1 →
        (∀ᵐ k ∂volume, k ∉ V → e k = 0) → ∀ {v w : completedHilbert.E},
        ‖v‖ ≤ 2 → 3/4 ≤ ‖w‖ →
        ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (m : ℝ)) v = v →
        ((relativeEntry_countBandNumber V hV).spectral completedSectors).P (Iic (n : ℝ)) w = w →
        ‖completedSectors.displacement f v - completedSectors.displacement g w‖ ≤ 1/2 →
        |(pairAmp f e).re - (pairAmp g e).re| ≤ B^(7/8 : ℝ) := by
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    broad_selected_suppression completedSectors (K := 1) one_pos 1] with B hB hSuppress
  intro V hV m n hm hn f g e hf hg he heUnit heBand v w hv hw hvBand hwBand hNear
  by_contra! hFar
  let E : Fin 1 → Amp := fun _ => e
  have hE (i : Fin 1) : Amplitude (E i) := he
  have hOrth (i j : Fin 1) : pairAmp (E i) (E j) = if i = j then 1 else 0 := by
    rw [Subsingleton.elim i j, ite_eq_left rfl]
    exact heUnit
  have hSupport (i : Fin 1) : ∀ᵐ k ∂volume, k ∉ V → E i k = 0 := heBand
  have hRelative : Amplitude (f - g) := amplitude_sub hf hg
  have hOverlap : B^(7/8 : ℝ) ≤ |(pairAmp (f - g) (E 0)).re| := by
    change B^(7/8 : ℝ) ≤ |(pairAmp (f - g) e).re|
    rw [sub_eq_add_neg, pair_add_left hf (amplitude_neg hg) he,
      show -g = (-1 : ℂ) • g from (neg_one_smul ℂ g).symm, pair_smul_left,
      map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, Complex.sub_re]
    exact hFar.le
  let P := newton_hit_occupation_cut completedSectors E hE hOrth n
  have hPw : P w = w := broad_selected_of_band completedSectors E hE hOrth hV hSupport n hwBand
  have hP : IsStarProjection P := by
    constructor
    · change P.comp P = P
      exact hit_cut_idem completedSectors E hE hOrth n
    · change star P = P
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact wickOccupationCut_adjoint _ n
  let u := completedSectors.displacement (f - g) v
  let z := ordinaryPhase (-g) f
  have hSmall : ‖P u‖ ≤ B⁻¹ * ‖v‖ := by
    simpa only [P, u, pow_one] using hSuppress (m := n) (n := m)
      (by rwa [one_mul]) (by rwa [one_mul]) E hE hOrth hV hSupport 0 hRelative hOverlap v hvBand
  have hz : ‖z‖ = 1 := by
    unfold z ordinaryPhase
    rw [neg_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  let U := (completedSectors.displacement g).symm
  have hU : U (completedSectors.displacement f v) = z • u := by
    dsimp only [U, z, u]
    rw [completedSectors.displacement_symm hg,
      completedSectors.displacement_mul (amplitude_neg hg) hf,
      add_comm (-g) f, ← sub_eq_add_neg]
  have hDiff : U (completedSectors.displacement f v - completedSectors.displacement g w) =
      z • u - w := by
    rw [map_sub, hU]
    rw [show U (completedSectors.displacement g w) = w from
      (completedSectors.displacement g).symm_apply_apply w]
  have hClose : ‖z • u - w‖ ≤ 1/2 := by
    rwa [← hDiff, U.norm_map]
  have hCutClose : ‖P (z • u) - w‖ ≤ 1/2 := by
    rw [← hPw, ← map_sub]
    calc
      ‖P (z • u - w)‖ ≤ ‖z • u - w‖ := by
        simpa only [one_mul] using P.le_of_opNorm_le hP.norm_le (z • u - w)
      _ ≤ 1/2 := hClose
  have hCutSmall : ‖P (z • u)‖ ≤ 1/8 := by
    rw [map_smul, norm_smul, hz, one_mul]
    have hBpos : 0 < B := by linarith
    calc
      ‖P u‖ ≤ B⁻¹ * ‖v‖ := hSmall
      _ ≤ B⁻¹ * 2 := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hBpos.le)
      _ = 2 / B := inv_mul_eq_div _ _
      _ ≤ 1/8 := (div_le_iff₀ hBpos).mpr (by linarith)
  have hBound : ‖w‖ ≤ ‖P (z • u)‖ + ‖P (z • u) - w‖ := norm_le_norm_add_norm_sub _ _
  linarith only [hw, hBound, hCutSmall, hCutClose]

end QG.Scalar.Dynamics.Radiation
