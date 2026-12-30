import QG.Scalar.Scattering.Clustering.FastConversionStrong
import QG.Scalar.Scattering.Clustering.FastConversionScaled
import QG.Scalar.Scattering.Clustering.FastConversionSplice

/-! Independent signed dates for the physical pair conversion. Work at
the prescribed width of each band and keep the spectator unchanged. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Canonical.LogMass

open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem conversion_adjoint_free (T : Op x.H) (t : ℝ) :
    (delayFreeConjugate x T t).adjoint = delayFreeConjugate x T.adjoint t := by
  rw [← star_eq_adjoint, delayFreeConjugate, star_mul, star_mul]
  simp only [star_eq_adjoint, delay_free_adjoint, neg_neg, mul_assoc, delayFreeConjugate]

private theorem conversion_signed_scalar (out : Bool) :
    (if out then -Complex.I / 2 else Complex.I / 2) -
      (if !out then -Complex.I / 2 else Complex.I / 2) =
      (if out then -Complex.I else Complex.I) := by
  cases out <;> simp <;> ring

private theorem conversion_scaled_sum (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data)
    (D : ℝ) (n : ℕ) (X : ℝ → Op x.H)
    (hsum : ∀ a u v, HasSum (fun k => RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
        (fastConversionKernel d A c D k a)) n u v) ⟪v, X a u⟫_ℂ)
    {a : ℝ} (ha : 0 < a) (u v : x.H.E) (t : ℝ) :
    let U := x.F.free t (x.F.scaling a⁻¹ u)
    let V := x.F.free t (x.F.scaling a⁻¹ v)
    boundedEnergy x (a*D) U → boundedEnergy x (a*D) V → fastTwoScalars x U = U →
    (∀ᵐ l ∂volume, ∀ i, x.F.wave (2+n) V l i ≠ 0 → ∀ j, i j ≠ sc) →
    HasSum (fun k => RadialForms.lifted x
      (RadialForms.active p ϑ (some (ActiveBands.width d (2*k+1)))
        (ActiveBands.block d A c (2*k+1) 2 2)) n U V)
      ((a : ℂ)^2 * ⟪v, delayFreeConjugate x (X a) (a*t) u⟫_ℂ) := by
  intro U V hu hv hsc ht
  rw [delayFreeConjugate_apply, ← delay_free_adjoint, adjoint_inner_right]
  exact ((hsum a (x.F.free (a*t) u) (x.F.free (a*t) v)).mul_left ((a : ℂ)^2)).congr_fun
    fun k => fastConversion_scaled S hF p ϑ d A n k ha u v t hu hv hsc ht

/-- The difference of the two actual insertion derivative pairings is
the scaled conversion up to the nonconverting six-leg error. Both
strong limits identify the angular half-tree operator at scale zero. -/
theorem fastConversion_difference
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (D : ℝ) (n : ℕ) (hn : n ≤ 1)
    {a t s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun j => a j * t j) atTop (times out))
    (hs : Tendsto (fun j => a j * s j) atTop (times (!out))) :
    ∃ (T : ℕ → Op x.H) (Y : Op x.H) (C : ℝ),
      (∀ j, ‖T j‖ ≤ C) ∧
      (∀ u v, HasSum (fun k => RadialForms.lifted x
        (RadialForms.entry p (fastConversionKernel d A c D k 0)) n u v) ⟪v, Y u⟫_ℂ) ∧
      (∀ u, Tendsto (fun j => T j u) atTop
        (𝓝 ((if out then -Complex.I else Complex.I) • Y u))) ∧
      (∀ v, Tendsto (fun j => (T j).adjoint v) atTop
        (𝓝 (conj (if out then -Complex.I else Complex.I) • Y.adjoint v))) ∧
      ∃ η > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ j, 0 < a j → 0 < a j * D → a j * D ≤ η →
        ∀ u v : x.H.E,
          let U := x.F.scaling (a j)⁻¹ u
          let V := x.F.scaling (a j)⁻¹ v
          boundedEnergy x (a j * D) U → boundedEnergy x (a j * D) V →
          x.F.number.P {((2+n : ℕ) : ℝ)} U = U → x.F.number.P {((2+n : ℕ) : ℝ)} V = V →
          fastTwoScalars x U = U →
          (∀ r : ℝ, ∀ᵐ l ∂volume, ∀ i, x.F.wave (2+n) (x.F.free r V) l i ≠ 0 → ∀ b, i b ≠ sc) →
          ∀ y z, HasDerivAt (fun r => L.insert.run r (x.F.free (t j) U)) y 0 →
            HasDerivAt (fun r => L.insert.run r (x.F.free (s j) U)) z 0 →
            ‖(⟪x.F.free (t j) V, y⟫_ℂ - ⟪x.F.free (s j) V, z⟫_ℂ) -
              (a j : ℂ)^2 * ⟪v, T j u⟫_ℂ‖ ≤ K * (a j * D)^3 * ‖u‖ * ‖v‖ := by
  obtain ⟨X,Y,C,hC,hX,hY,hlim⟩ := fastConversion_strong p A ϑ d D n
  obtain ⟨η,hη,K,hK,hprice⟩ := fastConversion_splice L hp h
  let F (j : ℕ) (r : ℝ) := delayFreeConjugate x (X (a j)) (a j * r)
  have hbound (j : ℕ) (r : ℝ) : ‖F j r‖ ≤ C := by
    apply le_trans _ (hC (a j))
    exact opNorm_le_bound _ (norm_nonneg _) (delayFreeConjugate_bound x _ _)
  obtain ⟨h₁,h₁'⟩ := hlim out ha ht
  obtain ⟨h₂,h₂'⟩ := hlim (!out) ha hs
  refine ⟨fun j => F j (t j) - F j (s j), Y, C+C,
    fun j => (norm_sub_le _ _).trans (add_le_add (hbound j _) (hbound j _)), hY,
    ?_, ?_, η,hη,2*K,by positivity,?_⟩
  · intro u
    simpa only [F, sub_apply, ← sub_smul, conversion_signed_scalar] using (h₁ u).sub (h₂ u)
  · intro v
    simp only [F, map_sub, sub_apply, conversion_adjoint_free]
    simpa only [← sub_smul, ← map_sub, conversion_signed_scalar] using (h₁' v).sub (h₂' v)
  · intro j hj he hsmall u v U V hu hv hnu hnv hsc htensor y z hy hz
    have hentry (r : ℝ) (w : x.H.E)
        (hw : HasDerivAt (fun b => L.insert.run b (x.F.free r U)) w 0) :
        ‖⟪x.F.free r V, w⟫_ℂ - (a j : ℂ)^2 * ⟪v, F j r u⟫_ℂ‖ ≤
          K * (a j * D)^3 * ‖u‖ * ‖v‖ := by
      have hu' := lowerClock_free_boundedEnergy r hu
      have hv' := lowerClock_free_boundedEnergy r hv
      have hsum := conversion_scaled_sum S hF p A ϑ d D n X hX hj u v r hu' hv'
        (by rw [fastTwoScalars_free, hsc]) (htensor r)
      simpa only [U,V,free_norm, LinearIsometryEquiv.norm_map] using
        hprice he hsmall n hn hu' hv' (fastSharp_free hnu r) (fastSharp_free hnv r) w hw _ hsum
    rw [sub_apply, inner_sub_right, mul_sub, sub_sub_sub_comm]
    exact ((norm_sub_le _ _).trans (add_le_add (hentry _ y hy) (hentry _ z hz))).trans_eq (by ring)

end QG.Scalar.Scattering
