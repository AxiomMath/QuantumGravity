import QG.Scalar.Scattering.Radial.RadialTransformMotionRotation

/-! The canonical radial principal value and its bounded carrier commute with
the physical spatial motions, scalar sign and real mate. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel hiding transform
open Canonical.LogMass
open private transform_sign transform_spatial transform_mate from
  QG.Scalar.Scattering.Radial.RadialTransformMotionScalar
open private transform_rotate from QG.Scalar.Scattering.Radial.RadialTransformMotionRotation
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

theorem transform_commute (S : RadialMotion) (c : Constants) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} {u : Sector n} (hu : Ordered (cartesian c u)) :
    transform ϑ w (S.onSector c u) =ᵐ[volume] S.onSector c (transform ϑ w u) := by
  by_cases hn : n < 2
  · rw [transform_small ϑ w hn, transform_small ϑ w hn, onSector_zero]
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
    cases S with
    | sign => exact transform_sign c ϑ hw hu
    | mate => exact transform_mate c ϑ hw hu
    | spatial y => exact transform_spatial c ϑ hw hu y
    | rotate A hA => exact transform_rotate c ϑ hw hu A hA

private theorem invariant_congr (c : Constants) {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) : invariant c u =ᵐ[volume] invariant c v := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')).ae h] with p hp
  funext i
  simp only [invariant, hp]

private theorem cartesian_congr (c : Constants) {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) : cartesian c u =ᵐ[volume] cartesian c v := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    c.quantum.ne').ae h] with k hk
  funext i
  simp only [cartesian, hk]

private theorem invariant_cartesian (c : Constants) {n : ℕ} (u : Sector n) :
    invariant c (cartesian c u) =ᵐ[volume] u := by
  filter_upwards [ae_shell_leg_ne_zero n] with p hp
  have hj := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp).ne'
  funext i
  simp only [invariant, cartesian, smul_inv_smul₀ c.quantum.ne', mul_div_cancel₀ _ hj]

/-- The bounded radial carrier commutes with the actual Fock motion. -/
theorem carrier_commute (S : RadialMotion) {c : Constants} {x : Realized c}
    {ϑ : Cutoff} {width : ℕ → Option ℝ} (T : Carrier x ϑ width) (v : x.H.E) :
    T.op (S.act x v) = S.act x (T.op v) := by
  apply wave_extensionality x.F
  intro n
  let U := invariant c (x.F.wave n v)
  let V := invariant c (x.F.wave n (S.act x v))
  let L : Sector n → Sector n := transform ϑ (width n)
  have hV : V =ᵐ[volume] S.onSector c U := invariant_wave S x n v
  have hR : x.F.wave n (S.act x (T.op v)) =ᵐ[volume] cartesian c (S.onSector c (L U)) :=
    (ae_cartesian_invariant c _).symm.trans <| cartesian_congr c <|
      (invariant_wave S x n (T.op v)).trans <| onSector_congr S c <|
        (invariant_congr c (T.wave n v)).trans (invariant_cartesian c _)
  refine (T.wave n (S.act x v)).trans (?_ : cartesian c (L V) =ᵐ[volume]
    cartesian c (S.onSector c (L U))) |>.trans hR.symm
  by_cases hn : n < 2
  · dsimp only [L]
    rw [transform_small ϑ (width n) hn, transform_small ϑ (width n) hn, onSector_zero]
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
    have hU := ordered_cartesian_invariant_fock_wave c x.F m v
    have hVo := ordered_cartesian_invariant_fock_wave c x.F m (S.act x v)
    have he := cartesian_congr c hV
    have hSo : Ordered (cartesian c (S.onSector c U)) := by
      refine ⟨fun i => (hVo.1 i).ae_eq (he.mono fun _ h => congrFun h i), ?_⟩
      filter_upwards [he, hVo.2] with k hk hs
      rwa [← hk]
    have hVp := hV.filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+m)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le
    exact (occupationRadialTransform_congr c ϑ (T.widthValid (2+m)) hVo hSo hVp).trans <|
      cartesian_congr c (transform_commute S c ϑ (T.widthValid (2+m)) hU)

end QG.Scalar.Scattering.RadialMotion
