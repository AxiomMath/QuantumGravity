import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.Radial.RadialTransformMotion
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Scalar.Scattering.Reserves.ReserveHalfSign
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

/-! The physical reserve range reduces each radial motion. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Boson Recognition QG.Scalar.Binding QG.Spectral
open Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay CellProfiles
open private Data.spaceComplete from QG.Canonical.CellReserve
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private cartesian_congr from QG.Scalar.Scattering.Radial.RadialTransformMotion
open private spatial_character from QG.Scalar.Scattering.Radial.RadialTransformMotionScalar
open private reserveAxialLargeOpen_joint_rotate from QG.Scalar.Scattering.Reserves.ReserveAxialHalves
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

variable {c : Constants} {M : Canonical.RadialDelay.UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem wave_spatial (x : Realized c) (y : Space3) (n : ℕ) (v : x.H.E) :
    x.F.wave n (freeTranslation x (0,y) v) =ᵐ[volume]
      fun k i => character c.hbar (0,y) (total (c.hbar • k)) * x.F.wave n v k i := by
  let U := invariant c (x.F.wave n v)
  refine (ae_cartesian_invariant c _).symm.trans <| (cartesian_congr c
    (invariant_wave (.spatial y) x n v)).trans ?_
  filter_upwards [ae_cartesian_invariant c (x.F.wave n v)] with k hk
  funext i
  change (character c.hbar (0,y) (total (c.hbar • k)) * U (c.hbar • k) i) /
      (jac c (c.hbar • k) : ℂ) = _
  rw [mul_div_assoc]
  exact congrArg (character c.hbar (0,y) (total (c.hbar • k)) * ·) (congrFun hk i)

private theorem spatial_profile (p : Profile c M ϑ j) (y : Space3) (u : ShapeField n)
    (k : Shell n) (i : Spins n) :
    character c.hbar (0,y) (total (c.hbar • k)) * cartesian c (transportedProfile p u) k i =
      cartesian c (transportedProfile p
        (fun P q σ => character c.hbar (0,y) (0,P) * u P q σ)) k i := by
  by_cases hk : massShell (c.hbar • k)
  · simp only [cartesian, transportedProfile, ite_eq_left hk, transport_const_mul,
      spatial_character c y (total (c.hbar • k)) (0, (total (c.hbar • k)).2) rfl]
    ring
  · simp only [cartesian, transportedProfile, ite_eq_right hk, zero_div, mul_zero]

private theorem reserveTensorRange_spatial (x : Realized c) (y : Space3) (p : Profile c M ϑ j)
    {U : Space3 → Set (Shell n)} {v : x.H.E} (hv : tensorRange x p U v) :
    tensorRange x p U (freeTranslation x (0,y) v) := by
  obtain ⟨hz, u, hu, hw⟩ := hv
  refine ⟨?_, fun P q i => character c.hbar (0,y) (0,P) * u P q i, ?_, ?_⟩
  · intro l hl
    filter_upwards [wave_spatial x y l v, hz l hl] with k he hzero
    funext i
    rw [he, hzero]
    exact mul_zero _
  · intro P q hq
    funext i
    exact (congrArg (character c.hbar (0,y) (0,P) * ·) (congrFun (hu P q hq) i)).trans (mul_zero _)
  · filter_upwards [wave_spatial x y n v, hw] with k he hkw
    funext i
    rw [he, hkw]
    exact spatial_profile p y u k i

private theorem lane_mapsTo (S : RadialMotion) (x : Realized c)
    {p : Profile c M ϑ j} {U : Space3 → Set (Shell n)} (L : Lane x p U)
    (hprof : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) P, p.value (R P) = p.value P)
    (hshape : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) P q, R ∘ q ∈ U (R P) ↔ q ∈ U P) :
    MapsTo (S.act x) (L.range : Set x.H.E) L.range := by
  intro v hv
  cases S with
  | sign => exact (L.exactRange _).mpr (reserveTensorRange_sign x p ((L.exactRange _).mp hv))
  | mate => exact L.realRange v hv
  | spatial y =>
    exact (L.exactRange _).mpr (reserveTensorRange_spatial x y p ((L.exactRange _).mp hv))
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    exact (L.exactRange _).mpr
      (reserveTensorRange_rotate x p A hA (hprof R) (hshape R) ((L.exactRange _).mp hv))

private theorem reserveSpace_mapsTo (S : RadialMotion) (x : Realized c)
    (C : Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres) (j : ℕ) :
    MapsTo (S.act x) ((physicalReserveData x C ϑ hres).space j : Set x.H.E)
      ((physicalReserveData x C ϑ hres).space j) := by
  let V := physicalReserveData x C ϑ hres
  have hzero : S.act x 0 = 0 := by rw [← S.realAction_apply, map_zero]
  have h₄ : MapsTo (S.act x) (V.fourSpace j : Set x.H.E) (V.fourSpace j) := by
    unfold Data.fourSpace
    split
    · exact lane_mapsTo S x _ (fun R P => fourProfile_radial c M ϑ j (R P) P (R.norm_map P))
        (fun R _ q => reserveAxialUnit_rotate R q)
    · intro w hw
      have hw₀ : w = 0 := (Submodule.mem_bot ℂ).mp hw
      simp [hw₀, hzero]
  have hL (m : ℕ) : MapsTo (S.act x) (V.largeSpace j m : Set x.H.E) (V.largeSpace j m) := by
    unfold Data.largeSpace
    split
    · exact lane_mapsTo S x _ (fun R P => largeProfile_radial c M ϑ j m (R P) P (R.norm_map P))
        (fun R P q => by
          change R ∘ q ∈ reserveLargeShapes C ϑ j m (R P) ↔
            q ∈ reserveLargeShapes C ϑ j m P
          simp only [reserveLargeShapes, mem_inter_iff, mem_preimage, reserveAxialUnit_rotate,
            reserveAxialLargeOpen_joint_rotate])
    · intro w hw
      have hw₀ : w = 0 := (Submodule.mem_bot ℂ).mp hw
      simp [hw₀, hzero]
  let L := ⨆ m, V.largeSpace j m
  have hsum (v : x.H.E) (hv : v ∈ L) : S.act x v ∈ L := by
    refine Submodule.iSup_induction (V.largeSpace j) (motive := fun w => S.act x w ∈ L) hv ?_ ?_ ?_
    · exact fun m w hw => le_iSup (V.largeSpace j) m (hL m hw)
    · rw [hzero]
      exact L.zero_mem
    · intro u w hu hw
      rw [S.act_add]
      exact L.add_mem hu hw
  have hbase : MapsTo (S.act x) ((V.fourSpace j ⊔ L : Submodule ℂ x.H.E) : Set x.H.E)
      (V.fourSpace j ⊔ L : Submodule ℂ x.H.E) := by
    intro v hv
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [S.act_add]
    exact Submodule.mem_sup.mpr ⟨_,h₄ hu,_,hsum w hw,rfl⟩
  exact hbase.closure (S.continuous_act x)

private def inverseMotion : RadialMotion → RadialMotion
  | .sign => .sign
  | .mate => .mate
  | .spatial y => .spatial (-y)
  | .rotate A hA => .rotate (inverseBoost A) (vacancyInverse_rest A hA)

private theorem inverseMotion_act (S : RadialMotion) (x : Realized c) (v : x.H.E) :
    S.act x ((inverseMotion S).act x v) = v := by
  cases S with
  | sign => exact RowSign.involutive x.θ.boundary.symmetry v
  | mate => exact x.θ.boundary.symmetry.involutive v
  | spatial y =>
    change translations x.F.charge c.hbar (0,y)
      (translations x.F.charge c.hbar (0,-y) v) = v
    rw [translations_add, show ((0,y) : Four) + (0,-y) = 0 from
      Prod.ext (zero_add _) (add_neg_cancel _), translations_zero]
  | rotate A hA =>
    change x.F.boost A (x.F.boost (inverseBoost A) v) = v
    rw [← inverse_boost]
    exact (x.F.boost A).apply_symm_apply v

/-- The orthogonal projection onto the full physical reserve commutes with
each radial motion. -/
theorem reserve_commute (S : RadialMotion) (x : Realized c) {M : Canonical.RadialDelay.UpperMesh}
    (C : Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres) (j : ℕ) :
    Function.Commute ((physicalReserveData x C ϑ hres).R j) (S.act x) := by
  let V := physicalReserveData x C ϑ hres
  let W := V.space j
  let : CompleteSpace W := Data.spaceComplete V j
  have hW := reserveSpace_mapsTo S x C ϑ hres j
  intro v
  change W.starProjection (S.act x v) = S.act x (W.starProjection v)
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (hW (W.starProjection_apply_mem v))
  intro w hw
  have hi : (inverseMotion S).act x w ∈ W :=
    reserveSpace_mapsTo (inverseMotion S) x C ϑ hres j hw
  calc
    _ = ⟪S.act x (v - W.starProjection v), S.act x ((inverseMotion S).act x w)⟫_ℂ := by
      rw [S.act_sub, inverseMotion_act]
    _ = 0 := by rw [S.inner_act, W.starProjection_inner_eq_zero v _ hi, map_zero]

end QG.Scalar.Scattering.RadialMotion
