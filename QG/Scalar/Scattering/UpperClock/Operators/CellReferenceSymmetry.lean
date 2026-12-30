import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceCells
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Physical spatial equivariance of the two-particle reference projection. -/
noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering.ReferencePair
open ScalarModel Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Binding QG.Scalar.Binding.BindingSourceRotation
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {M : UpperMesh} {x : Realized c} {massFloor high : ℝ}
variable (r : Reference x M massFloor high)

private theorem Pb_inner (u v : x.H.E) : ⟪Pb r u, v⟫_ℂ = ⟪u, Pb r v⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Pb_projection r).1 u v

private theorem selfAdjoint_commutes (T : Op x.H) (hT : IsSelfAdjoint T)
    (h : ∀ v, Pb r (T (Pb r v)) = T (Pb r v)) : Commute (Pb r) T := by
  have HT := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  apply ContinuousLinearMap.ext
  intro v
  change Pb r (T v) = T (Pb r v)
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u, Pb r (T v)⟫_ℂ = ⟪Pb r u, T v⟫_ℂ := (Pb_inner r u _).symm
    _ = ⟪T (Pb r u), v⟫_ℂ := (HT _ _).symm
    _ = ⟪Pb r (T (Pb r u)), v⟫_ℂ := by rw [h]
    _ = ⟪T (Pb r u), Pb r v⟫_ℂ := Pb_inner r _ _
    _ = ⟪Pb r u, T (Pb r v)⟫_ℂ := HT _ _
    _ = ⟪u, T (Pb r v)⟫_ℂ := by rw [Pb_inner, h]

private theorem unitary_commutes (U : Unitary x.H x.H)
    (h : ∀ v, Pb r (U (Pb r v)) = U (Pb r v))
    (hi : ∀ v, Pb r (U.symm (Pb r v)) = U.symm (Pb r v)) :
    Commute (Pb r) (unitaryOp U) := by
  apply ContinuousLinearMap.ext
  intro v
  change Pb r (U v) = U (Pb r v)
  apply ext_inner_left ℂ
  intro u
  have hU (w z : x.H.E) : ⟪U.symm w,z⟫_ℂ = ⟪w,U z⟫_ℂ := by
    rw [← U.inner_map_map (U.symm w) z, U.apply_symm_apply]
  calc
    ⟪u, Pb r (U v)⟫_ℂ = ⟪Pb r u,U v⟫_ℂ := (Pb_inner r u _).symm
    _ = ⟪U.symm (Pb r u),v⟫_ℂ := (hU _ _).symm
    _ = ⟪Pb r (U.symm (Pb r u)),v⟫_ℂ := by rw [hi]
    _ = ⟪U.symm (Pb r u),Pb r v⟫_ℂ := Pb_inner r _ _
    _ = ⟪Pb r u,U (Pb r v)⟫_ℂ := hU _ _
    _ = ⟪u,U (Pb r v)⟫_ℂ := by rw [Pb_inner, h]

private theorem spatial_shape (S : Set Space3) (hS : MeasurableSet S)
    {v : x.H.E} (hv : HasShape r v) : HasShape r (x.F.charge.P (Prod.snd ⁻¹' S) v) := by
  obtain ⟨hz, b, hb⟩ := hv
  refine ⟨?_, (fun P => if c.hbar • P ∈ S then b P else 0), ?_⟩
  · intro n hn
    filter_upwards [x.F.particles _ (measurable_snd hS) n v, hz n hn] with k hk hv
    rw [hk, hv]
    split <;> rfl
  · filter_upwards [x.F.particles _ (measurable_snd hS) 2 v, hb] with k hk hv s
    have hP : (freeTotal c.hbar k).2 = c.hbar • (pairChart.symm k).1 := by
      simp [freeTotal, Fin.sum_univ_two, smul_add]
    simp only [Set.mem_preimage, hP] at hk
    rw [hk]
    by_cases hB : c.hbar • (pairChart.symm k).1 ∈ S
    · rw [ite_eq_left hB, hv]
      simp only [hB, ite_true]
    · rw [ite_eq_right hB]
      simp only [hB, ite_false, Pi.zero_apply, mul_zero, ite_self]

theorem Pb_spatial (S : Set Space3) (hS : MeasurableSet S) :
    Commute (Pb r) (x.F.charge.P (Prod.snd ⁻¹' S)) :=
  selfAdjoint_commutes r _ (x.F.charge.symm _ (measurable_snd hS))
    fun v => Pb_fixed r (spatial_shape r S hS (Pb_hasShape r v))

private theorem sign_fixes_shape {v : x.H.E} (hv : HasShape r v) :
    x.θ.boundary.symmetry.sign v = v := by
  obtain ⟨hz, b, hb⟩ := hv
  apply wave_extensionality x.F
  intro n
  have hsign := RowSign.wave_sign x.θ.boundary.symmetry n v
  by_cases hn : n = 2
  · subst n
    filter_upwards [hsign, hb] with k hk hv
    funext s
    rw [hk, hv]
    by_cases hs : s = scalarSpin
    · subst s
      simp [RowSign.weight, Canonical.CellFrame.allScalar]
    · simp [hs]
  · filter_upwards [hsign, hz n hn] with k hk hv
    funext s
    simp [hk, hv]

theorem Pb_sign : Commute (Pb r) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let U := x.θ.boundary.symmetry.sign
  have h (v : x.H.E) : U (Pb r v) = Pb r v := sign_fixes_shape r (Pb_hasShape r v)
  have hi (v : x.H.E) : U.symm (Pb r v) = Pb r v := by
    apply U.injective
    rw [U.apply_symm_apply, h]
  exact unitary_commutes r U (fun v => by rw [h, Pb_fixed r (Pb_hasShape r v)])
    (fun v => by rw [hi, Pb_fixed r (Pb_hasShape r v)])

private theorem mate_shape {v : x.H.E} (hv : HasShape r v) :
    HasShape r (x.θ.boundary.symmetry.mate v) := by
  obtain ⟨hz, b, hb⟩ := hv
  have hneg (n : ℕ) : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  refine ⟨?_, (fun P => conj (b (-P))), ?_⟩
  · intro n hn
    filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
      (hneg n).quasiMeasurePreserving.ae (hz n hn)] with k hk hv
    funext s
    simp [hk, Boson.mateSector, hv]
  · filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v 2,
      (hneg 2).quasiMeasurePreserving.ae hb] with k hk hv s
    have hP : (pairChart.symm (-k)).1 = -(pairChart.symm k).1 := by
      simp only [chart_symm, Pi.neg_apply]
      abel
    rw [hk, Boson.mateSector, hv, hP, r.reversed]
    by_cases hs : s = scalarSpin <;> simp [hs]

theorem Pb_mate (v : x.H.E) :
    Pb r (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (Pb r v) := by
  let J := x.θ.boundary.symmetry
  have h (u : x.H.E) : Pb r (J.mate (Pb r u)) = J.mate (Pb r u) :=
    Pb_fixed r (mate_shape r (Pb_hasShape r u))
  have hJ (u w : x.H.E) : conj ⟪J.mate u,w⟫_ℂ = ⟪u,J.mate w⟫_ℂ := by
    have he := J.anti (J.mate u) w
    rw [J.involutive] at he
    exact he.symm
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u,Pb r (J.mate v)⟫_ℂ = ⟪Pb r u,J.mate v⟫_ℂ := (Pb_inner r u _).symm
    _ = conj ⟪J.mate (Pb r u),v⟫_ℂ := (hJ _ _).symm
    _ = conj ⟪Pb r (J.mate (Pb r u)),v⟫_ℂ := by rw [h]
    _ = conj ⟪J.mate (Pb r u),Pb r v⟫_ℂ := congrArg (starRingEnd ℂ) (Pb_inner r _ _)
    _ = ⟪Pb r u,J.mate (Pb r v)⟫_ℂ := hJ _ _
    _ = ⟪u,J.mate (Pb r v)⟫_ℂ := by rw [Pb_inner, h]

private theorem spinMix_scalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (a : ℂ) (s : Spins 2) :
    spinMix R (fun i => if i = scalarSpin then a else 0) s =
      if s = scalarSpin then a else 0 := by
  rw [spinMix, Finset.sum_eq_single scalarSpin]
  · by_cases hs : s = scalarSpin
    · subst s
      simp [spinWeight, spinEntry, Canonical.CellFrame.allScalar, sc]
    · have ho : ∃ i, s i ≠ sc := by
        by_contra! hn
        apply hs
        exact funext hn
      obtain ⟨i, hi⟩ := ho
      have hzero : spinEntry R (s i) sc = 0 := by
        cases he : s i with
        | inl p => rfl
        | inr o => cases o; exact (hi he).elim
      have hw : spinWeight R s scalarSpin = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [hs, hw]
  · intro i _ hi
    simp [hi]
  · simp

private theorem rotation_shape (A : Lorentz) (hA : A.L (1,0) = (1,0))
    {v : x.H.E} (hv : HasShape r v) : HasShape r (x.F.boost A v) := by
  let R := (vacancyLorentzRotation A hA).val
  obtain ⟨hz, b, hb⟩ := hv
  refine ⟨?_, (fun P => b (R.symm P)), ?_⟩
  · intro n hn
    filter_upwards [wave_boost_rest x.F A hA n v,
      (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (hz n hn)] with k hk hv
    funext s
    simp [hk, R, hv, spinMix]
  · filter_upwards [wave_boost_rest x.F A hA 2 v,
      (vacancyShellIsometry_measurePreserving R.symm 2).quasiMeasurePreserving.ae hb] with k hk hv s
    let k' := vacancyShellIsometry R.symm 2 k
    have he : x.F.wave 2 v k' = (fun s => if s = scalarSpin then
        (r.profile k' : ℂ) * b (pairChart.symm k').1 else 0) := funext hv
    have hp : r.profile k' = r.profile k := by
      have hA' : (Boson.inverseBoost A).L (1,0) = (1,0) := by
        change A.L.symm (1,0) = (1,0)
        rw [← hA, LinearEquiv.symm_apply_apply, hA]
      change r.profile (fun i => (vacancyLorentzRotation A hA).val.symm (k i)) = _
      simpa only [Boson.inverseBoost, vacancyLorentzRotation_inverse_apply A hA, nullVec] using
        r.rotations (Boson.inverseBoost A) hA' k
    have ht : (pairChart.symm k').1 = R.symm (pairChart.symm k).1 := by
      simp [k', map_add]
    rw [hk s]
    change spinMix R (x.F.wave 2 v k') s = _
    rw [he, spinMix_scalar, hp, ht]

theorem Pb_rotations (A : Lorentz) (hA : A.L (1,0) = (1,0)) :
    Commute (Pb r) (unitaryOp (x.F.boost A)) := by
  have hA' : (Boson.inverseBoost A).L (1,0) = (1,0) := by
    change A.L.symm (1,0) = (1,0)
    exact A.L.symm_apply_eq.mpr hA.symm
  apply unitary_commutes
  · exact fun v => Pb_fixed r (rotation_shape r A hA (Pb_hasShape r v))
  · intro v
    rw [inverse_boost]
    exact Pb_fixed r (rotation_shape r _ hA' (Pb_hasShape r v))

theorem Pb_equivariant : spatiallyEquivariant x (Pb r) :=
  ⟨Pb_spatial r, Pb_rotations r, Pb_sign r, Pb_mate r⟩

end QG.Scalar.Scattering.ReferencePair
