import QG.Scalar.Scattering.Radial.OccupationRadialSector
import QG.Scalar.Scattering.Radial.OccupationRadialStrong

/-! The canonical fixed and star radial operators on the realized Fock space. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants}

private def realizedSectorCoordinates (x : Realized c) : Boson.Sectors x.H where
  wave := x.F.wave
  valid := x.F.valid
  inner := x.F.inner
  full := x.F.full

private def radialSector (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ) (n : ℕ) (v : x.H.E) :
    Sector n := cartesian c (Canonical.LogMass.transform ϑ (w n) (invariant c (x.F.wave n v)))

private theorem radialSector_eq_zero (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    {n : ℕ} (hn : n < 2) (v : x.H.E) : radialSector x ϑ w n v = 0 := by
  unfold radialSector
  rw [transform_small ϑ (w n) hn]
  funext k i
  simp [cartesian]

private theorem radialSector_valid (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) (n : ℕ) (v : x.H.E) :
    SymmetricSector (radialSector x ϑ w n v) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := x.F.valid (2+m) v
    have hOrd : Ordered (x.F.wave (2+m) v) := ⟨h.1, h.2.2⟩
    have hInv := ordered_cartesian_invariant_fock_wave c x.F m v
    refine ⟨(occupationRadialTransform_memLp_norm c ϑ (hw (2+m)) hInv).1,
      occupationCartesianRadialTransform_symmetric c ϑ (hw (2+m)) h, ?_⟩
    filter_upwards [occupationCartesianRadialTransform_screen c ϑ (hw (2+m)) hOrd] with k hk
    exact fun i j => hk j i
  · rw [radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn)]
    exact ⟨fun _ => MemLp.zero', fun _ => Eventually.of_forall fun _ _ => rfl,
      Eventually.of_forall fun k _ j => Boson.screen_zero (k j)⟩

private theorem radialSector_bound (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) (n : ℕ) (v : x.H.E) :
    (sectorInner (radialSector x ϑ w n v) (radialSector x ϑ w n v)).re ≤
      occupationRadialBound ϑ ^ 2 * (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := x.F.valid (2+m) v
    exact occupationCartesianRadialTransform_diag_le c ϑ (hw (2+m)) ⟨h.1, h.2.2⟩
  · rw [radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn)]
    have hzero : (sectorInner (0 : Sector n) 0).re = 0 := by simp [sectorInner]
    rw [hzero]
    exact mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg _)

private theorem radialSector_add (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) (n : ℕ) (v v' : x.H.E) :
    radialSector x ϑ w n (v + v') =ᵐ[volume]
      radialSector x ϑ w n v + radialSector x ϑ w n v' := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    let f := x.F.wave (2+m)
    have hOrd (u : x.H.E) : Ordered (f u) :=
      ⟨(x.F.valid _ _).1, (x.F.valid _ _).2.2⟩
    exact (occupationCartesianRadialTransform_congr c ϑ (hw (2+m)) (hOrd (v+v'))
      ((realizedSectorCoordinates x).wave_add (2+m) v v')).trans
      (occupationCartesianRadialTransform_add c ϑ (hw (2+m)) (hOrd v) (hOrd v'))
  · rw [radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn),
      radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn),
      radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn), zero_add]

private theorem radialSector_smul (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) (n : ℕ) (a : ℂ) (v : x.H.E) :
    radialSector x ϑ w n (a • v) =ᵐ[volume] a • radialSector x ϑ w n v := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    let f := x.F.wave (2+m)
    have hOrd (u : x.H.E) : Ordered (f u) :=
      ⟨(x.F.valid _ _).1, (x.F.valid _ _).2.2⟩
    exact (occupationCartesianRadialTransform_congr c ϑ (hw (2+m)) (hOrd (a • v))
      ((realizedSectorCoordinates x).wave_smul (2+m) a v)).trans
      (occupationCartesianRadialTransform_smul c ϑ (hw (2+m)) a (hOrd v))
  · rw [radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn),
      radialSector_eq_zero x ϑ w (Nat.lt_of_not_ge hn), smul_zero]

/-- The canonical principal value on every ordered Cartesian sector. -/
theorem occupationRadial_hasPrincipalValue (c : Constants) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) (n : ℕ) (u : Sector n) (hu : Ordered (cartesian c u)) :
    HasPrincipalValue c ϑ width u := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (occupationRadialProduct_principal c ϑ hw u (memLp_occupationRestWave_of_ordered c ϑ m hu)).1
  · refine hasPrincipalValue_of_radialSlices c ϑ width u (Eventually.of_forall fun k h => ?_)
    exact (hn h.1).elim

/-- Actual bounded carrier for every valid choice of widths. -/
def occupationRadialCarrier (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) : Carrier x ϑ w where
  op := assembleFockOperator x.F (radialSector x ϑ w) (radialSector_valid x ϑ w hw)
    (radialSector_bound x ϑ w hw) (radialSector_add x ϑ w hw) (radialSector_smul x ϑ w hw)
    (occupationRadialBound_nonneg ϑ)
  widthValid := hw
  principalValue := fun n => occupationRadial_hasPrincipalValue c ϑ (hw n) n
  wave := assembleFockOperator_wave x.F (radialSector x ϑ w) (radialSector_valid x ϑ w hw)
    (radialSector_bound x ϑ w hw) (radialSector_add x ϑ w hw) (radialSector_smul x ϑ w hw)
    (occupationRadialBound_nonneg ϑ)

theorem occupationRadialCarrier_norm_le (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) :
    ‖(occupationRadialCarrier x ϑ w hw).op‖ ≤ occupationRadialBound ϑ :=
  norm_assembleFockOperator_le x.F (radialSector x ϑ w) (radialSector_valid x ϑ w hw)
    (radialSector_bound x ϑ w hw) (radialSector_add x ϑ w hw) (radialSector_smul x ϑ w hw)
    (occupationRadialBound_nonneg ϑ)

theorem occupationRadialUniformCarriers (x : Realized c) (ϑ : Cutoff) : UniformCarriers x ϑ :=
  ⟨occupationRadialBound ϑ, occupationRadialBound_nonneg ϑ,
    fun w hw => ⟨occupationRadialCarrier x ϑ w hw, occupationRadialCarrier_norm_le x ϑ w hw⟩⟩

theorem occupationRadialCarrier_restScreen (x : Realized c) (ϑ : Cutoff)
    (w : ℕ → Option ℝ) : OccupationRadialRestScreen x ϑ w := by
  intro n v
  exact occupationRadialProductOutput_screen ϑ (w (2+n)) _
    (occupationFockInvariantRest_memLp c ϑ x.F n v)
    (occupationRestWave_screen_of_ordered c ϑ n (ordered_cartesian_invariant_fock_wave c x.F n v))

theorem occupationRadialCarrier_tendsto (x : Realized c) (ϑ : Cutoff) (w : ℕ → Option ℝ)
    (hw : ∀ n, WidthValid (w n)) (outgoing : Bool) (v : x.H.E) :
    Tendsto (fun t : ℝ => x.F.free (-t) ((occupationRadialCarrier x ϑ w hw).op (x.F.free t v)))
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • fockHighCountProjection x.F v)) :=
  occupationRadialCarrier_free_conjugates (occupationRadialCarrier x ϑ w hw)
    (occupationRadialCarrier_restScreen x ϑ w) outgoing v

end QG.Scalar.Scattering
