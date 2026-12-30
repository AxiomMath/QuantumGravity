import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyDigits
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyRotation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

/-! The frequency digit of a low resident body remains visible after
the original vacant travelling wave and the recoil continuation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Opening Feed fieldContinued travelling polygonMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalLowSlotGram

open PhysicalLowBodyModes (band bands_disjoint)
open PhysicalLowBodyDigits (digitBand digitBand_subset digitBand_disjoint vector_digits)
open PhysicalPolygonRead (Coefficients)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open BandFockProduct (InRegion join join_coherent join_support eq_of_coherent)
open private coefficient_inner_of_field_cut from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
open private cutObservable shellProjection shellProjection_project shellProjection_wave
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPostCut
open private dilation from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyModes
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {P : Opening B s} {b : Radius} {p : Body.Calibration b}

private def HasDigit (H : Harmonics) (s : IdleLaw.Setting) (d : ℕ) {n : ℕ}
    (k : Shell n) : Prop :=
  (∃ i, frequency c (k i) ∈ digitBand H s false d) ∧
  ∀ i, frequency c (k i) ∈ band s false → frequency c (k i) ∈ digitBand H s false d

private theorem low_mem_occupied {m : ℕ} {C : ℝ}
    (hm : mass s m ≤ threshold s) (upper : Bool) :
    band s upper ⊆ BodyPlacement.occupiedBands s (mass s m) C := by
  rw [BodyPlacement.occupiedBands, ite_eq_right (not_lt_of_ge hm)]
  intro z hz
  cases upper
  · exact Or.inl hz
  · exact Or.inr hz

private theorem bodyInRegion (H : Harmonics) (s : IdleLaw.Setting) (d : ℕ)
    {m : ℕ} {C : ℝ} (hm : mass s m ≤ threshold s) :
    InRegion x {k | frequency c k ∈ BodyPlacement.occupiedBands s (mass s m) C}
      (PhysicalLowBodyWave.vector H s x d) := by
  intro n
  filter_upwards [vector_digits H s x d n] with k hk σ hn j
  obtain ⟨E, hE⟩ := hk σ hn
  obtain ⟨i, rfl⟩ := E.surjective j
  exact low_mem_occupied hm _ (digitBand_subset H s _ _ (hE i))

private theorem joined_digit (H : Harmonics) (s : IdleLaw.Setting) (d : ℕ)
    {m : ℕ} {C : ℝ} (hm : mass s m ≤ threshold s)
    {v : x.H.E} (hv : BodyPlacement.Vacant x v (BodyPlacement.occupiedBands s (mass s m) C)) :
    let V := {k | frequency c k ∈ BodyPlacement.occupiedBands s (mass s m) C}
    let hV : MeasurableSet V := (show Measurable (frequency c) by unfold frequency; fun_prop)
      (PhysicalPostCut.occupiedBands_measurable s (mass s m) C)
    BodyPlacement.Supported x (join hV hv (bodyInRegion H s d hm)) (fun _ k _ => HasDigit (c := c) H s d k) := by
  intro V hV n
  filter_upwards [join_support hV hv (bodyInRegion H s d hm) hv (vector_digits H s x d) n] with k hk σ hn
  obtain ⟨l, u, E, ho, ⟨D, hD⟩⟩ := hk σ hn
  refine ⟨⟨E (.inr (D 0)), hD 0⟩, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ := E.surjective i
  rcases j with j | j
  · exact (ho j (low_mem_occupied hm false hi)).elim
  · obtain ⟨j, rfl⟩ := D.surjective j
    fin_cases j
    · exact hD 0
    · exact (Set.disjoint_left.mp (bands_disjoint s) hi
        (digitBand_subset H s true 0 (hD 1))).elim

variable (G : Feed p P)

private theorem field_digit (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hm : 0 < m) (hl : mass s m ≤ threshold s)
    (hAxis : G.bodies.axis m j = PhysicalLowBodyWave.vector B.H s x (Nat.pair m j.val))
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    BodyPlacement.Supported x (fieldContinued G v g e (.resident a m j.val) q)
      (fun _ k _ => HasDigit (c := c) B.H s (Nat.pair m j.val) k) := by
  let z := Slot.resident a m j.val
  let u := travelling G v g e z none q
  have he : fieldContinued G v g e z q = restore x 0 q.2 (G.pack z u) := by
    unfold QG.Canonical.BH.IdleLaw.fieldContinued
    congr 1
    rw [Fintype.sum_option]
    simp [Feed.place, PartnerWalk.legal, z, u, Slot.amount, hl, not_lt_of_ge hl]
  change BodyPlacement.Supported x (fieldContinued G v g e z q) _
  rw [he]
  apply PhysicalOrderedSameArmGram.restore_supported
  obtain ⟨y, hy, hAfter⟩ := (G.level z).2.2 u
  have hv := G.vacant a m j.val u hm
  let V := {k | frequency c k ∈ BodyPlacement.occupiedBands s (mass s m) G.bodies.C}
  have hV : MeasurableSet V := (show Measurable (frequency c) by unfold frequency; fun_prop)
    (PhysicalPostCut.occupiedBands_measurable s (mass s m) G.bodies.C)
  have hOut : InRegion x Vᶜ (G.permitted z u) := hv
  have hIn : InRegion x V (PhysicalLowBodyWave.vector B.H s x (Nat.pair m j.val)) :=
    bodyInRegion B.H s (Nat.pair m j.val) hl
  let Y := join hV hOut hIn
  have hyY : y = Y := by
    apply eq_of_coherent
    intro f hf
    have h := hy
    rw [QG.Canonical.BH.IdleLaw.joinBody, dite_eq_left j.isLt] at h
    calc
      _ = ⟪x.F.expVec f, PhysicalLowBodyWave.vector B.H s x (Nat.pair m j.val)⟫_ℂ *
          ⟪x.F.expVec f, G.permitted z u⟫_ℂ := by
        rw [h f hf, hAxis]
      _ = _ := (mul_comm _ _).trans (join_coherent hV hOut hIn hf).symm
  have hY : BodyPlacement.Supported x y (fun _ k _ => HasDigit (c := c) B.H s (Nat.pair m j.val) k) := by
    rw [hyY]
    exact joined_digit B.H s _ hl hv
  change PostCut.After x s m y (G.pack z u) at hAfter
  rw [PostCut.After, ite_eq_right (not_lt_of_ge hl)] at hAfter
  intro n
  filter_upwards [hAfter n, hY n] with k hk hYk σ hn
  rw [hk] at hn
  by_cases h : EmissionRest.Low c s k
  · exact hYk σ (by simpa only [ite_eq_left h] using hn)
  · simp [h] at hn

private def digitEvent (H : Harmonics) (s : IdleLaw.Setting) (d : ℕ)
    (n : ℕ) (k : Shell n) : Prop :=
  ∃ i, frequency c (k i) ∈ digitBand H s false d

private theorem digitEvent_measurable (H : Harmonics) (s : IdleLaw.Setting) (d n : ℕ) :
    MeasurableSet {k : Shell n | digitEvent (c := c) H s d n k} := by
  have hB : MeasurableSet (digitBand H s false d) := by
    apply MeasurableSet.inter
    · exact (measurable_id.div_const _) measurableSet_Ioo
    · exact (measurable_const.mul measurable_id) (isClosed_tsupport _).measurableSet
  have h : {k : Shell n | digitEvent (c := c) H s d n k} =
      ⋃ i : Fin n, {k : Shell n | frequency c (k i) ∈ digitBand H s false d} := by
    ext k
    simp [digitEvent]
  rw [h]
  exact MeasurableSet.iUnion fun i => (show Measurable fun k : Shell n => frequency c (k i) by
    unfold frequency
    fun_prop) hB

private theorem digitEvent_perm (H : Harmonics) (s : IdleLaw.Setting) (d n : ℕ)
    (π : Equiv.Perm (Fin n)) (k : Shell n) :
    digitEvent (c := c) H s d n (k ∘ π) ↔ digitEvent (c := c) H s d n k := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨π.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩

/-- At different low-body digits the actual coefficient fibres are
orthogonal for arbitrary input states, independently of their recoil. -/
theorem low_inner (a : Fin 2) {m m' : ℕ}
    (j : Fin (dimension P.d m)) (j' : Fin (dimension P.d m'))
    (hm : 0 < m) (hm' : 0 < m') (hl : mass s m ≤ threshold s) (hl' : mass s m' ≤ threshold s)
    (hne : (m,j.val) ≠ (m',j'.val))
    (hAxis : G.bodies.axis m j = PhysicalLowBodyWave.vector B.H s x (Nat.pair m j.val))
    (hAxis' : G.bodies.axis m' j' = PhysicalLowBodyWave.vector B.H s x (Nat.pair m' j'.val))
    {v v' : x.H.E} {U V : Coefficients P}
    (hU : CoefficientIdentity G v (.resident a m j.val) U)
    (hV : CoefficientIdentity G v' (.resident a m' j'.val) V) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪U q,V q⟫_ℂ = 0 := by
  let d := Nat.pair m j.val
  let Q := digitEvent (c := c) B.H s d
  let hQ := digitEvent_measurable (c := c) B.H s d
  let hπ := digitEvent_perm (c := c) B.H s d
  let A := shellProjection x (cutObservable Q hQ hπ)
  have hAdj : A.adjoint = A := ContinuousLinearMap.isSelfAdjoint_iff'.mp (shellProjection_project x _).1
  apply coefficient_inner_of_field_cut G A hAdj hU hV
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      let y := fieldContinued G v g e (.resident a m j.val) q
      apply QG.Scalar.Scattering.wave_extensionality x.F
      intro n
      filter_upwards [shellProjection_wave x Q hQ hπ n y, field_digit G a j hm hl hAxis v g e q n]
        with k hk hy
      rw [hk]
      by_cases hz : Q n k
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz]
        exact (funext fun σ => not_ne_iff.mp (fun hn => hz (hy σ hn).1)).symm
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      let y := fieldContinued G v' g e (.resident a m' j'.val) q
      apply QG.Scalar.Scattering.wave_extensionality x.F
      intro n
      filter_upwards [shellProjection_wave x Q hQ hπ n y, field_digit G a j' hm' hl' hAxis' v' g e q n,
        QG.Scalar.Fields.wave_zero (sectors x) n] with k hk hy hzero
      change x.F.wave n (0 : x.H.E) k = 0 at hzero
      rw [hk, hzero]
      by_cases hz : Q n k
      · rw [ite_eq_left hz]
        obtain ⟨i, hi⟩ := hz
        funext σ
        by_contra hn
        have hd : d ≠ Nat.pair m' j'.val := by
          intro hd
          exact hne (Nat.pair_eq_pair.mp hd |> fun h => Prod.ext h.1 h.2)
        exact Set.disjoint_left.mp (digitBand_disjoint B.H s false hd) hi
          ((hy σ hn).2 i (digitBand_subset B.H s false d hi))
      · rw [ite_eq_right hz]

end QG.Scalar.Microscopic.PhysicalLowSlotGram
