import QG.Scalar.Fields.Slices.ADMRecoverCoupled

/-! Framed solutions and signed zero-collar recovery on the whole open solve slab. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel
open private sum_adm_block from QG.Scalar.Fields.Slices.ADMCoupledWaveSolve

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recover the scalar wave and its frame jet at each interior point. The zero
slice may be chosen farther into the signed collar than the point of interest. -/
theorem framedScalarEquation_box_of_zeroCollar (A : ADMCompactExtension G N V K)
    {F : Function4} {z : Four → ADMWaveSlot → ℝ} {lo a b hi : ℝ}
    (forward : Bool) (hla : lo < a) (hbh : b < hi)
    (hz : ∀ j, ContDiffOn ℝ ∞ (fun p => z p j) (Ioo lo hi ×ˢ univ))
    (he : ∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3), A.FramedScalarEquation F z p)
    (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x, z (t,x) = 0) :
    ∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3),
      box A.metric (fun q => z q none) p = F p ∧
        z p = admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (fun q => z q none) p) := by
  have hO : IsOpen (Ioo lo hi ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hgrad (t : ℝ) (ht : t ∈ Ioo lo hi)
      (ht' : t ∈ if forward then Icc lo a else Icc b hi) (x : Space3) (j : Axis) :
      d4 (fun p => z p none) j.succ (t,x) = 0 := by
    have hd : DifferentiableAt ℝ (fun p => z p none) (t,x) :=
      ((hz none).contDiffAt (hO.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by simp)
    rw [QG.Scalar.Geometry.ADM.d4_space hd j]
    have hv : (fun y => z (t,y) none) = 0 := funext fun y => congrFun (hzero t ht' y) none
    rw [hv]
    simp [partialD]
  intro p hp
  have hrecover : box A.metric (fun q => z q none) p = F p ∧
      admUnframeState (A.frame p) (z p) = admScalarWaveState A.lapse A.shift (fun q => z q none) p := by
    rcases hp with ⟨⟨hlo, hhi⟩, _⟩
    cases forward
    · obtain ⟨a', ha'₀, ha'₁⟩ := exists_between hlo
      obtain ⟨b', hb'₀, hb'₁⟩ := exists_between (max_lt hbh hhi)
      have hb'lo : p.1 < b' := (le_max_right b p.1).trans_lt hb'₀
      have hb' : b' ∈ Icc b hi := ⟨(le_max_left b p.1).trans hb'₀.le, hb'₁.le⟩
      exact A.framedScalarEquation_box_of_zero false ha'₀ hb'₁ hz he
        (hzero b' hb') (hgrad b' ⟨hlo.trans hb'lo, hb'₁⟩ hb') p ⟨⟨ha'₁, hb'lo⟩, mem_univ _⟩
    · obtain ⟨a', ha'₀, ha'₁⟩ := exists_between (lt_min hla hlo)
      obtain ⟨b', hb'₀, hb'₁⟩ := exists_between hhi
      have ha'hi : a' < p.1 := ha'₁.trans_le (min_le_right a p.1)
      have ha' : a' ∈ Icc lo a := ⟨ha'₀.le, ha'₁.le.trans (min_le_left a p.1)⟩
      exact A.framedScalarEquation_box_of_zero true ha'₀ hb'₁ hz he
        (hzero a' ha') (hgrad a' ⟨ha'₀, ha'hi.trans hhi⟩ ha') p ⟨⟨ha'hi, hb'₀⟩, mem_univ _⟩
  refine ⟨hrecover.1, ?_⟩
  rw [← hrecover.2, admFrameState_unframe (isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne')]

/-- The coordinate first-order equations for the entire finite coupled state. -/
def FramedCoupledEquation (A : ADMCompactExtension G N V K)
    (F : ι → Function4) (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (z : ι → Four → ADMWaveSlot → ℝ) (p : Four) : Prop :=
  ∀ i, (fun j => d4 (fun q => z i q j) 0 p) +
      (∑ k : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis k j) *ᵥ
        (fun j => d4 (fun q => z i q j) k.succ p)) =
      admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z i p +
        admFrameForcing (A.lapse p) (F i p) +
        (fun j => ∑ l : ι × ADMWaveSlot, C (i,j) l p * z l.1 p l.2)

/-- Read one entry of the coupled equation as the block-matrix equation used
by the energy identity. -/
theorem FramedCoupledEquation.entry {A : ADMCompactExtension G N V K}
    {F : ι → Function4} {C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4}
    {z : ι → Four → ADMWaveSlot → ℝ} {p : Four} (he : A.FramedCoupledEquation F C z p)
    (i : ι × ADMWaveSlot) :
    d4 (fun q => z i.1 q i.2) 0 p +
      (∑ k : Axis, ∑ j : ι × ADMWaveSlot,
        admFrameSystemPrincipal (A.frame p) (A.lapse p) (A.shift p) (fun l => axis k l) i j *
          d4 (fun q => z j.1 q j.2) k.succ p) =
      (∑ j : ι × ADMWaveSlot, ((if i.1 = j.1 then
        admFrameLower A.metric A.frame A.lapse A.shift p i.2 j.2 else 0) + C i j p) * z j.1 p j.2) +
      admFrameForcing (A.lapse p) (F i.1 p) i.2 := by
  have h := congrFun (he i.1) i.2
  change d4 (fun q => z i.1 q i.2) 0 p +
      (∑ k : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun l => axis k l) *ᵥ
        (fun j => d4 (fun q => z i.1 q j) k.succ p)) i.2 =
      (admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z i.1 p) i.2 +
        admFrameForcing (A.lapse p) (F i.1 p) i.2 +
        (∑ j : ι × ADMWaveSlot, C i j p * z j.1 p j.2) at h
  have hP (k : Axis) :
      (∑ j : ι × ADMWaveSlot,
        admFrameSystemPrincipal (A.frame p) (A.lapse p) (A.shift p) (fun l => axis k l) i j *
          d4 (fun q => z j.1 q j.2) k.succ p) =
      (admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun l => axis k l) *ᵥ
        (fun j => d4 (fun q => z i.1 q j) k.succ p)) i.2 :=
    sum_adm_block _ (fun l j => d4 (fun q => z l q j) k.succ p) i.1 i.2
  have hL :
      (∑ j : ι × ADMWaveSlot, (if i.1 = j.1 then
        admFrameLower A.metric A.frame A.lapse A.shift p i.2 j.2 else 0) * z j.1 p j.2) =
      (admFrameLower A.metric A.frame A.lapse A.shift p *ᵥ z i.1 p) i.2 :=
    sum_adm_block _ (fun l => z l p) i.1 i.2
  simp only [add_mul, Finset.sum_add_distrib, hP, hL]
  rw [add_right_comm]
  simpa only [Finset.sum_apply] using h

/-- Retain the framed witness, its signed zero collar, and its covariant box
and jet recovery throughout the open solve slab. -/
theorem exists_framedCovariantCoupledWave_of_zeroCollar (A : ADMCompactExtension G N V K)
    {lo a b hi : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (F : ι → Function4) (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFK : ∀ i, HasCompactSupport (F i))
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, ContDiff ℝ ∞ (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j))
    (hrow : ∀ (i : ι) j l p, j ≠ some none → C (i,j) l p = 0)
    (hF₀ : ∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x i, F i (t,x) = 0) :
    ∃ z : ι → Four → ADMWaveSlot → ℝ,
      (∀ i j, ContinuousOn (fun p => z i p j) (Icc lo hi ×ˢ univ)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => z i p j) (Ioo lo hi ×ˢ univ)) ∧
      (∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3), A.FramedCoupledEquation F C z p) ∧
      (∀ t ∈ (if forward then Icc lo a else Icc b hi), ∀ x i, z i (t,x) = 0) ∧
      ∀ p ∈ Ioo lo hi ×ˢ (univ : Set Space3), ∀ i,
        box A.metric (fun q => z i q none) p =
          F i p - (∑ l : ι × ADMWaveSlot, C (i,some none) l p * z l.1 p l.2) / A.lapse p ∧
        z i p = admFrameState (A.frame p) (admScalarWaveState A.lapse A.shift (fun q => z i q none) p) := by
  obtain ⟨z, _, hc, hs, he, hZ⟩ :=
    A.exists_framedCoupledState (hla.le.trans (hab.trans hbh.le)) forward (fun _ _ => 0) F C hC hCK
      (fun _ _ => contDiff_const) (fun _ _ => HasCompactSupport.zero) hF hFK
  have hclosed : (if forward then a else b) ∈ Icc lo hi := by
    cases forward <;> simp [hla.le, hbh.le, hla.le.trans hab, hab.trans hbh.le]
  have hCollar (t : ℝ) (ht : t ∈ (if forward then Icc lo a else Icc b hi)) (x : Space3) (i : ι) :
      z i (t,x) = 0 :=
    hZ (if forward then a else b) hclosed (by simp) (by cases forward <;> exact hF₀) t
      (by cases forward <;> exact ht) x i
  let f (i : ι) (p : Four) := F i p -
    (∑ l : ι × ADMWaveSlot, C (i,some none) l p * z l.1 p l.2) / A.lapse p
  have he' (i : ι) (p : Four) (hp : p ∈ Ioo lo hi ×ˢ (univ : Set Space3)) :
      A.FramedScalarEquation (f i) (z i) p := by
    unfold FramedScalarEquation framePrincipal
    rw [he i p hp, add_assoc]
    congr 1
    funext j
    rcases j with _ | (_ | j)
    · simp [admFrameForcing, hrow, Pi.add_apply]
    · simp only [admFrameForcing, f, Pi.add_apply]
      have hN := (A.lapse_pos p).ne'
      field_simp
      ring
    · simp [admFrameForcing, hrow, Pi.add_apply]
  exact ⟨z, hc, hs, fun p hp i => he i p hp, hCollar, fun p hp i =>
    A.framedScalarEquation_box_of_zeroCollar forward hla hbh (hs i) (he' i)
      (fun t ht x => hCollar t ht x i) p hp⟩

end ADMCompactExtension

end QG.Scalar.Fields
