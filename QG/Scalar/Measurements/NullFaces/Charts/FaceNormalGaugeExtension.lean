import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarChargeBounds
import QG.Scalar.Fields.Slices.ADMWaitSupport

/-! A smooth normal gauge extension on an entire regular transverse face. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply matrixOf_id d4_mul)
open QG.Geometry (partialD_scale partialD_sum partialD_mul)

namespace QG.Scalar.Laboratory

open private abs_add_le_of_bounds abs_mul_le_of_bounds abs_sum4_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet

set_option autoImplicit false

/-- Extend a field of prescribed transverse derivatives on the whole face.
The correction is affine in the transverse variable and zero on the face. -/
def faceNormalJetExtension (Z : Space3 → Form4) (p : Four) : Four :=
  p.1 • ∑ k, Z p.2 k • unit4 k

private theorem faceNormalJet_component (Z : Space3 → Form4) (a : Index) :
    (fun p => at4 (faceNormalJetExtension Z p) a) = fun p => p.1 * Z p.2 a := by
  have hUnit (k : Index) : at4 (unit4 k) a = if a = k then 1 else 0 := by
    simpa only [QG.Scalar.Geometry.Gauge.matrixOf_apply, ContinuousLinearMap.id_apply,
      Matrix.one_apply] using congrArg (fun M : Tensor => M a k) matrixOf_id
  funext p
  rw [← coordinate_apply]
  simp only [faceNormalJetExtension, map_smul, map_sum, smul_eq_mul, coordinate_apply, hUnit]
  simp [mul_ite]

private theorem faceNormalJet_d4_snd {f : Function3} {p : Four}
    (hf : DifferentiableAt ℝ f p.2) (i : Index) :
    d4 (fun q => f q.2) i p = fderiv ℝ f p.2 (unit4 i).2 := by
  change fderiv ℝ (f ∘ Prod.snd) p (unit4 i) = _
  rw [fderiv_comp p hf differentiableAt_snd, (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fderiv]
  rfl

private theorem faceNormalJet_d4_fst (p : Four) (i : Index) :
    d4 Prod.fst i p = (unit4 i).1 := by
  rw [d4, (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fderiv]
  rfl

private theorem faceNormalJet_d4_general {Z : Space3 → Form4} {p : Four} {a : Index}
    (hZ : DifferentiableAt ℝ (fun y => Z y a) p.2) (i : Index) :
    d4 (fun q => at4 (faceNormalJetExtension Z q) a) i p =
      p.1 * fderiv ℝ (fun y => Z y a) p.2 (unit4 i).2 + (unit4 i).1 * Z p.2 a := by
  have hZ' : DifferentiableAt ℝ (fun q : Four => Z q.2 a) p := hZ.comp p differentiableAt_snd
  rw [faceNormalJet_component, d4_mul differentiableAt_fst hZ',
    faceNormalJet_d4_fst, faceNormalJet_d4_snd hZ]
  ring

private theorem faceNormalJet_d4_normal {Z : Space3 → Form4} {p : Four} {a : Index}
    (hZ : DifferentiableAt ℝ (fun y => Z y a) p.2) :
    d4 (fun q => at4 (faceNormalJetExtension Z q) a) 0 p = Z p.2 a := by
  simp [faceNormalJet_d4_general hZ, unit4]

private theorem faceNormalJet_d4_spatial {Z : Space3 → Form4} {p : Four} {a : Index}
    (hZ : DifferentiableAt ℝ (fun y => Z y a) p.2) (i : Axis) :
    d4 (fun q => at4 (faceNormalJetExtension Z q) a) i.succ p =
      p.1 * partialD (fun y => Z y a) i p.2 := by
  simp [faceNormalJet_d4_general hZ, unit4, partialD]

/-- Both ordered mixed derivatives of the normal extension are the
spatial derivative of its prescribed transverse first jet. The two
pure second jets vanish on the face. -/
theorem faceNormalJetExtension_secondJets {Z : Space3 → Form4} {U : Set Space3}
    (hU : IsOpen U) (hZ : ∀ a, ContDiffOn ℝ ∞ (fun y => Z y a) U)
    {x : Space3} (hx : x ∈ U) (a : Index) :
    let F := fun p => at4 (faceNormalJetExtension Z p) a
    d4 (d4 F 0) 0 (0,x) = 0 ∧
      (∀ i : Axis, d4 (d4 F 0) i.succ (0,x) = partialD (fun y => Z y a) i x) ∧
      (∀ i : Axis, d4 (d4 F i.succ) 0 (0,x) = partialD (fun y => Z y a) i x) ∧
      ∀ i j : Axis, d4 (d4 F i.succ) j.succ (0,x) = 0 := by
  intro F
  have hn : Prod.snd ⁻¹' U ∈ 𝓝 ((0 : ℝ), x) :=
    (hU.preimage continuous_snd).mem_nhds hx
  have hD (y : Space3) (hy : y ∈ U) : DifferentiableAt ℝ (fun z => Z z a) y :=
    ((hZ a).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hN : d4 F 0 =ᶠ[𝓝 ((0 : ℝ),x)] fun p => Z p.2 a := by
    filter_upwards [hn] with p hp
    exact faceNormalJet_d4_normal (hD p.2 hp)
  have hP (i : Axis) : d4 F i.succ =ᶠ[𝓝 ((0 : ℝ),x)]
      fun p => p.1 * partialD (fun y => Z y a) i p.2 := by
    filter_upwards [hn] with p hp
    exact faceNormalJet_d4_spatial (hD p.2 hp) i
  have hGerm {f k : Function4} (he : f =ᶠ[𝓝 ((0 : ℝ),x)] k) (i : Index) :
      d4 f i (0,x) = d4 k i (0,x) := by
    unfold d4
    rw [he.fderiv_eq]
  have hPD (i : Axis) : DifferentiableAt ℝ (partialD (fun y => Z y a) i) x :=
    ((((hZ a).fderiv_of_isOpen hU (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := axis i))).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hProduct (i : Axis) (j : Index) :
      d4 (d4 F i.succ) j (0,x) = (unit4 j).1 * partialD (fun y => Z y a) i x := by
    have hDiff : DifferentiableAt ℝ (fun p : Four => partialD (fun y => Z y a) i p.2)
        ((0 : ℝ),x) := by
      change DifferentiableAt ℝ ((partialD (fun y => Z y a) i) ∘ Prod.snd) ((0 : ℝ),x)
      exact (hPD i).comp ((0 : ℝ),x) differentiableAt_snd
    rw [hGerm (hP i), d4_mul differentiableAt_fst hDiff,
      faceNormalJet_d4_fst, zero_mul, add_zero]
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [hGerm hN, faceNormalJet_d4_snd (f := fun y : Space3 => Z y a)
      (p := ((0 : ℝ),x)) (hD x hx) 0]
    simp [unit4]
  · rw [hGerm hN, faceNormalJet_d4_snd (f := fun y : Space3 => Z y a)
      (p := ((0 : ℝ),x)) (hD x hx) i.succ]
    rfl
  · rw [hProduct]
    simp [unit4]
  · rw [hProduct]
    simp [unit4]

private def faceNormalGaugeSource (h : Source) (x : Space3) (j : Index) : ℝ :=
  -(if j = 0 then (1 / 2 : ℝ) else 1) * h.1 (0,x) 0 j

/-- The normal derivative needed to set the transverse row of the moved
metric direction to zero on the whole face. -/
def faceNormalGaugeCoefficient (g : Metric4) (h : Source) (x : Space3) : Form4 :=
  (g (0,x))⁻¹ *ᵥ faceNormalGaugeSource h x

/-- The smooth correction that fixes all face points and imposes the
transverse metric gauge. -/
def faceNormalGaugeDisplacement (g : Metric4) (h : Source) : Four → Four :=
  faceNormalJetExtension (faceNormalGaugeCoefficient g h)

/-- Component regularity of the normal derivative on the face. -/
theorem faceNormalGaugeCoefficient_contDiffOn {g : Metric4} {h : Source} {S : Set Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) (a : Index) :
    ContDiffOn ℝ ∞ (fun x => faceNormalGaugeCoefficient g h x a)
      ((fun x : Space3 => ((0 : ℝ),x)) ⁻¹' S) := by
  let U := (fun x : Space3 => ((0 : ℝ),x)) ⁻¹' S
  have hPath : ContDiffOn ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) U :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hMaps : MapsTo (fun x : Space3 => ((0 : ℝ),x)) U S := fun _ hx => hx
  have hB (j : Index) : ContDiffOn ℝ ∞ (fun x => faceNormalGaugeSource h x j) U :=
    contDiffOn_const.mul ((hh 0 j).comp hPath hMaps)
  simp only [faceNormalGaugeCoefficient, Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ =>
    ((inv_contDiffOn_entries hg hd a j).comp hPath hMaps).mul (hB j)

/-- The complete normal correction is smooth on the collar in which
the projected cut point remains in the regular chart. -/
theorem faceNormalGaugeDisplacement_contDiffOn {g : Metric4} {h : Source} {S : Set Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S)
    (hd : ∀ p ∈ S, (g p).det ≠ 0) :
    ContDiffOn ℝ ∞ (faceNormalGaugeDisplacement g h) ((fun p : Four => ((0 : ℝ),p.2)) ⁻¹' S) := by
  unfold faceNormalGaugeDisplacement faceNormalJetExtension
  refine contDiff_fst.contDiffOn.smul (ContDiffOn.sum fun j _ => ?_)
  exact ((faceNormalGaugeCoefficient_contDiffOn hg hh hd j).comp contDiff_snd.contDiffOn
    (fun _ hp => hp)).smul contDiffOn_const

/-- The normal extension enforces the transverse row along the entire
regular face, while its displacement and tangential first derivatives
vanish there. -/
theorem faceNormalGaugeDisplacement_gauge {g : Metric4} {φ : Function4} {h : Source}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S) (hd : ∀ p ∈ S, (g p).det ≠ 0)
    {x : Space3} (hx : (0,x) ∈ S) (hs : (g (0,x)).IsSymm) :
    let X := faceNormalGaugeDisplacement g h
    X (0,x) = 0 ∧
      (∀ a : Index, d4 (fun p => at4 (X p) a) 0 (0,x) = faceNormalGaugeCoefficient g h x a) ∧
      (∀ (i : Axis) (a : Index), d4 (fun p => at4 (X p) a) i.succ (0,x) = 0) ∧
      (∀ j : Index, (movePoints g φ h X).1 (0,x) 0 j = 0) ∧
      (movePoints g φ h X).2 (0,x) = h.2 (0,x) ∧
      ∀ i j : Axis, (movePoints g φ h X).1 (0,x) i.succ j.succ = h.1 (0,x) i.succ j.succ := by
  intro X
  let Z := faceNormalGaugeCoefficient g h
  let U := (fun x : Space3 => ((0 : ℝ), x)) ⁻¹' S
  have hU : IsOpen U := hS.preimage (continuous_const.prodMk continuous_id)
  have hDZ (a : Index) : DifferentiableAt ℝ (fun x => Z x a) x :=
    ((faceNormalGaugeCoefficient_contDiffOn hg hh hd a).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have hZero : X (0,x) = 0 := by simp [X, faceNormalGaugeDisplacement, faceNormalJetExtension]
  have hN (a : Index) : d4 (fun p => at4 (X p) a) 0 (0,x) = Z x a :=
    faceNormalJet_d4_normal (hDZ a)
  have hT (i : Axis) (a : Index) : d4 (fun p => at4 (X p) a) i.succ (0,x) = 0 := by
    exact (faceNormalJet_d4_spatial (hDZ a) i).trans (zero_mul _)
  have hTang (i k : Index) (hi : i ≠ 0) : d4 (fun p => at4 (X p) k) i (0,x) = 0 := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => exact hT i k
  have hRight (j : Index) : (∑ k, g (0,x) j k * Z x k) = faceNormalGaugeSource h x j := by
    change (g (0,x) *ᵥ ((g (0,x))⁻¹ *ᵥ _)) j = _
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd _ hx)), one_mulVec]
  have hLeft (j : Index) : (∑ k, g (0,x) k j * Z x k) = faceNormalGaugeSource h x j := by
    simpa only [← hs.apply j] using hRight j
  have h0 (k : Index) : at4 (0 : Four) k = 0 := by cases k using Fin.cases <;> rfl
  have hRead := faceWard_fixingCut_preservesMeasured (g := g) (φ := φ) h hZero hTang
  refine ⟨hZero, hN, hT, ?_, hRead.1, fun i j => hRead.2 _ _ i.succ_ne_zero j.succ_ne_zero⟩
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [movePoints, lie, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, hZero, h0,
      hN, zero_mul, zero_add, Finset.sum_add_distrib, hLeft, hRight, faceNormalGaugeSource, ite_true]
    ring
  · simp only [movePoints, lie, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, hZero, h0,
      hN, hTang j _ hj, zero_mul, mul_zero, zero_add, add_zero, hLeft, faceNormalGaugeSource,
      hj, ite_false, neg_mul, one_mul, add_neg_cancel]

/-- Entrywise bounds on the normal gauge coefficient and its spatial jet at a
face point. The comparison constants apply uniformly to all matrix entries. -/
theorem faceNormalGaugeCoefficient_bounds {g : Metric4} {h : Source} {x : Space3}
    {B DB H DH : ℝ}
    (hI : ∀ a j, DifferentiableAt ℝ (fun y : Space3 => (g (0,y))⁻¹ a j) x)
    (hh : ∀ j, DifferentiableAt ℝ (fun y : Space3 => h.1 (0,y) 0 j) x)
    (hB : ∀ a j, |(g (0,x))⁻¹ a j| ≤ B)
    (hDB : ∀ i a j, |partialD (fun y : Space3 => (g (0,y))⁻¹ a j) i x| ≤ DB)
    (hH : ∀ j, |h.1 (0,x) 0 j| ≤ H)
    (hDH : ∀ i j, |partialD (fun y : Space3 => h.1 (0,y) 0 j) i x| ≤ DH) :
    (∀ a, |faceNormalGaugeCoefficient g h x a| ≤ 4 * (B * H)) ∧
      ∀ i a, |partialD (fun y => faceNormalGaugeCoefficient g h y a) i x| ≤
        4 * (B * DH + H * DB) := by
  let factor : Index → ℝ := fun j => -(if j = 0 then 1 / 2 else 1)
  have hf (j : Index) : |factor j| ≤ 1 := by
    by_cases hj : j = 0 <;> norm_num [factor, hj]
  have hb (j : Index) : |faceNormalGaugeSource h x j| ≤ H := by
    exact (abs_mul_le_of_bounds (hf j) (hH j)).trans_eq (one_mul H)
  have hbd (j : Index) : DifferentiableAt ℝ (fun y => faceNormalGaugeSource h y j) x :=
    (hh j).const_mul (factor j)
  have hdb (i : Axis) (j : Index) : |partialD (fun y => faceNormalGaugeSource h y j) i x| ≤ DH := by
    change |partialD (fun y => factor j * h.1 (0,y) 0 j) i x| ≤ DH
    rw [partialD_scale]
    exact (abs_mul_le_of_bounds (hf j) (hDH i j)).trans_eq (one_mul DH)
  constructor
  · intro a
    simp only [faceNormalGaugeCoefficient, Matrix.mulVec, dotProduct]
    exact abs_sum4_le_of_bounds fun j => abs_mul_le_of_bounds (hB a j) (hb j)
  · intro i a
    simp only [faceNormalGaugeCoefficient, Matrix.mulVec, dotProduct]
    rw [partialD_sum (f := fun j y => (g (0,y))⁻¹ a j * faceNormalGaugeSource h y j)
      Finset.univ (fun j _ => (hI a j).mul (hbd j)) i]
    exact abs_sum4_le_of_bounds fun j => by
      rw [partialD_mul (hI a j) (hbd j)]
      exact abs_add_le_of_bounds (abs_mul_le_of_bounds (hB a j) (hdb i j))
        (abs_mul_le_of_bounds (hb j) (hDB i a j))

/-- On a regular face the displacement has value zero, the stated covariant
first-jet bound, and a coordinate second-jet bound from its two mixed jets. -/
theorem faceNormalGaugeDisplacement_jetBounds {g : Metric4} {h : Source}
    {S : Set Four} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => h.1 p i j) S) (hd : ∀ p ∈ S, (g p).det ≠ 0)
    {x : Space3} (hx : (0,x) ∈ S) {B DB H DH : ℝ}
    (hB : ∀ a j, |(g (0,x))⁻¹ a j| ≤ B)
    (hDB : ∀ i a j, |partialD (fun y : Space3 => (g (0,y))⁻¹ a j) i x| ≤ DB)
    (hH : ∀ j, |h.1 (0,x) 0 j| ≤ H)
    (hDH : ∀ i j, |partialD (fun y : Space3 => h.1 (0,y) 0 j) i x| ≤ DH) :
    let X := faceNormalGaugeDisplacement g h
    FaceKomarDisplacementBound g X (0,x) 0 (4 * (B * H)) ∧
      ∀ i j a, |d4 (d4 (fun q => at4 (X q) a) i) j (0,x)| ≤ 4 * (B * DH + H * DB) := by
  intro X
  let Z := faceNormalGaugeCoefficient g h
  let U := (fun y : Space3 => ((0 : ℝ), y)) ⁻¹' S
  have hU : IsOpen U := hS.preimage (continuous_const.prodMk continuous_id)
  have hZ (a : Index) : ContDiffOn ℝ ∞ (fun y => Z y a) U :=
    faceNormalGaugeCoefficient_contDiffOn hg hh hd a
  have hDiff (f : Function4) (hf : ContDiffOn ℝ ∞ f S) :
      DifferentiableAt ℝ (fun y : Space3 => f (0,y)) x := by
    have hFn := (hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
    have hPath : DifferentiableAt ℝ (fun y : Space3 => ((0 : ℝ),y)) x :=
      ((contDiff_const.prodMk contDiff_id).contDiffAt (n := ∞)).differentiableAt (by simp)
    exact hFn.comp x hPath
  obtain ⟨hV, hDV⟩ := faceNormalGaugeCoefficient_bounds
    (fun a j => hDiff _ (inv_contDiffOn_entries hg hd a j))
    (fun j => hDiff _ (hh 0 j)) hB hDB hH hDH
  have hZdiff (a : Index) : DifferentiableAt ℝ (fun y => Z y a) x :=
    ((hZ a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hZero : X (0,x) = 0 := by simp [X, faceNormalGaugeDisplacement, faceNormalJetExtension]
  have hAtZero (a : Index) : at4 (X (0,x)) a = 0 := by
    rw [hZero]
    cases a using Fin.cases <;> rfl
  have hVnonneg : 0 ≤ 4 * (B * H) := (abs_nonneg _).trans (hV 0)
  have hDVnonneg : 0 ≤ 4 * (B * DH + H * DB) := (abs_nonneg _).trans (hDV 0 0)
  constructor
  · refine ⟨fun a => by simp [hAtZero], fun i a => ?_⟩
    simp only [faceVectorDerivative, hAtZero, mul_zero, Finset.sum_const_zero, add_zero]
    change |d4 (fun p => at4 (faceNormalJetExtension Z p) a) i (0,x)| ≤ 4 * (B * H)
    cases i using Fin.cases with
    | zero =>
      rw [faceNormalJet_d4_normal (Z := Z) (a := a) (p := ((0 : ℝ),x)) (hZdiff a)]
      exact hV a
    | succ i =>
      rw [faceNormalJet_d4_spatial (Z := Z) (a := a) (p := ((0 : ℝ),x)) (hZdiff a) i,
        zero_mul, abs_zero]
      exact hVnonneg
  · intro i j a
    change |d4 (d4 (fun p => at4 (faceNormalJetExtension Z p) a) i) j (0,x)| ≤
      4 * (B * DH + H * DB)
    obtain ⟨hNN, hNT, hTN, hTT⟩ := faceNormalJetExtension_secondJets hU hZ hx a
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa only [hNN, abs_zero] using hDVnonneg
      | succ j => rw [hNT j]; exact hDV j a
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [hTN i]; exact hDV i a
      | succ j => simpa only [hTT i j, abs_zero] using hDVnonneg

/-- At a rim point with a zero metric germ, the whole normal displacement
vanishes on a spacetime neighborhood, including transverse derivatives. -/
theorem faceNormalGaugeDisplacement_zero_germ {g : Metric4} {h : Source} {x : Space3}
    (hh : h.1 =ᶠ[𝓝 ((0 : ℝ),x)] 0) :
    faceNormalGaugeDisplacement g h =ᶠ[𝓝 ((0 : ℝ),x)] 0 := by
  have hProj : Continuous (fun p : Four => ((0 : ℝ),p.2)) :=
    continuous_const.prodMk continuous_snd
  have hNear := hh.comp_tendsto (hProj.continuousAt (x := ((0 : ℝ),x))).tendsto
  filter_upwards [hNear] with p hp
  have hZero : h.1 (0,p.2) = 0 := hp
  have hB : faceNormalGaugeSource h p.2 = 0 := by
    ext j
    simp [faceNormalGaugeSource, hZero]
  simp [faceNormalGaugeDisplacement, faceNormalJetExtension, faceNormalGaugeCoefficient, hB]

end QG.Scalar.Laboratory
