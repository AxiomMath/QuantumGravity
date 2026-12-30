import QG.Scalar.Fields.Slices.ADMCholesky
import QG.Scalar.Fields.Slices.ADMFramePrincipal
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth ADM coefficients on all spacetime from a compact interior region. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel

/-- A smooth cutoff with compact support in the open region and value one
on a neighborhood of every point of the given compact set. -/
theorem exists_admNeighborhoodCutoff {S K : Set Four}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ χ : Function4, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
      range χ ⊆ Icc 0 1 ∧ ∀ p ∈ K, χ =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hS hKS
  have hsmall : cthickening (ε / 4) K ⊆ thickening (ε / 2) K :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨χ, hχ, hRange, hSupp, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening isClosed_cthickening hsmall
  have hclose : tsupport χ ⊆ cthickening (ε / 2) K := by
    rw [tsupport, hSupp]
    exact closure_thickening_subset_cthickening _ _
  exact ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hclose,
    hclose.trans ((cthickening_mono (by linarith) K).trans hsub), hRange, by
      intro p hp
      have hmem := self_subset_thickening (show 0 < ε / 4 by positivity) K hp
      filter_upwards [isOpen_thickening.mem_nhds hmem] with q hq
      exact (hOne q).mp (thickening_subset_cthickening _ _ hq)⟩

private theorem contDiff_cutoff_interpolation {S : Set Four} (hS : IsOpen S)
    {χ f : Function4} (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ S)
    (hf : ContDiffOn ℝ ∞ f S) (a : ℝ) :
    ContDiff ℝ ∞ (fun p => (1 - χ p) * a + χ p * f p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ S
  · exact ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const).add
      (hχ.contDiffAt.mul (hf.contDiffAt (hS.mem_nhds hp)))
  · have hzero : (tsupport χ)ᶜ ∈ 𝓝 p :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds fun hp' => hp (hsub hp')
    apply (contDiffAt_const (c := a)).congr_of_eventuallyEq
    filter_upwards [hzero] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

private theorem inverseSpatial_interpolation_pos {G : Mat3} (hG : G.PosDef) {s : ℝ}
    (hs : s ∈ Icc 0 1) : ((1 - s) • (1 : Mat3) + s • G).PosDef := by
  by_cases h : s = 0
  · simp [h, Matrix.PosDef.one]
  · by_cases h' : s = 1
    · simpa [h'] using hG
    · have hone : (1 : Mat3).PosDef := Matrix.PosDef.one
      exact (hone.smul (sub_pos.mpr (lt_of_le_of_ne hs.2 h'))).add
        (hG.smul (lt_of_le_of_ne hs.1 (Ne.symm h)))

/-- A globally smooth positive extension of local ADM coefficients which is
flat off a compact set and agrees locally with the original data near the target set. -/
structure ADMCompactExtension (G : Four → Mat3) (N : Function4)
    (V : Four → Axis → ℝ) (K : Set Four) where
  inverseSpatial : Four → Mat3
  lapse : Function4
  shift : Four → Axis → ℝ
  region : Set Four
  compact : IsCompact region
  inverseSpatial_smooth : ∀ j k, ContDiff ℝ ∞ (fun p => inverseSpatial p j k)
  lapse_smooth : ContDiff ℝ ∞ lapse
  shift_smooth : ∀ j, ContDiff ℝ ∞ (fun p => shift p j)
  inverseSpatial_pos : ∀ p, (inverseSpatial p).PosDef
  lapse_pos : ∀ p, 0 < lapse p
  near : ∀ p ∈ K, inverseSpatial =ᶠ[𝓝 p] G ∧ lapse =ᶠ[𝓝 p] N ∧ shift =ᶠ[𝓝 p] V
  outside : ∀ p ∉ region, inverseSpatial p = 1 ∧ lapse p = 1 ∧ shift p = 0

/-- Convex interpolation with the flat coefficients keeps both strict ADM margins. -/
theorem exists_admCompactExtension_interpolation {S K : Set Four} {G : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hG : ∀ j k, ContDiffOn ℝ ∞ (fun p => G p j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hGpos : ∀ p ∈ S, (G p).PosDef) (hNpos : ∀ p ∈ S, 0 < N p) :
    ∃ (A : ADMCompactExtension G N V K) (χ : Function4), A.region ⊆ S ∧
      range χ ⊆ Icc 0 1 ∧ tsupport χ ⊆ S ∧
      (∀ p, A.inverseSpatial p = (1 - χ p) • (1 : Mat3) + χ p • G p) ∧
      (∀ p, A.lapse p = (1 - χ p) + χ p * N p) ∧
      (∀ p j, A.shift p j = χ p * V p j) := by
  obtain ⟨χ, hχ, hcompact, hsub, hRange, hOne⟩ := exists_admNeighborhoodCutoff hS hK hKS
  let G' : Four → Mat3 := fun p => (1 - χ p) • (1 : Mat3) + χ p • G p
  let N' : Function4 := fun p => (1 - χ p) + χ p * N p
  let V' : Four → Axis → ℝ := fun p j => χ p * V p j
  have hOutside (p : Four) (hp : p ∉ tsupport χ) : G' p = 1 ∧ N' p = 1 ∧ V' p = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport hp
    exact ⟨by simp [G', hz], by simp [N', hz], by funext j; simp [V', hz]⟩
  refine ⟨⟨G', N', V', tsupport χ, hcompact, ?_, ?_, ?_, ?_, ?_, ?_, hOutside⟩,
    χ, hsub, hRange, hsub, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · intro j k
    simpa only [G', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      contDiff_cutoff_interpolation hS hχ hsub (hG j k) ((1 : Mat3) j k)
  · simpa only [N', mul_one] using contDiff_cutoff_interpolation hS hχ hsub hN 1
  · intro j
    simpa only [V', mul_zero, zero_add] using contDiff_cutoff_interpolation hS hχ hsub (hV j) 0
  · intro p
    by_cases hp : p ∈ tsupport χ
    · exact inverseSpatial_interpolation_pos (hGpos p (hsub hp)) (hRange ⟨p, rfl⟩)
    · rw [(hOutside p hp).1]
      exact Matrix.PosDef.one
  · intro p
    by_cases hp : p ∈ tsupport χ
    · have hr := hRange ⟨p, rfl⟩
      have hN := hNpos p (hsub hp)
      by_cases h : χ p = 0
      · simp [N', h]
      · have hs : 0 < χ p := lt_of_le_of_ne hr.1 (Ne.symm h)
        exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (mul_pos hs hN)
    · rw [(hOutside p hp).2.1]
      exact zero_lt_one
  · intro p hp
    exact ⟨(hOne p hp).mono fun q hq => by simp [G', hq],
      (hOne p hp).mono fun q hq => by simp [N', hq],
      (hOne p hp).mono fun q hq => by funext j; simp [V', hq]⟩

/-- A compact positive extension that is flat off the interpolation region. -/
theorem exists_admCompactExtension {S K : Set Four} {G : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hG : ∀ j k, ContDiffOn ℝ ∞ (fun p => G p j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hGpos : ∀ p ∈ S, (G p).PosDef) (hNpos : ∀ p ∈ S, 0 < N p) :
    ∃ A : ADMCompactExtension G N V K, A.region ⊆ S := by
  obtain ⟨A, _, hA, _⟩ :=
    exists_admCompactExtension_interpolation hS hK hKS hG hN hV hGpos hNpos
  exact ⟨A,hA⟩

/-- Localize the ADM coefficients of the actual regular wait near a compact interior region. -/
theorem wait_exists_admCompactExtension {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {K : Set Four} (hK : IsCompact K) (hKS : K ⊆ interior d i ×ˢ (univ : Set Space3)) :
    ∃ A : ADMCompactExtension (fun p => (waitSpatialMetric e d i p)⁻¹) (waitLapse e d i)
      (fun p j => waitShift e d i p j) K, A.region ⊆ interior d i ×ˢ (univ : Set Space3) := by
  obtain ⟨J, hJ⟩ := wait_openADM e hd hi
  have hsub : interior d i ×ˢ (univ : Set Space3) ⊆ J ×ˢ univ :=
    prod_mono hJ.interior_subset subset_rfl
  exact exists_admCompactExtension (isOpen_Ioo.prod isOpen_univ) hK hKS
    (wait_inverseSpatial_smooth e hd hi) (hJ.lapse_smooth.mono hsub)
    (fun j => (hJ.shift_smooth j).mono hsub)
    (fun p hp => (wait_ADM_positive e hd hi hp.1).1.inv)
    (fun p hp => (wait_ADM_positive e hd hi hp.1).2.1)

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}

/-- Cholesky frame of the extended inverse spatial metric. -/
def frame (A : ADMCompactExtension G N V K) (p : Four) : Mat3 :=
  admCholesky (A.inverseSpatial p)

theorem frame_transpose_mul (A : ADMCompactExtension G N V K) (p : Four) :
    (A.frame p)ᵀ * A.frame p = A.inverseSpatial p :=
  admCholesky_transpose_mul (A.inverseSpatial_pos p)

theorem frame_det_pos (A : ADMCompactExtension G N V K) (p : Four) : 0 < (A.frame p).det :=
  admCholesky_det_pos (A.inverseSpatial_pos p)

theorem frame_smooth (A : ADMCompactExtension G N V K) (j k : Axis) :
    ContDiff ℝ ∞ (fun p => A.frame p j k) :=
  contDiffOn_univ.mp (admCholesky_contDiffOn
    (fun p _ => A.inverseSpatial_pos p) (fun a b => (A.inverseSpatial_smooth a b).contDiffOn) j k)

theorem frame_outside (A : ADMCompactExtension G N V K) {p : Four} (hp : p ∉ A.region) :
    A.frame p = 1 := by
  simp [frame, (A.outside p hp).1]

theorem frameInverse_smooth (A : ADMCompactExtension G N V K) (j k : Axis) :
    ContDiff ℝ ∞ (fun p => (A.frame p)⁻¹ j k) :=
  contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (A.frame_smooth a b).contDiffOn)
    (fun p _ => (A.frame_det_pos p).ne') j k)

theorem spatial_smooth (A : ADMCompactExtension G N V K) (j k : Axis) :
    ContDiff ℝ ∞ (fun p => (A.inverseSpatial p)⁻¹ j k) :=
  contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (A.inverseSpatial_smooth a b).contDiffOn)
    (fun p _ => (A.inverseSpatial_pos p).det_pos.ne') j k)

/-- Each symmetric principal entry has a compactly supported smooth correction
to the flat principal entry. -/
theorem principalCorrection (A : ADMCompactExtension G N V K)
    (n : Axis → ℝ) (j k : ADMWaveSlot) :
    let f : Function4 := fun p => admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) n j k -
      admFramePrincipal 1 1 0 n j k
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  have hs : ContDiff ℝ ∞ (fun p => admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) n j k) :=
    contDiffOn_univ.mp (admFramePrincipal_contDiffOn (fun a b => (A.frame_smooth a b).contDiffOn)
      A.lapse_smooth.contDiffOn (fun a => (A.shift_smooth a).contDiffOn) n j k)
  refine ⟨hs.sub contDiff_const, HasCompactSupport.intro A.compact ?_⟩
  intro p hp
  obtain ⟨_, hN, hV⟩ := A.outside p hp
  simp [f, A.frame_outside hp, hN, hV]

end ADMCompactExtension
end QG.Scalar.Fields
