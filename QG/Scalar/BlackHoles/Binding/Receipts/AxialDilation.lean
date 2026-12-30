import QG.Scalar.BlackHoles.Binding.Receipts.AxialParity
import QG.Boson.LegActions

/-! The axial subspace and its complement are invariant under positive
physical dilation in Fourier Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Recognition
open QG.Canonical.BH.AxialInput
open scoped Classical Topology ContDiff

namespace QG.Scalar.Binding.AxialDilation

private def dilation (d : ℝ) : Amp →ₗ[ℂ] Amp where
  toFun := dilate d
  map_add' := by intro a b; funext k j; exact mul_add _ _ _
  map_smul' := by intro a b; funext k j; exact mul_left_comm _ _ _

private theorem dilate_harmonic {d : ℝ} (hd : 0 < d) (H : Harmonics) (l : ℕ)
    (j : Fin (2*l+1)) (hl : 2 ≤ l) (f : ℝ → ℂ) :
    dilate d (harmonic H l j hl f) = harmonic H l j hl
      (fun r => ((d ^ (3/2 : ℝ) : ℝ) : ℂ) * f (d*r)) := by
  funext k a
  have hn : ‖d • k‖ = d * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hd.le]
  have ht : ‖d • k‖⁻¹ • (d • k) = ‖k‖⁻¹ • k := by
    rw [hn, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hd.ne', one_mul]
  rw [hn] at ht
  rcases a with a | a
  · simp only [dilate, QG.Canonical.BH.AxialInput.harmonic, Sum.elim_inl, ht, hn, mul_assoc]
  · simp [dilate, QG.Canonical.BH.AxialInput.harmonic]

set_option maxHeartbeats 800000 in
private theorem dilate_annular (H : Harmonics) {d : ℝ} (hd : 0 < d) {a : Amp}
    (ha : a ∈ annularAxial H) : dilate d a ∈ annularAxial H := by
  obtain ⟨l,j,hl,f,hf,⟨u,v,hu,hs⟩,rfl⟩ := ha
  let C : ℂ := (d ^ (3/2 : ℝ) : ℝ)
  let g : ℝ → ℂ := fun r => C * f (d*r)
  refine ⟨l,j,hl,g,contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id)),
    ⟨u/d,v/d,div_pos hu hd,?_⟩,dilate_harmonic hd H l j hl f⟩
  have hg : tsupport g ⊆ (fun r : ℝ => d*r) ⁻¹' tsupport f :=
    (tsupport_smul_subset_right (fun _ : ℝ => C) (fun r : ℝ => f (d*r))).trans
      (tsupport_comp_subset_preimage f (continuous_const.mul continuous_id))
  intro r hr
  have h := hs (hg hr)
  exact ⟨(div_lt_iff₀ hd).2 (by simpa [mul_comm] using h.1),
    (lt_div_iff₀ hd).2 (by simpa [mul_comm] using h.2)⟩

private theorem dilate_span (H : Harmonics) {d : ℝ} (hd : 0 < d) {u : Amp}
    (hu : u ∈ Submodule.span ℂ (annularAxial H)) :
    dilate d u ∈ Submodule.span ℂ (annularAxial H) := by
  change u ∈ (Submodule.span ℂ (annularAxial H)).comap (dilation d)
  refine (Submodule.span_le.mpr (fun a ha => ?_) :
    Submodule.span ℂ (annularAxial H) ≤ (Submodule.span ℂ (annularAxial H)).comap (dilation d)) hu
  exact Submodule.subset_span (dilate_annular H hd ha)

/-- Positive dilation takes the exact closed axial subspace into itself. -/
theorem axial_dilate {H : Harmonics} {d : ℝ} (hd : 0 < d) {u : Amp}
    (hu : axial H u) : axial H (dilate d u) := by
  obtain ⟨v,hv,hU,hV,hlim⟩ := hu
  refine ⟨fun n => dilate d (v n),fun n => dilate_span H hd (hv n),dilate_valid hd hU,
    hV.mono (fun _ => dilate_valid hd), hlim.congr (fun n => ?_)⟩
  change normAmp (v n - u) = normAmp (dilation d (v n) - dilation d u)
  rw [← map_sub]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) (dilate_pair hd (v n-u) (v n-u)).symm

/-- The original complex orthogonal complement is equally invariant. -/
theorem complement_dilate {H : Harmonics} {d : ℝ} (hd : 0 < d) {u : Amp}
    (hu : complement H u) : complement H (dilate d u) := by
  refine ⟨dilate_valid hd hu.1,fun v hv => ?_⟩
  rw [← dilate_inverse hd v, dilate_pair hd]
  exact hu.2 _ (axial_dilate (inv_pos.mpr hd) hv)

open private fock_exp_congr flip_weyl fock_D_congr flipAmp_lp eq_of_ampLp flipAmp_valid flipAmp rep_valid_of_mem
  from QG.Scalar.BlackHoles.Binding.Receipts.AxialParity
open AxialParity

/-- Ordinary scaling commutes with axial parity on the full Fock space. -/
theorem parity_scaling {c : Constants} (x : Realized c) (H : Harmonics) {d : ℝ}
    (hd : 0 < d) (v : x.H.E) :
    (parity x H).flip (x.F.scaling d v) = x.F.scaling d ((parity x H).flip v) := by
  let V := (parity x H).flip
  let A := x.F.scaling d
  have h : A.trans V = V.trans A := by
    apply unitaryOnTotal ((totalSpan _).mpr (coherent_range x.F.expVec ▸ x.F.total))
    rintro ⟨f,hf⟩
    obtain ⟨a,b,ha,hb,he⟩ := (parity x H).decomposition f hf
    have hA := (show Amplitude a from by obtain ⟨_,_,ha',_,_⟩ := ha; exact ha')
    have hAB := amplitude_add hA hb.1
    rw [fock_exp_congr x.F hf hAB he]
    change V (A (x.F.expVec (a+b))) = A (V (x.F.expVec (a+b)))
    have hadd : dilate d (a+b) = dilate d a+dilate d b := (dilation d).map_add a b
    have hneg : dilate d (-a+b) = -dilate d a+dilate d b := by
      change dilation d (-a+b) = _
      rw [map_add, map_neg]
      rfl
    rw [show A (x.F.expVec (a+b)) = x.F.expVec (dilate d (a+b)) from
      x.F.scalingLaw d hd (a+b) hAB, hadd,
      show V (x.F.expVec (dilate d a+dilate d b)) = _ from
        (parity x H).coherent _ _ (axial_dilate hd ha) (complement_dilate hd hb),
      show V (x.F.expVec (a+b)) = _ from (parity x H).coherent _ _ ha hb,
      show A (x.F.expVec (-a+b)) = _ from x.F.scalingLaw d hd _ (amplitude_add (amplitude_neg hA) hb.1),
      hneg]
  exact DFunLike.congr_fun h v

/-- Displacement by a complementary amplitude preserves the two sign sectors. -/
theorem parity_even_weyl {c : Constants} (x : Realized c) {H : Harmonics} {u : Amp}
    (hu : complement H u) (v : x.H.E) :
    (parity x H).flip (x.F.D u v) = x.F.D u ((parity x H).flip v) := by
  have hm : ampLp u ∈ (axialSpace H)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hW := rep_valid_of_mem hw
    have he : ampLp (frameRep w) = w := frameRep_ext (frameRep_ampLp hW)
    have ha := (axial_iff hW).mpr (he.symm ▸ hw)
    rw [← he, ampLp_inner hW hu.1]
    exact hu.2 _ ha
  have hf := flipAmp_valid H hu.1
  have he : flipAmp H u =ᵐ[volume] u := by
    apply eq_of_ampLp hf hu.1
    rw [flipAmp_lp H hu.1, Submodule.reflection_mem_subspace_eq_self hm]
  have h := flip_weyl x H hu.1
  rw [fock_D_congr x.F hf hu.1 he] at h
  exact DFunLike.congr_fun h v

end QG.Scalar.Binding.AxialDilation
