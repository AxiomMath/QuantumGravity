import QG.Scalar.BlackHoles.Microscopic.Emission.RadialProfileSum

/-! Physical shape and radial reads on the real orthogonal bank. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges QG.Scalar.Binding
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic.RadialInsertion

open private wave_sum_ae from QG.Scalar.BlackHoles.Microscopic.Emission.RadialProfileSum
open private reflected_other from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameBanks
open private slotOther from QG.Scalar.BlackHoles.Microscopic.Emission.RadialFrameLinear
open private fockCoordinates from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
open private vacancyShape_neg from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

variable {c : Constants} {x : Realized c} {n : ℕ} {I : Set ℝ}

private theorem patch_mate {P : Patch n} {v : x.H.E} (h : P.wave x I v) :
    P.wave x I (x.θ.boundary.symmetry.mate v) := by
  let : (volume : Measure (Shell n)).IsNegInvariant :=
    ⟨(volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)).map_eq⟩
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    (Measure.measurePreserving_neg (volume : Measure (Shell n))).quasiMeasurePreserving.ae h]
    with k hk hNeg σ hσ
  rw [hk] at hσ
  have hNonzero : x.F.wave n v (-k) σ ≠ 0 := by
    intro hz
    exact hσ (by simp only [QG.Boson.mateSector, hz, map_zero])
  obtain ⟨hE, hp, hs, hlegs⟩ := hNeg σ hNonzero
  have henergy : Body.energy c (-k) = Body.energy c k :=
    congrArg Prod.fst (vacancyTotals_neg c k)
  have hmom : Body.momentum c (-k) = -Body.momentum c k :=
    congrArg Prod.snd (vacancyTotals_neg c k)
  rw [henergy] at hE hp
  rw [hmom, norm_neg] at hp
  rw [vacancyShape_neg] at hs
  refine ⟨hE, hp, ?_, ?_⟩
  · rcases hs with hs | ⟨y, hy, hEq⟩
    · exact Or.inr ⟨-shape k, hs, neg_neg _⟩
    · exact Or.inl ((neg_injective hEq) ▸ hy)
  · intro l
    have hl := hlegs l
    simpa only [Pi.neg_apply, frequency, norm_neg, henergy] using hl

private theorem wave_smul_add (a : ℂ) (v w : x.H.E) :
    x.F.wave n (a • (v + w)) =ᵐ[volume]
      a • (x.F.wave n v + x.F.wave n w) := by
  have hs := (fockCoordinates x.F).wave_smul n a (v + w)
  have ha := (fockCoordinates x.F).wave_add n v w
  filter_upwards [hs, ha] with k hs ha
  change x.F.wave n (a • (v + w)) k = a • (x.F.wave n (v + w) k) at hs
  change x.F.wave n (v + w) k = (x.F.wave n v + x.F.wave n w) k at ha
  rw [hs, ha, Pi.smul_apply]

private theorem patch_smul_add {P : Patch n} {v w : x.H.E} (a : ℂ)
    (hv : P.wave x I v) (hw : P.wave x I w) : P.wave x I (a • (v + w)) := by
  filter_upwards [wave_smul_add a v w, hv, hw] with k hsum hv hw σ hs
  by_cases h : x.F.wave n v k σ = 0
  · apply hw σ
    intro hz
    apply hs
    simp only [hsum, Pi.smul_apply, Pi.add_apply, h, hz, add_zero, smul_zero]
  · exact hv σ h

private theorem profile_smul_add {P : EmissionProfile.Profile n I} {v w : x.H.E} (a : ℂ)
    (hv : P.reads x v) (hw : P.reads x w) : P.reads x (a • (v + w)) := by
  obtain ⟨b, hb, hv⟩ := hv
  obtain ⟨d, hd, hw⟩ := hw
  refine ⟨fun p y => a * (b p y + d p y), measurable_const.mul (hb.add hd), ?_⟩
  filter_upwards [wave_smul_add a v w, hv, hw] with k hsum hv hw
  dsimp only at hv hw ⊢
  simp only [hsum, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_left_comm, mul_add, hv, hw, ← mul_add, mul_left_comm]

variable {m : ℕ} (F : VacancyFrameFamily m) (c : Constants) (r D : ℝ)
variable (hn : m + 2 = 5 ∨ m + 2 = 6) (hcone : r ≤ D / 10) (x : Realized c)
variable (label : ℕ ↪ ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
variable (C : K →ₗᵢ[ℂ] lp (fun _ : ℕ => VacancyMomentumFrameL2 r) 2)

private abbrev realTerm (v : K) (j : ℕ) : x.H.E :=
  bindingRealWeight • (insertFrame F (label j) c r x hn D hcone (C v j) +
    x.θ.boundary.symmetry.mate (insertFrame F (label j) c r x hn D hcone (C (J v) j)))

theorem insertRealFrameSum_hasSum (v : K) :
    HasSum (realTerm F c r D hn hcone x label J C v)
      (insertRealFrameSum F c r D hn hcone x label J C v) := by
  let M := bindingRealFockMate x.θ.boundary.symmetry
  have h := insertFrameSum_hasSum F c r D hn hcone x label (C v)
  have hM := (insertFrameSum_hasSum F c r D hn hcone x label (C (J v))).map
    M.toLinearEquiv.toLinearMap.toAddMonoidHom M.continuous
  exact (h.add hM).const_smul bindingRealWeight

theorem insertRealFrameTerm_patch (v : K) (j : ℕ) :
    (F.patch (label j)).wave x (Ico D (D + 1)) (realTerm F c r D hn hcone x label J C v j) :=
  patch_smul_add bindingRealWeight
    (insertFrame_patch F (label j) c r x hn D hcone (C v j))
    (patch_mate (insertFrame_patch F (label j) c r x hn D hcone (C (J v) j)))

theorem insertRealFrameTerm_other (v : K) (j n : ℕ) (h : n ≠ m + 2) :
    x.F.wave n (realTerm F c r D hn hcone x label J C v j) =ᵐ[volume] 0 := by
  let a := insertFrame F (label j) c r x hn D hcone (C v j)
  let b := insertFrame F (label j) c r x hn D hcone (C (J v) j)
  let M := x.θ.boundary.symmetry.mate
  filter_upwards [wave_smul_add bindingRealWeight a (M b),
    slotOther F (label j) c r D hn hcone x (C v j) n h,
    reflected_other F c r D hn hcone x (label j) (C (J v) j) n h] with k hk ha hb
  change x.F.wave n (bindingRealWeight • (a + M b)) k = 0
  change x.F.wave n a k = 0 at ha
  change x.F.wave n (M b) k = 0 at hb
  simp only [hk, Pi.smul_apply, Pi.add_apply, ha, hb, add_zero, smul_zero]

theorem insertRealFrameSum_reads (v : K) :
    (unitStripProfile (m + 2) D).reads x (insertRealFrameSum F c r D hn hcone x label J C v) := by
  apply profile_reads_hasSum (insertRealFrameSum_hasSum F c r D hn hcone x label J C v)
    (fun j => F.patch (label j))
    (fun _ _ h => F.apart (fun h' => h (label.injective h')))
    (insertRealFrameTerm_patch F c r D hn hcone x label J C v)
  intro j
  exact profile_smul_add bindingRealWeight
    (insertFrame_reads F (label j) c r x hn D hcone (C v j))
    (insertFrame_mate_reads F (label j) c r x hn D hcone (C (J v) j))

theorem insertRealFrameSum_other (v : K) (n : ℕ) (h : n ≠ m + 2) :
    x.F.wave n (insertRealFrameSum F c r D hn hcone x label J C v) =ᵐ[volume] 0 := by
  have hz := ae_all_iff.mpr (fun j => insertRealFrameTerm_other F c r D hn hcone x label J C v j n h)
  refine (ae_all_iff.mpr fun σ : Spins n => ?_).mono fun _ hs => funext hs
  have hs : ∀ᵐ k ∂volume, Summable
      (fun j => ‖x.F.wave n (realTerm F c r D hn hcone x label J C v j) k σ‖) := by
    filter_upwards [hz] with k hk
    simp only [hk, Pi.zero_apply, norm_zero, summable_zero]
  filter_upwards [wave_sum_ae (insertRealFrameSum_hasSum F c r D hn hcone x label J C v) σ hs, hz]
    with k he hk
  simp only [he, hk, Pi.zero_apply, tsum_zero]

end QG.Scalar.Microscopic.RadialInsertion
