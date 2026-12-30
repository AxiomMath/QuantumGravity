import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
import QG.Scalar.Scattering.Radial.Injections
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact Cartesian normalization of the ordered carrier insertion. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonEmbedding

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Scattering (fin_append_volume_preserving)

open private splitTuple splitTuple_preserving prefixCoordinates splitCoordinates
  insert_splitCoordinates from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

def momentumVolumeFactor (c : Constants) (odd : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (c.length ^ (3 * (16 + scalarCount odd)))⁻¹

private theorem scaleShell_map (c : Constants) (d : ℕ) :
    Measure.map (fun q : Shell d => c.length • q) volume =
      ENNReal.ofReal (c.length ^ (3 * d))⁻¹ • (volume : Measure (Shell d)) := by
  have hdim : Module.finrank ℝ (Shell d) = 3 * d := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  have hp := (pow_pos (length_pos c) (3*d))
  rw [Measure.map_addHaar_smul _ (length_pos c).ne', hdim, abs_of_pos (inv_pos.2 hp)]

private theorem prefixCoordinates_preserving (c : Constants) (odd : Bool) :
    MeasurePreserving (prefixCoordinates c odd) volume (momentumVolumeFactor c odd • momenta odd) := by
  let f := fun (q : Shell (16 + scalarCount odd)) => c.length • q
  have hscale : MeasurePreserving f volume
      (momentumVolumeFactor c odd • (volume : Measure (Shell (16 + scalarCount odd)))) :=
    ⟨measurable_const_smul _, scaleShell_map c _⟩
  let g := prefixCoordinates c odd
  have hg : MeasurePreserving (prefixCoordinates c odd ∘ (fun q => c.length⁻¹ • q))
      (volume : Measure (Shell (16 + scalarCount odd))) (momenta odd) := by
    -- This composition cancels only the fixed change of units.
    cases odd with
    | false =>
      have he : (prefixCoordinates c false ∘ (fun q => c.length⁻¹ • q)) =
          (fun q : Shell 16 => (q, (0 : Space3))) := by
        funext q
        apply Prod.ext
        · funext i
          change c.length • (c.length⁻¹ • q i) = q i
          rw [smul_smul, mul_inv_cancel₀ (length_pos c).ne', one_smul]
        · rfl
      rw [he]
      exact ⟨measurable_id.prodMk measurable_const,
        (Measure.prod_dirac (μ := (volume : Measure (Shell 16))) (0 : Space3)).symm⟩
    | true =>
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3)
      have he : (prefixCoordinates c true ∘ (fun q => c.length⁻¹ • q)) = fun q =>
          Prod.map id e (splitTuple (V := Space3) 16 1 q) := by
        funext q
        apply Prod.ext
        · funext i
          change c.length • (c.length⁻¹ • q (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i)
          rw [smul_smul, mul_inv_cancel₀ (length_pos c).ne', one_smul]
        · change c.length • (c.length⁻¹ • q (Fin.natAdd 16 (0 : Fin 1))) = q (Fin.natAdd 16 (0 : Fin 1))
          rw [smul_smul, mul_inv_cancel₀ (length_pos c).ne', one_smul]
      rw [he]
      exact ((MeasurePreserving.id (volume : Measure (Shell 16))).prod
        (volume_preserving_piUnique (fun _ : Fin 1 => Space3))).comp (splitTuple_preserving 16 1)
  have he : (prefixCoordinates c odd ∘ (fun q => c.length⁻¹ • q)) ∘ f = g := by
    funext q
    change prefixCoordinates c odd (c.length⁻¹ • (c.length • q)) = _
    rw [smul_smul, inv_mul_cancel₀ (length_pos c).ne', one_smul]
  change MeasurePreserving g volume (momentumVolumeFactor c odd • momenta odd)
  rw [← he]
  exact (hg.smul_measure (momentumVolumeFactor c odd)).comp hscale

/-- The exact volume factor for the physical units on the carrier alone.
The spectator coordinates retain their original Cartesian volume. -/
theorem splitCoordinates_preserving (c : Constants) (odd : Bool) (n : ℕ) :
    MeasurePreserving (splitCoordinates c odd n) volume
      (momentumVolumeFactor c odd • ((momenta odd).prod (volume : Measure (Shell n)))) := by
  have h := ((prefixCoordinates_preserving c odd).prod
    (MeasurePreserving.id (volume : Measure (Shell n)))).comp
      (splitTuple_preserving (V := Space3) (16 + scalarCount odd) n)
  rw [Measure.prod_smul_left] at h
  exact h


section Chart

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape)

def orderedImage (c : Constants) (odd : Bool) (n : ℕ) : Set (Shell (16 + scalarCount odd + n)) :=
  (Prod.fst ∘ splitCoordinates c odd n) ⁻¹' (A.momenta '' A.domain odd)

theorem orderedImage_measurable (c : Constants) (odd : Bool) (n : ℕ) :
    MeasurableSet (orderedImage A c odd n) :=
  (A.measurable odd).1.preimage (splitCoordinates_preserving c odd n).measurable.fst

def orderedRow (c : Constants) (odd : Bool) (n : ℕ) :
    Shell (16 + scalarCount odd + n) → Row × Shell n :=
  Prod.map (A.read odd) id ∘ splitCoordinates c odd n

abbrev rowProduct (odd : Bool) (n : ℕ) : Measure (Row × Shell n) :=
  ((rows μ odd).restrict (A.domain odd)).prod volume

private theorem chartRead_preserving (odd : Bool) :
    MeasurePreserving (A.read odd) ((momenta odd).restrict (A.momenta '' A.domain odd))
      (((rows μ odd).restrict (A.domain odd)).withDensity (jacobianWeight A)) := by
  let ν := ((rows μ odd).restrict (A.domain odd)).withDensity (jacobianWeight A)
  have ha : ∀ᵐ a ∂ν, a ∈ A.domain odd :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (A.measurableDomain odd))
  have hleft : A.read odd ∘ A.momenta =ᵐ[ν] id :=
    ha.mono fun _ hx => A.recovers hx
  obtain ⟨_, _, hmap⟩ := A.changeOfVariables
  have hm : Measure.map A.momenta ν = (momenta odd).restrict (A.momenta '' A.domain odd) :=
    (hmap odd).2
  refine ⟨(A.measurable odd).2.1, ?_⟩
  have hmeas : Measurable A.momenta := (A.measurable odd).2.2
  rw [← hm, Measure.map_map (A.measurable odd).2.1 hmeas,
    Measure.map_congr hleft, Measure.map_id]

private theorem momenta_sfinite (odd : Bool) : SFinite (momenta odd) := by
  cases odd <;> unfold momenta scalarMeasure <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    infer_instance

private theorem splitCoordinates_restrict_preserving (c : Constants) (odd : Bool) (n : ℕ) :
    MeasurePreserving (splitCoordinates c odd n) (volume.restrict (orderedImage A c odd n))
      (momentumVolumeFactor c odd •
        (((momenta odd).restrict (A.momenta '' A.domain odd)).prod (volume : Measure (Shell n)))) := by
  let : SFinite (momenta odd) := momenta_sfinite odd
  let t : Set (CarrierMomenta × Shell n) := (A.momenta '' A.domain odd) ×ˢ univ
  have ht : MeasurableSet t := (A.measurable odd).1.prod MeasurableSet.univ
  have h := (splitCoordinates_preserving c odd n).restrict_preimage ht
  rw [Measure.restrict_smul, ← Measure.restrict_prod_eq_prod_univ] at h
  have ht' : splitCoordinates c odd n ⁻¹' t = orderedImage A c odd n := by
    ext q
    simp [t, orderedImage]
  rwa [ht'] at h

/-- The physical ordered momenta give the original row-and-spectator
measure times the exact Jacobian in laboratory units. -/
theorem orderedRow_preserving (c : Constants) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    MeasurePreserving (orderedRow A c odd n) (volume.restrict (orderedImage A c odd n))
      ((rowProduct A odd n).withDensity
        (fun a => momentumVolumeFactor c odd * jacobianWeight A a.1)) := by
  let : SFinite (momenta odd) := momenta_sfinite odd
  have h := (((chartRead_preserving A odd).prod
    (MeasurePreserving.id (volume : Measure (Shell n)))).smul_measure
        (momentumVolumeFactor c odd)).comp (splitCoordinates_restrict_preserving A c odd n)
  rw [prod_withDensity_left₀ hJ, ← withDensity_smul' _ _ (by
    unfold momentumVolumeFactor
    exact ENNReal.ofReal_ne_top)] at h
  exact h


def laboratoryWeight (c : Constants) (odd : Bool) (a : Row) : ℝ≥0∞ :=
  momentumVolumeFactor c odd * jacobianWeight A a

private theorem laboratoryWeight_aemeasurable (c : Constants) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    AEMeasurable (fun z : Row × Shell n => laboratoryWeight A c odd z.1) (rowProduct A odd n) :=
  aemeasurable_const.mul (hJ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

theorem laboratoryWeight_toReal (c : Constants) (odd : Bool) {a : Row} (ha : a ∈ A.domain odd) :
    (laboratoryWeight A c odd a).toReal =
      jacobian shape A.scale A.density a / c.length ^ (3 * (16 + scalarCount odd)) := by
  have hp := pow_pos (length_pos c) (3 * (16 + scalarCount odd))
  rw [laboratoryWeight, ENNReal.toReal_mul, momentumVolumeFactor, jacobianWeight,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), ENNReal.toReal_ofReal (jacobian_pos A ha).le,
    div_eq_mul_inv, mul_comm]

def orderedRaw (c : Constants) (odd : Bool) (n : ℕ)
    (g : Row × Shell n → ℂ) (q : Shell (16 + scalarCount odd + n)) : ℂ :=
  if q ∈ orderedImage A c odd n then
    let z := orderedRow A c odd n q
    (Real.sqrt (laboratoryWeight A c odd z.1).toReal : ℂ)⁻¹ * g z
  else 0

private theorem normalizedSquare (a : ℝ≥0∞) (z : ℂ) (ha : 0 < a.toReal) :
    a * ENNReal.ofReal (‖(Real.sqrt a.toReal : ℂ)⁻¹ * z‖^2) = ENNReal.ofReal (‖z‖^2) := by
  have hs := Real.sqrt_pos.2 ha
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow,
    inv_pow, Real.sq_sqrt ha.le]
  conv_lhs =>
    arg 1
    rw [← ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp ha).2.ne]
  rw [← ENNReal.ofReal_mul ha.le]
  congr 1
  field_simp

/-- The inverse half density is an exact norm transfer for every ordered
spin coefficient with square-integrable row-and-spectator data. -/
theorem orderedRaw_lintegral (c : Constants) (odd : Bool) (n : ℕ) (g : Row × Shell n → ℂ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hg : AEMeasurable g (rowProduct A odd n)) :
    (∫⁻ q, ENNReal.ofReal (‖orderedRaw A c odd n g q‖^2)) =
      ∫⁻ z, ENNReal.ofReal (‖g z‖^2) ∂rowProduct A odd n := by
  let f : Row × Shell n → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (‖(Real.sqrt (laboratoryWeight A c odd z.1).toReal : ℂ)⁻¹ * g z‖^2)
  let j : Row × Shell n → ℝ≥0∞ := fun z => laboratoryWeight A c odd z.1
  have hj : AEMeasurable j (rowProduct A odd n) := laboratoryWeight_aemeasurable A c odd n hJ
  have hf : AEMeasurable f (rowProduct A odd n) := by
    have hroot := Real.continuous_sqrt.measurable.comp_aemeasurable hj.ennreal_toReal
    have hc := Complex.continuous_ofReal.measurable.comp_aemeasurable hroot
    exact ((hc.inv.mul hg).norm.pow_const _).ennreal_ofReal
  have hmp : MeasurePreserving (orderedRow A c odd n) (volume.restrict (orderedImage A c odd n))
      ((rowProduct A odd n).withDensity j) := orderedRow_preserving A c odd n hJ
  calc
    _ = ∫⁻ q in orderedImage A c odd n, f (orderedRow A c odd n q) := by
      rw [← lintegral_indicator (orderedImage_measurable A c odd n)]
      apply lintegral_congr
      intro q
      by_cases hq : q ∈ orderedImage A c odd n <;> simp [orderedRaw, f, hq]
    _ = ∫⁻ z, f z ∂(rowProduct A odd n).withDensity j := by
      rw [← hmp.map_eq]
      apply (lintegral_map' _ hmp.measurable.aemeasurable).symm
      rw [hmp.map_eq]
      exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hj hf]
      apply lintegral_congr_ae
      have ha : ∀ᵐ z ∂rowProduct A odd n, z.1 ∈ A.domain odd :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (A.measurableDomain odd))
      filter_upwards [ha] with z hz
      change j z * f z = _
      refine normalizedSquare (j z) (g z) ?_
      change 0 < (laboratoryWeight A c odd z.1).toReal
      rw [laboratoryWeight_toReal A c odd hz]
      exact div_pos (jacobian_pos A hz) (pow_pos (length_pos c) _)

theorem orderedRaw_memLp (c : Constants) (odd : Bool) (n : ℕ) (g : Row × Shell n → ℂ)
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hg : MemLp g 2 (rowProduct A odd n)) :
    MemLp (orderedRaw A c odd n g) 2 volume := by
  let j : Row × Shell n → ℝ≥0∞ := fun z => laboratoryWeight A c odd z.1
  let f : Row × Shell n → ℂ := fun z => (Real.sqrt (j z).toReal : ℂ)⁻¹ * g z
  have hj : AEMeasurable j (rowProduct A odd n) := laboratoryWeight_aemeasurable A c odd n hJ
  have hf : AEMeasurable f (rowProduct A odd n) :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_sqrt.measurable.comp_aemeasurable hj.ennreal_toReal)).inv.mul hg.aemeasurable
  have hmp : MeasurePreserving (orderedRow A c odd n) (volume.restrict (orderedImage A c odd n))
      ((rowProduct A odd n).withDensity j) := orderedRow_preserving A c odd n hJ
  have ho : AEMeasurable (orderedRaw A c odd n g) volume := by
    change AEMeasurable ((orderedImage A c odd n).indicator (f ∘ orderedRow A c odd n)) volume
    exact (aemeasurable_indicator_iff (orderedImage_measurable A c odd n)).mpr
      ((hf.mono_ac (withDensity_absolutelyContinuous _ _)).comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving)
  apply (memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).2
  refine ⟨ho.norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hnorm (y : ℝ) : ‖y ^ 2‖ₑ = ENNReal.ofReal (y ^ 2) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [hnorm]
  rw [orderedRaw_lintegral A c odd n g hJ hg.aemeasurable]
  have h := (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).2
  unfold HasFiniteIntegral at h
  simpa only [hnorm] using h

end Chart

section Permutations

variable {d n : ℕ}

private def fixCarrier (π : Equiv.Perm (Fin (d+n))) : Prop :=
  ∀ i : Fin d, π (Fin.castAdd n i) = Fin.castAdd n i

private def tailPerm (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (d+n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (.refl (Fin d)) ρ)

private theorem tailPerm_fixed (ρ : Equiv.Perm (Fin n)) : fixCarrier (tailPerm (d := d) ρ) := by
  intro i
  change tailPerm ρ (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl i)
  simp [tailPerm, Equiv.permCongr_apply]

private theorem tailPerm_injective : Function.Injective (tailPerm (d := d) (n := n)) := by
  intro ρ τ h
  exact (congrArg Prod.snd (Equiv.Perm.sumCongrHom_injective
    (finSumFinEquiv.permCongr.injective h) : (Equiv.refl (Fin d), ρ) = (Equiv.refl (Fin d), τ)))

private theorem tailPerm_of_fixed (π : Equiv.Perm (Fin (d+n))) (hπ : fixCarrier π) :
    ∃ ρ, tailPerm ρ = π := by
  let e : Fin d ⊕ Fin n ≃ Fin (d+n) := finSumFinEquiv
  let f := e.symm.permCongr π
  have hf (i : Fin d) : f (.inl i) = .inl i := by
    change e.symm (π (Fin.castAdd n i)) = _
    rw [hπ i]
    exact e.symm_apply_apply (.inl i)
  obtain ⟨⟨ψ, ρ⟩, h⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    (σ := f) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i, (hf i).symm⟩)
  have hψ : ψ = Equiv.refl (Fin d) := by
    apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (.inl i : Fin d ⊕ Fin n)
    change Sum.inl (ψ i) = f (.inl i) at he
    exact Sum.inl.inj (he.trans (hf i))
  subst ψ
  refine ⟨ρ, ?_⟩
  exact (congrArg e.permCongr h).trans (e.permCongr.apply_symm_apply π)

private theorem fixed_card (d n : ℕ) :
    (Finset.univ.filter (fixCarrier (d := d) (n := n))).card = n.factorial := by
  let T (ρ : Equiv.Perm (Fin n)) : {π : Equiv.Perm (Fin (d+n)) // fixCarrier π} :=
    ⟨tailPerm ρ, tailPerm_fixed ρ⟩
  have hT : Function.Bijective T := by
    refine ⟨fun _ _ h => tailPerm_injective (congrArg Subtype.val h), ?_⟩
    intro π
    obtain ⟨ρ, hρ⟩ := tailPerm_of_fixed π.val π.property
    exact ⟨ρ, Subtype.ext hρ⟩
  simpa [Fintype.card_subtype, Fintype.card_perm] using (Fintype.card_congr (Equiv.ofBijective T hT)).symm

/-- Ordered support singles out each carrier leg and leaves precisely the
residual permutation group. The residual coefficient is symmetric. -/
structure OrderedCarrier (admitted : Shell (d+n) → Spins (d+n) → Prop)
    (u : Sector (d+n)) : Prop where
  ordered : Ordered u
  support : ∀ᵐ p ∂volume, ∀ σ, u p σ ≠ 0 → admitted p σ
  uniquePlacement : ∀ p σ (π : Equiv.Perm (Fin (d+n))), admitted p σ → admitted (p ∘ π) (σ ∘ π) → fixCarrier π
  residualPermute : ∀ ρ : Equiv.Perm (Fin n), ∀ᵐ p ∂volume, ∀ σ,
    u (p ∘ tailPerm ρ) (σ ∘ tailPerm ρ) = u p σ

def carrierCombinations (d n : ℕ) : ℝ :=
  Real.sqrt (((d+n).factorial : ℝ) / n.factorial)

private theorem factorial_pos (n : ℕ) : (0 : ℝ) < n.factorial := by
  exact_mod_cast Nat.factorial_pos n

private theorem combinations_pos (d n : ℕ) : 0 < carrierCombinations d n :=
  Real.sqrt_pos.2 (div_pos (factorial_pos _) (factorial_pos _))

private theorem combinations_sq (d n : ℕ) :
    carrierCombinations d n ^ 2 = ((d+n).factorial : ℝ) / n.factorial :=
  Real.sq_sqrt (div_nonneg (factorial_pos _).le (factorial_pos _).le)

def symmetricCarrier (u : Sector (d+n)) : Sector (d+n) :=
  (carrierCombinations d n : ℂ) • symmetrize u

theorem symmetricCarrier_valid {admitted : Shell (d+n) → Spins (d+n) → Prop}
    {u : Sector (d+n)} (hu : OrderedCarrier admitted u) : SymmetricSector (symmetricCarrier u) := by
  have h := QG.Scalar.Scattering.ordered_symmetrize hu.ordered
  let b : ℂ := carrierCombinations d n
  refine ⟨fun σ => (h.1 σ).const_smul b, fun π => ?_, ?_⟩
  · filter_upwards [h.2.1 π] with p hp σ
    simp only [symmetricCarrier, Pi.smul_apply, hp]
  · filter_upwards [h.2.2] with p hp σ i
    exact QG.Boson.screen_smul b (hp σ i)

private theorem orderedSum {K : Type*} [AddCommMonoid K]
    {admitted : Shell (d+n) → Spins (d+n) → Prop} {u : Sector (d+n)}
    (hu : OrderedCarrier admitted u) {p : Shell (d+n)} {σ : Spins (d+n)}
    (hp : admitted p σ)
    (hs : ∀ (π : Equiv.Perm (Fin (d+n))), u (p ∘ π) (σ ∘ π) ≠ 0 → admitted (p ∘ π) (σ ∘ π))
    (hr : ∀ ρ : Equiv.Perm (Fin n), u (p ∘ tailPerm ρ) (σ ∘ tailPerm ρ) = u p σ)
    (f : ℂ → K) (hf : f 0 = 0) :
    (∑ π : Equiv.Perm (Fin (d+n)), f (u (p ∘ π) (σ ∘ π))) = n.factorial • f (u p σ) := by
  calc
    _ = ∑ π : Equiv.Perm (Fin (d+n)), if fixCarrier π then f (u p σ) else 0 := by
      apply Finset.sum_congr rfl
      intro π _
      by_cases hπ : fixCarrier π
      · obtain ⟨ρ, rfl⟩ := tailPerm_of_fixed π hπ
        rw [ite_eq_left hπ, hr]
      · rw [ite_eq_right hπ, not_ne_iff.mp (fun hn => hπ (hu.uniquePlacement _ _ _ hp (hs π hn))), hf]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, fixed_card]

private theorem symmetricCarrier_of_sum {u : Sector (d+n)} {p : Shell (d+n)} {σ : Spins (d+n)}
    {v : ℂ} (h : (∑ π : Equiv.Perm (Fin (d+n)), u (p ∘ π) (σ ∘ π)) = n.factorial • v) :
    symmetricCarrier u p σ = (carrierCombinations d n : ℂ)⁻¹ * v := by
  have ha : (carrierCombinations d n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (combinations_pos d n).ne'
  have hN : (((d+n).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul : (carrierCombinations d n : ℂ) ^ 2 * n.factorial = (d+n).factorial := by
    have hsq := (eq_div_iff (factorial_pos n).ne').mp (combinations_sq d n)
    exact_mod_cast hsq
  simp only [symmetricCarrier, Pi.smul_apply, smul_eq_mul, symmetrize, h, nsmul_eq_mul]
  field_simp
  linear_combination v * hmul


private theorem allPermuted {admitted : Shell (d+n) → Spins (d+n) → Prop} {u : Sector (d+n)}
    (hu : OrderedCarrier admitted u) :
    ∀ᵐ p ∂volume, ∀ π : Equiv.Perm (Fin (d+n)),
      (∀ σ, u (p ∘ π) σ ≠ 0 → admitted (p ∘ π) σ) ∧
      ∀ (ρ : Equiv.Perm (Fin n)) σ,
        u ((p ∘ π) ∘ tailPerm ρ) (σ ∘ tailPerm ρ) = u (p ∘ π) σ := by
  have h := ae_all_iff.mpr hu.residualPermute
  apply ae_all_iff.mpr
  intro π
  exact (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (hu.support.and h)

theorem symmetricCarrier_ordered {admitted : Shell (d+n) → Spins (d+n) → Prop} {u : Sector (d+n)}
    (hu : OrderedCarrier admitted u) :
    ∀ᵐ p ∂volume, ∀ σ, admitted p σ →
      symmetricCarrier u p σ = (carrierCombinations d n : ℂ)⁻¹ * u p σ := by
  filter_upwards [allPermuted hu] with p hp σ ha
  apply symmetricCarrier_of_sum
  refine orderedSum hu ha (fun π => (hp π).1 _) ?_ id rfl
  intro ρ
  simpa only [Equiv.Perm.coe_one, Function.comp_id] using (hp 1).2 ρ σ

private theorem symmetricCarrier_mass_at {admitted : Shell (d+n) → Spins (d+n) → Prop}
    {u : Sector (d+n)} (hu : OrderedCarrier admitted u) :
    ∀ᵐ p ∂volume, ∀ σ, ‖symmetricCarrier u p σ‖^2 =
      (∑ π : Equiv.Perm (Fin (d+n)), ‖u (p ∘ π) (σ ∘ π)‖^2) / ((d+n).factorial : ℝ) := by
  filter_upwards [allPermuted hu] with p hp σ
  by_cases hex : ∃ π : Equiv.Perm (Fin (d+n)), u (p ∘ π) (σ ∘ π) ≠ 0
  · obtain ⟨π, hπ⟩ := hex
    have ha := (hp π).1 (σ ∘ π) hπ
    have hsum {K : Type} [AddCommMonoid K] (f : ℂ → K) (hf : f 0 = 0) :
        (∑ τ : Equiv.Perm (Fin (d+n)), f (u (p ∘ τ) (σ ∘ τ))) =
          n.factorial • f (u (p ∘ π) (σ ∘ π)) := by
      calc
        _ = ∑ τ : Equiv.Perm (Fin (d+n)), f (u ((p ∘ π) ∘ τ) ((σ ∘ π) ∘ τ)) :=
          (Equiv.sum_comp (Equiv.mulLeft π) fun τ : Equiv.Perm (Fin (d+n)) =>
            f (u (p ∘ τ) (σ ∘ τ))).symm
        _ = _ := orderedSum hu ha (fun τ => (hp (π * τ)).1 _) (fun ρ => (hp π).2 ρ _) f hf
    rw [symmetricCarrier_of_sum (hsum id rfl), hsum (fun z => ‖z‖^2) (by simp),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (combinations_pos d n),
      mul_pow, inv_pow, combinations_sq, nsmul_eq_mul]
    rw [inv_div, div_mul_eq_mul_div]
    rfl
  · push Not at hex
    simp [symmetricCarrier, symmetrize, hex]

/-- Symmetric sector norm equals the ordered coefficient norm, with
exactly n! residual permutations surviving on an ordered placement. -/
theorem symmetricCarrier_mass {admitted : Shell (d+n) → Spins (d+n) → Prop}
    {u : Sector (d+n)} (hu : OrderedCarrier admitted u) :
    (sectorInner (symmetricCarrier u) (symmetricCarrier u)).re = (sectorInner u u).re := by
  let N := d+n
  rw [QG.Scalar.Scattering.sectorInner_diag_re, QG.Scalar.Scattering.sectorInner_diag_re]
  have hterm (π : Equiv.Perm (Fin N)) :
      (∫ p, ∑ σ : Spins N, ‖u (p ∘ π) (σ ∘ π)‖^2) = ∫ p, ∑ σ, ‖u p σ‖^2 := by
    let e : Shell N ≃ᵐ Shell N := MeasurableEquiv.piCongrLeft (fun _ => Space3) π.symm
    let spin : Spins N ≃ Spins N := Equiv.piCongrLeft (fun _ => Component) π.symm
    have he (p : Shell N) : e p = p ∘ π := by
      funext i
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hs (σ : Spins N) : spin σ = σ ∘ π := by
      funext i
      simp [spin, Equiv.piCongrLeft_apply_eq_cast]
    have hm : MeasurePreserving e volume volume := by
      rw [funext he]
      exact QG.Boson.shell_perm_preserving π
    exact (integral_congr_ae (Eventually.of_forall fun p => by
      simp_rw [← he, ← hs]
      exact Equiv.sum_comp spin (fun σ : Spins N => ‖u (e p) σ‖^2))).trans
      (hm.integral_comp' _)
  have hi (π : Equiv.Perm (Fin N)) : Integrable (fun p => ∑ σ : Spins N,
      ‖u (p ∘ π) (σ ∘ π)‖^2) volume :=
    integrable_finsetSum _ fun σ _ =>
      ((hu.ordered.1 (σ ∘ π)).comp_measurePreserving (QG.Boson.shell_perm_preserving π)).integrable_norm_pow
        (by decide)
  calc
    _ = ∫ p, (∑ π : Equiv.Perm (Fin N), ∑ σ, ‖u (p ∘ π) (σ ∘ π)‖^2) / (N.factorial : ℝ) := by
      apply integral_congr_ae
      filter_upwards [symmetricCarrier_mass_at hu] with p hp
      simp_rw [hp, ← Finset.sum_div]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun π _ => hi π)]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end Permutations

section Installation

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ)

private theorem split_insert (p : CarrierMomenta) (k : Shell n)
    (he : odd = false → p.2 = 0) :
    splitCoordinates c odd n (insertMomenta c odd p k) = (p,k) := by
  have hc : c.length ≠ 0 := (length_pos c).ne'
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change c.length • insertMomenta c odd p k (Fin.castAdd n (Fin.castAdd (scalarCount odd) i)) = p.1 i
      simp only [insertMomenta, Fin.addCases_left]
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    · cases odd with
      | false =>
        change (0 : Space3) = p.2
        exact (he rfl).symm
      | true =>
        change c.length • insertMomenta c true p k (Fin.castAdd n (Fin.natAdd 16 (0 : Fin 1))) = p.2
        change c.length • (c.length⁻¹ • p.2) = p.2
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  · funext i
    change insertMomenta c odd p k (Fin.natAdd (16 + scalarCount odd) i) = k i
    exact Fin.addCases_right i

private theorem split_chart_insert {a : Row} (ha : a ∈ A.domain odd) (k : Shell n) :
    splitCoordinates c odd n (insertMomenta c odd (A.momenta a) k) = (A.momenta a,k) := by
  apply split_insert
  intro h
  subst odd
  exact (A.regular false a ha).2.2.2.2.1

theorem orderedRaw_insert {a : Row} (ha : a ∈ A.domain odd) (k : Shell n)
    (g : Row × Shell n → ℂ) :
    orderedRaw A c odd n g (insertMomenta c odd (A.momenta a) k) =
      (Real.sqrt (laboratoryWeight A c odd a).toReal : ℂ)⁻¹ * g (a,k) := by
  have h := split_chart_insert A c odd n ha k
  have hm : insertMomenta c odd (A.momenta a) k ∈ orderedImage A c odd n := by
    change (splitCoordinates c odd n (insertMomenta c odd (A.momenta a) k)).1 ∈
      A.momenta '' A.domain odd
    rw [h]
    exact ⟨a, ha, rfl⟩
  rw [orderedRaw, ite_eq_left hm]
  change (Real.sqrt (laboratoryWeight A c odd (orderedRow A c odd n
    (insertMomenta c odd (A.momenta a) k)).1).toReal : ℂ)⁻¹ * g _ = _
  simp only [orderedRow, Function.comp_apply, h, Prod.map, id_eq, A.recovers ha]

theorem polygon_factor_eq {a : Row} (ha : a ∈ A.domain odd) :
    A.factor c odd n a =
      carrierCombinations (16 + scalarCount odd) n * Real.sqrt (laboratoryWeight A c odd a).toReal := by
  rw [laboratoryWeight_toReal A c odd ha, Chart.factor, carrierCombinations, ← Real.sqrt_mul]
  · congr 1
    ring
  · exact div_nonneg (factorial_pos _).le (factorial_pos _).le

def polygonSector (g : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ) :
    Sector (16 + scalarCount odd + n) :=
  symmetricCarrier (fun q σ => orderedRaw A c odd n (g σ) q)

theorem polygonSector_read
    {g : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ}
    {admitted : Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (hG : OrderedCarrier admitted (fun q σ => orderedRaw A c odd n (g σ) q))
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ σ,
        admitted (insertMomenta c odd (A.momenta a) k) σ →
        A.factor c odd n a • polygonSector A c odd n g
          (insertMomenta c odd (A.momenta a) k) σ = g σ (a,k) := by
  have hp := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae (symmetricCarrier_ordered hG))
  filter_upwards [chart_pull_ae A hJ hp] with a ha hm
  filter_upwards [ha hm] with k hk σ hs
  have hfactor := (chart_factor_pos (c := c) A hm n).ne'
  have hcomb := (combinations_pos (16 + scalarCount odd) n).ne'
  have hroot : Real.sqrt (laboratoryWeight A c odd a).toReal ≠ 0 := by
    rw [polygon_factor_eq A c odd n hm] at hfactor
    exact (mul_ne_zero_iff.mp hfactor).2
  change (A.factor c odd n a : ℂ) * polygonSector A c odd n g
    (insertMomenta c odd (A.momenta a) k) σ = _
  rw [polygonSector, hk σ hs, orderedRaw_insert A c odd n hm, polygon_factor_eq A c odd n hm,
    Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hcomb, Complex.ofReal_ne_zero.mpr hroot]

theorem polygonSector_mass
    {g : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ}
    {admitted : Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (hG : OrderedCarrier admitted (fun q σ => orderedRaw A c odd n (g σ) q))
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hg : ∀ σ, AEMeasurable (g σ) (rowProduct A odd n)) :
    (sectorInner (polygonSector A c odd n g) (polygonSector A c odd n g)).re =
      ∑ σ, (∫⁻ z, ENNReal.ofReal (‖g σ z‖^2) ∂rowProduct A odd n).toReal := by
  rw [polygonSector, symmetricCarrier_mass hG, QG.Scalar.Scattering.sectorInner_diag_re,
    integral_finsetSum _ (fun σ _ => (hG.ordered.1 σ).integrable_norm_pow (by decide))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    ((hG.ordered.1 σ).aestronglyMeasurable.norm.pow 2), orderedRaw_lintegral A c odd n _ hJ (hg σ)]


open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections

/-- Install the ordered row coefficient into its actual symmetric sector in
the original Fock realization, with no auxiliary copy. -/
theorem exists_polygonOccupation {x : Realized c}
    {g : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ}
    {admitted : Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (hG : OrderedCarrier admitted (fun q σ => orderedRaw A c odd n (g σ) q))
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hg : ∀ σ, AEMeasurable (g σ) (rowProduct A odd n)) :
    ∃ v : x.H.E,
      (x.F.wave (16 + scalarCount odd + n) v =ᵐ[volume] polygonSector A c odd n g) ∧
      (∀ m, 16 + scalarCount odd + n ≠ m → x.F.wave m v =ᵐ[volume] 0) ∧
      ‖v‖^2 = ∑ σ, (∫⁻ z, ENNReal.ofReal (‖g σ z‖^2) ∂rowProduct A odd n).toReal := by
  let N := 16 + scalarCount odd + n
  obtain ⟨v, hv, hzero⟩ := exists_singleOccupation x (symmetricCarrier_valid hG)
  refine ⟨v, hv, hzero, ?_⟩
  have hs := (QG.Scalar.Scattering.fock_sector_diagonal_hasSum x.F v).tsum_eq
  rw [← hs, tsum_eq_single N]
  · rw [QG.Boson.sectorInner_congr hv hv]
    exact polygonSector_mass A c odd n hG hJ hg
  · intro m hm
    rw [QG.Boson.sectorInner_congr (hzero m hm.symm) (hzero m hm.symm)]
    simp [sectorInner]


private theorem insertSpins_injective (odd : Bool) (n : ℕ) :
    Function.Injective (fun p : (Fin 16 → Axis × Axis) × Spins n =>
      insertSpins odd p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · funext i
    have he := congrFun h (Fin.castAdd n (Fin.castAdd (scalarCount odd) i))
    apply Sum.inl.inj (β := Unit)
    simpa only [insertSpins, Fin.addCases_left] using he
  · funext i
    have he := congrFun h (Fin.natAdd (16+scalarCount odd) i)
    simpa only [insertSpins, Fin.addCases_right] using he

/-- The actual polarized row coefficient with the residual Fock section
of the supplied packed field. It has zero value on the other arms and on
spin tuples outside the ordered TT and optional scalar signature. -/
def polygonCoefficient {x : Realized c} (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) (σ : Spins (16 + scalarCount odd + n)) (p : Row × Shell n) : ℂ :=
  if A.armAt p.1.shape = arm z then
    ∑ j : (Fin 16 → Axis × Axis) × Spins n,
      if insertSpins odd j.1 j.2 = σ then
        (A.profile odd p.1 j.1 : ℂ) * x.F.wave n (v (coordinatesOnly p.1)) p.2 j.2
      else 0
  else 0

theorem polygonCoefficient_insert {x : Realized c} (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) (a : Row) (k : Shell n) (τ : Fin 16 → Axis × Axis) (j : Spins n) :
    polygonCoefficient A c odd n z v (insertSpins odd τ j) (a,k) =
      if A.armAt a.shape = arm z then
        (A.profile odd a τ : ℂ) * x.F.wave n (v (coordinatesOnly a)) k j else 0 := by
  unfold polygonCoefficient
  split
  · rw [Finset.sum_eq_single (τ,j)]
    · simp
    · intro p _ hp
      exact ite_eq_right (fun h => hp (insertSpins_injective odd n h))
    · simp
  · rfl


theorem installedPolygon_read {x : Realized c} (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (v : PhysicalPolygonRead.Base → x.H.E) (u : x.H.E)
    {admitted : Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (hG : OrderedCarrier admitted
      (fun q σ => orderedRaw A c odd n (polygonCoefficient A c odd n z v σ) q))
    (hJ : AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hu : x.F.wave (16 + scalarCount odd + n) u =ᵐ[volume]
      polygonSector A c odd n (polygonCoefficient A c odd n z v)) :
    ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd → ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ τ j,
      admitted (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j) →
      A.factor c odd n a • orderedWave odd n u (A.momenta a) k j τ =
        if A.armAt a.shape = arm z then
          A.profile odd a τ • x.F.wave n (v (coordinatesOnly a)) k j else 0 := by
  have h := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n (A.momenta '' A.domain odd)).ae hu)
  filter_upwards [chart_pull_ae A hJ h, polygonSector_read A c odd n hG hJ] with a ha hb hm
  filter_upwards [ha hm, hb hm] with k hk hl τ j hs
  unfold orderedWave
  rw [hk, hl _ hs, polygonCoefficient_insert]
  split <;> rfl

end Installation

section Occupied

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape) (c : Constants)

private theorem occupied_relabel {N : ℕ} {p : Shell N} {σ : Spins N}
    (π : Equiv.Perm (Fin N)) (h : Occupied A c (p ∘ π) (σ ∘ π)) : Occupied A c p σ := by
  obtain ⟨i, l, a, ha, hi, hl, hs⟩ := h
  let i' := i.trans π.toEmbedding
  let l' := l.map π
  refine ⟨i', l', a, ?_, hi, ?_, ?_⟩
  · cases l <;> exact ha
  · cases l <;> exact hl
  · ext j
    have hj := Set.ext_iff.mp hs (π.symm j)
    have he : (π.symm j ∈ clockParticles c (r s.1) (p ∘ π) (σ ∘ π)) ↔
        j ∈ clockParticles c (r s.1) p σ := by
      simp only [clockParticles, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply]
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hj ⊢
    rw [← he, hj]
    have hr : π.symm j ∈ Set.range i ↔ j ∈ Set.range i' := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, (congrArg π hk).trans (π.apply_symm_apply j)⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, π.injective (hk.trans (π.apply_symm_apply j).symm)⟩
    have hlo : l = some (π.symm j) ↔ l' = some j := by
      cases l <;> simp [l', Equiv.eq_symm_apply]
    rw [hr, hlo]

theorem symmetricCarrier_occupied {d n : ℕ}
    {admitted : Shell (d+n) → Spins (d+n) → Prop} {u : Sector (d+n)}
    (hG : OrderedCarrier admitted u)
    (hOcc : ∀ p σ, admitted p σ → Occupied A c p σ) :
    ∀ᵐ p ∂volume, ∀ σ, symmetricCarrier u p σ ≠ 0 → Occupied A c p σ := by
  filter_upwards [allPermuted hG] with p hp σ hs
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (d+n)), u (p ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hs (by simp [symmetricCarrier, symmetrize, hn])
  exact occupied_relabel A c π (hOcc _ _ ((hp π).1 _ hπ))

theorem installedPolygon_occupied {x : Realized c} (odd : Bool) (n : ℕ)
    {g : Spins (16 + scalarCount odd + n) → Row × Shell n → ℂ} {v : x.H.E}
    {admitted : Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop}
    (hG : OrderedCarrier admitted (fun q σ => orderedRaw A c odd n (g σ) q))
    (hOcc : ∀ p σ, admitted p σ → Occupied A c p σ)
    (hWave : x.F.wave (16 + scalarCount odd + n) v =ᵐ[volume] polygonSector A c odd n g)
    (hOther : ∀ m, 16 + scalarCount odd + n ≠ m → x.F.wave m v =ᵐ[volume] 0) :
    IsOccupied A v := by
  intro m
  by_cases hm : 16 + scalarCount odd + n = m
  · subst m
    filter_upwards [hWave, symmetricCarrier_occupied A c hG hOcc] with p hp ho σ h
    exact ho σ (by
      change polygonSector A c odd n g p σ ≠ 0
      rwa [← hp])
  · filter_upwards [hOther m hm] with p hp σ h
    exact (h (congrFun hp σ)).elim

end Occupied

section AllOccupations

private theorem symmetric_zero (N : ℕ) : SymmetricSector (0 : Sector N) :=
  ⟨fun _ => MemLp.zero', fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ fun p _ j => QG.Boson.screen_zero (p j)⟩

private theorem symmetric_add {N : ℕ} {f g : Sector N}
    (hf : SymmetricSector f) (hg : SymmetricSector g) : SymmetricSector (f + g) := by
  refine ⟨fun σ => (hf.1 σ).add (hg.1 σ), fun π => ?_, ?_⟩
  · filter_upwards [hf.2.1 π, hg.2.1 π] with p ha hb σ
    exact congrArg₂ (· + ·) (ha σ) (hb σ)
  · filter_upwards [hf.2.2, hg.2.2] with p ha hb σ j
    exact QG.Boson.screen_add (ha σ j) (hb σ j)

def shiftedSectors {d : ℕ} (f : ∀ n, Sector (d+n)) (N : ℕ) : Sector N :=
  if h : d ≤ N then cast (congrArg Sector (Nat.add_sub_of_le h)) (f (N-d)) else 0

theorem shiftedSectors_valid {d : ℕ} {f : ∀ n, Sector (d+n)}
    (hf : ∀ n, SymmetricSector (f n)) (N : ℕ) : SymmetricSector (shiftedSectors f N) := by
  unfold shiftedSectors
  split
  · rename_i h
    have hcast (N₁ N₂ : ℕ) (e : N₁ = N₂) (q : Sector N₁) (hq : SymmetricSector q) :
        SymmetricSector (cast (congrArg Sector e) q) := by
      cases e
      exact hq
    exact hcast _ _ (Nat.add_sub_of_le h) _ (hf (N-d))
  · exact symmetric_zero N

private theorem shiftedSectors_mass_shift {d : ℕ} (f : ∀ n, Sector (d+n)) (n : ℕ) :
    (sectorInner (shiftedSectors f (n+d)) (shiftedSectors f (n+d))).re =
      (sectorInner (f n) (f n)).re := by
  unfold shiftedSectors
  rw [dite_eq_left (Nat.le_add_left d n)]
  have hm (N N' : ℕ) (e : N = N') (a : Sector N) :
      (sectorInner (cast (congrArg Sector e) a) (cast (congrArg Sector e) a)).re =
        (sectorInner a a).re := by cases e; rfl
  calc
    _ = (sectorInner (f (n+d-d)) (f (n+d-d))).re :=
      hm _ _ (Nat.add_sub_of_le (Nat.le_add_left d n)) _
    _ = _ := congrArg (fun j => (sectorInner (f j) (f j)).re) (Nat.add_sub_cancel n d)

private theorem shiftedSectors_summable {d : ℕ} {f : ∀ n, Sector (d+n)}
    (hf : Summable fun n => (sectorInner (f n) (f n)).re) :
    Summable fun N => (sectorInner (shiftedSectors f N) (shiftedSectors f N)).re :=
  (summable_nat_add_iff d).mp (hf.congr (fun n => (shiftedSectors_mass_shift f n).symm))

private theorem shiftedSectors_tsum {d : ℕ} {f : ∀ n, Sector (d+n)}
    (hf : Summable fun n => (sectorInner (f n) (f n)).re) :
    (∑' N, (sectorInner (shiftedSectors f N) (shiftedSectors f N)).re) =
      ∑' n, (sectorInner (f n) (f n)).re := by
  rw [← (shiftedSectors_summable hf).sum_add_tsum_nat_add d]
  have hzero (N : ℕ) (hN : N ∈ Finset.range d) :
      (sectorInner (shiftedSectors f N) (shiftedSectors f N)).re = 0 := by
    rw [shiftedSectors, dite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hN))]
    simp [sectorInner]
  rw [Finset.sum_eq_zero hzero, zero_add]
  exact tsum_congr (shiftedSectors_mass_shift f)

private theorem mass_add_disjoint {N : ℕ} {f g : Sector N}
    (hf : SymmetricSector f) (hg : SymmetricSector g)
    (h : ∀ᵐ p ∂volume, ∀ σ, f p σ = 0 ∨ g p σ = 0) :
    (sectorInner (f + g) (f + g)).re = (sectorInner f f).re + (sectorInner g g).re := by
  simp only [QG.Scalar.Scattering.sectorInner_diag_re]
  rw [← integral_add (integrable_finsetSum _ fun σ _ => (hf.1 σ).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun σ _ => (hg.1 σ).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by
    rcases hp σ with he | he <;> simp [he]

/-- Sum the two carrier branches over all residual counts in the original
Fock space. The no-overlap premise is on the physical spins and momenta at
each *total* occupation, where both branches can be present. -/
theorem exists_allPolygonOccupations {c : Constants} (x : Realized c)
    (even : ∀ n, Sector (16+n)) (odd : ∀ n, Sector (17+n))
    (he : ∀ n, SymmetricSector (even n)) (ho : ∀ n, SymmetricSector (odd n))
    (hE : Summable fun n => (sectorInner (even n) (even n)).re)
    (hO : Summable fun n => (sectorInner (odd n) (odd n)).re)
    (hApart : ∀ N, ∀ᵐ p ∂volume, ∀ σ,
      shiftedSectors even N p σ = 0 ∨ shiftedSectors odd N p σ = 0) :
    ∃ u : x.H.E, (∀ N, x.F.wave N u =ᵐ[volume] shiftedSectors even N + shiftedSectors odd N) ∧
      ‖u‖^2 = (∑' n, (sectorInner (even n) (even n)).re) +
        (∑' n, (sectorInner (odd n) (odd n)).re) := by
  let f := fun N => shiftedSectors even N + shiftedSectors odd N
  have hf (N : ℕ) : SymmetricSector (f N) :=
    symmetric_add (shiftedSectors_valid he N) (shiftedSectors_valid ho N)
  have hm N := mass_add_disjoint (shiftedSectors_valid he N) (shiftedSectors_valid ho N) (hApart N)
  have hs (N : ℕ) := hm N
  have hsum := (shiftedSectors_summable hE).add (shiftedSectors_summable hO)
  obtain ⟨u, hu⟩ := x.F.full f hf (hsum.congr (fun N => (hs N).symm))
  refine ⟨u, hu, ?_⟩
  have hv := (QG.Scalar.Scattering.fock_sector_diagonal_hasSum x.F u).congr_fun
    (fun N => (congrArg Complex.re (QG.Boson.sectorInner_congr (hu N) (hu N))).symm)
  rw [← hv.tsum_eq, tsum_congr hs, (shiftedSectors_summable hE).tsum_add (shiftedSectors_summable hO),
    shiftedSectors_tsum hE, shiftedSectors_tsum hO]


section Isometry

variable {c : Constants} (x : Realized c) {K : Hilbert}
  (f : ∀ N, K.E → Sector N)
  (hf : ∀ N v, SymmetricSector (f N v))
  (hm : ∀ v, HasSum (fun N => (sectorInner (f N v) (f N v)).re) (‖v‖^2))

private def sectorVector (v : K.E) : x.H.E :=
  (x.F.full (fun N => f N v) (fun N => hf N v) (hm v).summable).choose

private theorem sectorVector_wave (N : ℕ) (v : K.E) :
    x.F.wave N (sectorVector x f hf hm v) =ᵐ[volume] f N v :=
  (x.F.full (fun N => f N v) (fun N => hf N v) (hm v).summable).choose_spec N

private def fockSections : QG.Boson.Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

variable (ha : ∀ N v w, f N (v+w) =ᵐ[volume] f N v + f N w)
  (hs : ∀ N (a : ℂ) v, f N (a • v) =ᵐ[volume] a • f N v)

/-- A complete family of admissible packed columns with the verified
coefficient norm supplies a linear isometry into the given Fock space. -/
def packedInsertion : K.E →ₗᵢ[ℂ] x.H.E where
  toFun := sectorVector x f hf hm
  map_add' v w := by
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    exact (sectorVector_wave x f hf hm N (v+w)).trans ((ha N v w).trans
      (((fockSections x).wave_add N _ _).trans
        ((sectorVector_wave x f hf hm N v).add (sectorVector_wave x f hf hm N w))).symm)
  map_smul' a v := by
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    exact (sectorVector_wave x f hf hm N (a • v)).trans ((hs N a v).trans
      (((fockSections x).wave_smul N _ _).trans ((sectorVector_wave x f hf hm N v).const_smul a)).symm)
  norm_map' v := by
    have h := (QG.Scalar.Scattering.fock_sector_diagonal_hasSum x.F
      (sectorVector x f hf hm v)).congr_fun (fun N => (congrArg Complex.re
        (QG.Boson.sectorInner_congr (sectorVector_wave x f hf hm N v)
          (sectorVector_wave x f hf hm N v))).symm)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.unique (hm v))

theorem packedInsertion_wave (N : ℕ) (v : K.E) :
    x.F.wave N (packedInsertion x f hf hm ha hs v) =ᵐ[volume] f N v :=
  sectorVector_wave x f hf hm N v

end Isometry
end AllOccupations
end QG.Scalar.Microscopic.PhysicalPolygonEmbedding
