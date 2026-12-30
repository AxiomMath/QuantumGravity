import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedOldSeparation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPhysicalSplit
import QG.Boson.WhiteActions

/-! Same-arm orthogonality of the original synthesized resident coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition QG.Canonical QG.Witness
open QG.Canonical.BH.IdleLaw (Opening Feed RecoilSpace polygonMeasure fieldContinued)
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalOrderedSameArmGram

open PhysicalPolygonRead (Coefficients Insertion baseCharge rowMask)
open PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open PhysicalPolygonResidualCoefficients (CoefficientIdentity)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonInstalledGram (ResidualBand PackedResidualSupport MaskedReadGram)
open PhysicalPolygonEmbeddingAssembly (SharedArmGram)
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
open private restoreMultiplier_borel radius_pos radius_one_le Windows.radius_lt
  mul_rpow_le nearestScale_one_le markerBand_le_two travelling_eq_zero_of_label
  packed_wave_congr waveCoefficient_adjoint polygon_nested_of_ae polygon_ae_of_nested
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private indicator_amplitude from QG.Canonical.BlackHoles.PartnerSplit
open private exponential_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
open private coherent_pairs_total from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem restore_wave (X : Space3) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n (restore x 0 X v) k σ =
        cis (-⟪X,(freeTotal c.hbar k).2⟫_ℝ / c.mass) * x.F.wave n v k σ := by
  let S := sectors x
  let q (i : WaveIndex) (k : Shell i.1) := freeTotal c.hbar k
  have hq (i : WaveIndex) : Measurable (q i) :=
    (ShellObservable.charge c.hbar).measurable i.1
  have hP (B : Set Four) (hB : MeasurableSet B) (w : x.H.E) (i : WaveIndex) :
      ∀ᵐ k ∂waveMeasure i,
        S.coordinate i (x.F.charge.P B w) k =
          if q i k ∈ B then S.coordinate i w k else 0 := by
    filter_upwards [x.F.particles B hB i.1 w, S.coordinate_ae i (x.F.charge.P B w),
      S.coordinate_ae i w] with k hk hc hw
    rw [hc]
    by_cases hb : q i k ∈ B
    · rw [ite_eq_left hb, hw]
      rw [ite_eq_left (show freeTotal c.hbar k ∈ B from hb)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right hb]
      rw [ite_eq_right (show freeTotal c.hbar k ∉ B from hb)] at hk
      exact congrFun hk i.2
  apply ae_all_iff.mpr
  intro σ
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hP
      (restoreMultiplier_borel (c := c) 0 X) v ⟨n,σ⟩,
    S.coordinate_ae ⟨n,σ⟩ (restore x 0 X v), S.coordinate_ae ⟨n,σ⟩ v]
    with k hk hc hv
  change S.coordinate ⟨n,σ⟩ (restore x 0 X v) k = _ at hk
  rw [hv, hc] at hk
  simpa [S, sectors, q, forward] using hk

/-- Every original momentum-spin support is preserved by the common spatial restoration. -/
theorem restore_supported (X : Space3) {v : x.H.E}
    {A : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v A) :
    BodyPlacement.Supported x (restore x 0 X v) A := by
  intro n
  filter_upwards [hv n, restore_wave X v n] with k hk hφ σ hne
  exact hk σ (fun hz => hne (by rw [hφ, hz, mul_zero]))

private theorem restore_phase_mul (X : Space3) {n : ℕ} (k : Shell n) :
    cis (-⟪X,(freeTotal c.hbar k).2⟫_ℝ / c.mass) =
      ∏ j, Complex.exp (-Complex.I * (⟪(c.hbar / c.mass) • X,k j⟫_ℝ : ℂ)) := by
  have he : -⟪X,(freeTotal c.hbar k).2⟫_ℝ / c.mass =
      - ∑ j, ⟪(c.hbar / c.mass) • X,k j⟫_ℝ := by
    rw [freeTotal_space, inner_sum]
    simp only [real_inner_smul_right, real_inner_smul_left, ← Finset.mul_sum]
    ring
  rw [cis, he, Complex.ofReal_neg, mul_neg, ← neg_mul, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

private theorem restore_expVec (X : Space3) {f : Amp} (hf : Amplitude f) :
    restore x 0 X (x.F.expVec f) = x.F.expVec (spaceAmp ((c.hbar / c.mass) • X) f) := by
  apply (sectors x).ext
  intro n
  filter_upwards [restore_wave X (x.F.expVec f) n, x.F.exponential f hf n,
    x.F.exponential _ (space_valid ((c.hbar / c.mass) • X) hf) n] with k hr hf' hshift
  funext σ
  change x.F.wave n (restore x 0 X (x.F.expVec f)) k σ =
    x.F.wave n (x.F.expVec (spaceAmp ((c.hbar / c.mass) • X) f)) k σ
  rw [hr, hf', hshift, restore_phase_mul]
  simp only [exponentialSector, spaceAmp, Finset.prod_mul_distrib, mul_div_assoc]

private theorem restore_probe (X : Space3) (u v : x.H.E) :
    ⟪u, restore x 0 X v⟫_ℂ = ⟪restore x 0 (-X) u, v⟫_ℂ := by
  apply (x.F.inner _ _).unique
  refine (x.F.inner _ _).congr_fun fun n => ?_
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards [restore_wave X v n, restore_wave (-X) u n] with k hv hu
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hv, hu, map_mul]
  have hphase (t : ℝ) : conj (cis t) = cis (-t) := by
    simp [cis, ← Complex.exp_conj, map_mul]
  rw [hphase, inner_neg_left, neg_neg, ← neg_div]
  ring

private theorem restore_inverse (X : Space3) (u : x.H.E) :
    restore x 0 (-X) (restore x 0 X u) = u := by
  apply (sectors x).ext
  intro n
  filter_upwards [restore_wave X u n, restore_wave (-X) (restore x 0 X u) n]
    with k hk hk'
  funext σ
  change x.F.wave n (restore x 0 (-X) (restore x 0 X u)) k σ = x.F.wave n u k σ
  rw [hk', hk, ← mul_assoc, inner_neg_left, neg_neg, neg_div]
  have hc (t : ℝ) : cis t * cis (-t) = 1 := by
    rw [cis, cis, ← Complex.exp_add]
    simp
  rw [hc, one_mul]

private def frequencyProjection {A : Set Space3} (hA : MeasurableSet A) : WaveProjection where
  keep := A.indicator
  valid := fun _ hf => indicator_amplitude hA hf
  symmetric f g _ _ := by
    unfold pairAmp
    apply integral_congr_ae
    exact ae_of_all _ fun k => by by_cases hk : k ∈ A <;> simp [hk]
  idempotent f g _ _ := by
    congr 1
    funext k a
    by_cases hk : k ∈ A <;> simp [hk]

private theorem indicator_coherent {A : Set Space3} (hA : MeasurableSet A) {v : x.H.E}
    (hv : BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∈ A))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪x.F.expVec ((frequencyProjection hA).merge f g), v⟫_ℂ = ⟪x.F.expVec f, v⟫_ℂ := by
  apply (x.F.inner _ _).unique
  refine (x.F.inner _ _).congr_fun fun n => ?_
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards [hv n, x.F.exponential f hf n,
    x.F.exponential _ ((frequencyProjection hA).valid_merge hf hg) n] with k hk hfull hcut
  rw [hfull, hcut]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : x.F.wave n v k σ = 0
  · simp [h]
  · have he : exponentialSector ((frequencyProjection hA).merge f g) n k σ =
        exponentialSector f n k σ := by
      unfold exponentialSector
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [WaveProjection.merge, WaveProjection.reject, frequencyProjection, hk σ h j]
    rw [he]

private theorem complement_coherent {A : Set Space3} (hA : MeasurableSet A) {v : x.H.E}
    (hv : BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ A))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪x.F.expVec ((frequencyProjection hA).merge f g), v⟫_ℂ = ⟪x.F.expVec g, v⟫_ℂ := by
  have he : (frequencyProjection hA).merge f g = (frequencyProjection hA.compl).merge g f := by
    funext k a
    by_cases hk : k ∈ A <;>
      simp [WaveProjection.merge, WaveProjection.reject, frequencyProjection, hk,
        show k ∈ Aᶜ ↔ k ∉ A from Iff.rfl]
  rw [he]
  exact indicator_coherent hA.compl hv hg hf

private theorem split_eq_pair_of_probes {A : Set Space3} (hA : MeasurableSet A)
    (D : Split x.H x.H x.H) {v u : x.H.E} (hu : u ≠ 0)
    (F : Amp → ℂ)
    (h : ∀ f g, Amplitude f → Amplitude g →
      ⟪x.F.expVec ((frequencyProjection hA).merge f g), v⟫_ℂ =
        ⟪x.F.expVec f,u⟫_ℂ * F g) :
    ∃ w, splitLift x.F D (frequencyProjection hA) v = D.pair u w := by
  let E := splitLift x.F D (frequencyProjection hA)
  have hprobe (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) :
      ⟪D.pair (x.F.expVec f) (x.F.expVec g), E v⟫_ℂ = ⟪x.F.expVec f,u⟫_ℂ * F g := by
    change ⟪D.pair (x.F.expVec f) (x.F.expVec g), E.toContinuousLinearMap v⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪mergeLift x.F D (frequencyProjection hA) (D.pair (x.F.expVec f) (x.F.expVec g)),v⟫_ℂ = _
    rw [mergeLift_expVec x.F D _ hf hg, h f g hf hg]
  obtain ⟨f, hf, hnon⟩ : ∃ f, Amplitude f ∧ ⟪x.F.expVec f,u⟫_ℂ ≠ 0 := by
    by_contra! hz
    apply hu
    apply eqByTotal (exponential_total x.F)
    intro f
    simpa only [inner_zero_right] using hz f.val f.property
  let L := pairWith (QG.Scalar.Records.swapLegs D) (x.F.expVec f)
  let w := (⟪x.F.expVec f,u⟫_ℂ)⁻¹ • L.adjoint (E v)
  have hw (g : Amp) (hg : Amplitude g) : ⟪x.F.expVec g,w⟫_ℂ = F g := by
    rw [inner_smul_right, L.adjoint_inner_right]
    change (⟪x.F.expVec f,u⟫_ℂ)⁻¹ * ⟪D.pair (x.F.expVec f) (x.F.expVec g),E v⟫_ℂ = _
    rw [hprobe f g hf hg, ← mul_assoc, inv_mul_cancel₀ hnon, one_mul]
  refine ⟨w, eqByTotal (coherent_pairs_total x D) fun f => ?_⟩
  rw [D.inner, hprobe _ _ f.1.property f.2.property, hw _ f.2.property]


section Coefficients

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

private theorem recoil_fixed (T : QG.Canonical.BH.IdleLaw.RecoilTransform x.H)
    (A : Op x.H) (u : RecoilSpace x.H) (h : ∀ᵐ q ∂volume, A (u q) = u q) :
    ∀ᵐ q ∂volume, A (T.fourier u q) = T.fourier u q := by
  have hu : A.compLp u = u := Lp.ext (by
    filter_upwards [A.coeFn_compLp u, h] with q hq hv
    exact hq.trans hv)
  have hT := PhysicalPolygonResidualSupport.recoil_commute_compLp T A u
  rw [hu] at hT
  filter_upwards [A.coeFn_compLp (T.fourier u)] with q hq
  exact hq.symm.trans (congrArg (fun z : RecoilSpace x.H => z q) hT.symm)

/-- A constant bounded residual test fixed on the actual placed inputs is
fixed on the original synthesized coefficient after recoil and radial read. -/
theorem coefficient_fixed (G : Feed p P) (A : Op x.H)
    {v : x.H.E} {z : Slot} {V : Coefficients P} (hCoef : CoefficientIdentity G v z V)
    (hField : ∀ᵐ g ∂P.frame.μ, ∀ e : PartnerFrame.Signs,
      ∀ᵐ q ∂volume, A (fieldContinued G v g e z q) = fieldContinued G v g e z q) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, A (V q) = V q := by
  let d (q : PhysicalPolygonRead.Base) := A (V q) - V q
  have hd : AEStronglyMeasurable d (polygonMeasure P.frame.μ) :=
    (A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V)).sub
      (Lp.aestronglyMeasurable V)
  have hin (probe : x.H.E) :
      ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
        ⟪probe,d (g,k,ζ,y)⟫_ℂ = 0 := by
    filter_upwards [hCoef, hField] with g hg hgF
    obtain ⟨u, hRep, hRead⟩ := hg
    have hWave : ∀ᵐ k : Space3 ∂volume, ∀ a : PartnerFrame.Signs, ∀ w : x.H.E,
        QG.Canonical.BH.IdleLaw.waveCoefficient G (A.adjoint w) (u a) k =ᵐ[volume]
          QG.Canonical.BH.IdleLaw.waveCoefficient G w (u a) k := by
      apply ae_all_iff.mpr
      intro a
      apply waveCoefficient_adjoint G A (u a)
      apply recoil_fixed
      filter_upwards [hRep a, hgF a] with q hq hp
      rw [hq, hp]
    filter_upwards [hRead probe, hRead (A.adjoint probe), hWave] with k hk hkA hkk
    filter_upwards [hk, hkA] with ζ hζ hζA
    filter_upwards [hζ, hζA] with y hy hyA
    change ⟪probe,A (V (g,k,ζ,y)) - V (g,k,ζ,y)⟫_ℂ = 0
    rw [inner_sub_right, ← A.adjoint_inner_left, hyA, hy]
    apply sub_eq_zero.mpr
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    exact congrArg (fun a => PartnerEntry.scalarFourier e d * a)
      (packed_wave_congr z e (hkk (e.1,d) probe) ζ y)
  have hm (probe : x.H.E) : (fun q => ⟪probe,d q⟫_ℂ) =ᵐ[polygonMeasure P.frame.μ] 0 := by
    have hsurrogate : ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪probe,hd.mk d q⟫_ℂ = 0 := by
      apply polygon_ae_of_nested
      · exact measurableSet_eq_fun
          ((innerSL ℂ probe).continuous.comp_stronglyMeasurable hd.stronglyMeasurable_mk).measurable
          measurable_const
      · filter_upwards [polygon_nested_of_ae hd.ae_eq_mk, hin probe] with g hg hp
        filter_upwards [hg, hp] with k hk hp
        filter_upwards [hk, hp] with ζ hζ hp
        filter_upwards [hζ, hp] with y hy hp
        rw [← hy, hp]
    filter_upwards [hd.ae_eq_mk, hsurrogate] with q hq hz
    exact (congrArg (fun t => ⟪probe,t⟫_ℂ) hq).trans hz
  obtain ⟨S, hS, hmem⟩ := hd.isSeparable_ae_range
  have hz : d =ᵐ[polygonMeasure P.frame.μ] 0 := by
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℂ hS _ hmem
    intro l
    obtain ⟨probe, rfl⟩ := (InnerProductSpace.toDual ℂ x.H.E).surjective l
    simpa only [InnerProductSpace.toDual_apply_apply] using hm probe
  exact hz.mono fun _ hq => sub_eq_zero.mp hq

/-- Orthogonality on the intersection of the two actual charge events
suffices for their independent masks. -/
theorem masked_inner_of_overlap {U V : Coefficients P} {S T : Set Four}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ᵐ q ∂polygonMeasure P.frame.μ,
      baseCharge q ∈ S → baseCharge q ∈ T → ⟪U q,V q⟫_ℂ = 0) :
    ⟪rowMaskCLM hS U, rowMaskCLM hT V⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h, rowMaskCLM_ae hS U, rowMaskCLM_ae hT V] with q hq hu hv
  rw [hu, hv]
  by_cases hs : baseCharge q ∈ S <;> by_cases ht : baseCharge q ∈ T
  · simp [rowMask, hs, ht, hq hs ht]
  all_goals simp [rowMask, hs, ht]

private theorem coefficient_inner_of_field_cut (G : Feed p P) (A : Op x.H)
    (hA : A.adjoint = A)
    {v v' : x.H.E} {z z' : Slot} {U V : Coefficients P}
    (hU : CoefficientIdentity G v z U) (hV : CoefficientIdentity G v' z' V)
    (hu : ∀ᵐ g ∂P.frame.μ, ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂volume,
      A (fieldContinued G v g e z q) = fieldContinued G v g e z q)
    (hv : ∀ᵐ g ∂P.frame.μ, ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂volume,
      A (fieldContinued G v' g e z' q) = 0) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪U q,V q⟫_ℂ = 0 := by
  have hV' := coefficient_fixed G (ContinuousLinearMap.id ℂ x.H.E - A) hV (by
    filter_upwards [hv] with g hg e
    filter_upwards [hg e] with q hq
    simp [hq])
  filter_upwards [coefficient_fixed G A hU hu, hV'] with q hq hq'
  have hz : A (V q) = 0 := by
    simpa using (sub_eq_self.mp (show V q - A (V q) = V q from hq'))
  rw [← hq, ← A.adjoint_inner_right, hA, hz, inner_zero_right]

end Coefficients

section HardShell

private def hardMomenta (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) : Set Space3 :=
  {k | r s.1 ^ (54 / 100 : ℝ) < frequency c k}

private theorem measurable_hardMomenta (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) :
    MeasurableSet (hardMomenta c s) :=
  measurableSet_lt measurable_const (continuous_const.mul continuous_norm).measurable

private theorem hardBand_mem_hardMomenta {C m : ℝ} (hw : Windows s C)
    (hm : threshold s < m) {k : Space3} (hk : frequency c k ∈ Body.hardBand m) :
    k ∈ hardMomenta c s := by
  have hpow : r s.1 ^ (54 / 100 : ℝ) * 25 ≤ threshold s := by
    calc
      _ ≤ r s.1 ^ (54 / 100 : ℝ) * r s.1 ^ (17 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_left hw.hardFloor (Real.rpow_nonneg (radius_pos s).le _)
      _ ≤ threshold s := by
        rw [← Real.rpow_add (radius_pos s)]
        exact Real.rpow_le_rpow_of_exponent_le (radius_one_le s) (by norm_num [threshold])
  exact (show r s.1 ^ (54 / 100 : ℝ) < frequency c k from by linarith only [hpow, hm, hk.1])

private theorem hard_supported {b : Radius} {C m τ : ℝ} (hw : Windows s C)
    (hm : threshold s < m) {v : x.H.E} (hv : BodyPlacement.Hard x b m τ C v) :
    BodyPlacement.Supported x v (fun n k _ =>
      n = 8 ∧ |Body.energy c k - m| ≤ C * m ^ (-1 + τ) ∧
        ∀ j, k j ∈ hardMomenta c s) := by
  intro n
  by_cases hn : n = 8
  · subst n
    obtain ⟨_, _, _, g, _, _, hts, _, _, hrep⟩ := hv
    filter_upwards [hrep] with k hk σ hne
    have hg : k ∈ tsupport g := by
      by_contra h
      have hg0 : g k = 0 := not_not.mp fun hn => h (subset_closure hn)
      exact hne (by rw [hk]; simp [ReferenceShell.coefficient, hg0])
    exact ⟨rfl, (le_add_of_nonneg_right (norm_nonneg _)).trans (hts k hg).2,
      fun j => hardBand_mem_hardMomenta hw hm ((hts k hg).1 j)⟩
  · filter_upwards [hv.2.2.1 n hn] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

private theorem filling_supported {b : Radius} {p : Body.Calibration b} {C m τ : ℝ}
    (hw : Windows s C) (hm : threshold s < m) {v : x.H.E}
    (hv : BodyPlacement.Filling x p m τ C v) :
    BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ hardMomenta c s) := by
  have hm1 : 1 ≤ m :=
    (Real.one_le_rpow (radius_one_le s) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le
  have ha := nearestScale_one_le hm1
  intro n
  filter_upwards [hv.2.2 n] with k hk σ hne j
  change ¬ r s.1 ^ (54 / 100 : ℝ) < frequency c (k j)
  apply not_lt_of_ge
  rcases (hk σ hne).1 j with hf | hf
  · have hle := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
    exact hf.2.trans (hle.trans (by linarith only [hw.scalarFloor]))
  · exact (markerBand_le_two ha hf.1).trans hw.scalarFloor.le

private theorem partner_supported {C e m τ : ℝ} (hw : Windows s C) {v : x.H.E}
    (hv : BodyPlacement.Partner x s e m τ C v) :
    BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ hardMomenta c s) := by
  intro n
  filter_upwards [hv.2.2.2 n] with k hk σ hne j
  change ¬ r s.1 ^ (54 / 100 : ℝ) < frequency c (k j)
  apply not_lt_of_ge
  exact ((hk σ hne).2.1 j).2.2.trans
    ((mul_rpow_le hw).trans (Real.rpow_le_rpow_of_exponent_le (radius_one_le s) (by norm_num)))

private theorem travel_supported {C : ℝ} (hw : Windows s C) {v : x.H.E}
    (hv : BodyPlacement.HighTravel x s C v) :
    BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ hardMomenta c s) := by
  intro n
  filter_upwards [hv n] with k hk σ hne j
  change ¬ r s.1 ^ (54 / 100 : ℝ) < frequency c (k j)
  apply not_lt_of_ge
  exact ((hk σ hne).2.2 j).trans
    ((mul_rpow_le hw).trans (Real.rpow_le_rpow_of_exponent_le (radius_one_le s) (by norm_num)))

private theorem low_supported {v : x.H.E} (hv : BodyPlacement.LowRest x s v) :
    BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ hardMomenta c s) := by
  intro n
  filter_upwards [hv n] with k hk σ hne j
  change ¬ r s.1 ^ (54 / 100 : ℝ) < frequency c (k j)
  apply not_lt_of_ge
  exact ((hk σ hne).2.2.2 j).trans
    (Real.rpow_le_rpow_of_exponent_le (radius_one_le s) (by norm_num))

private def energyOccupation (c : Constants) : ShellObservable (ℕ × ℝ) where
  value n k := (n, Body.energy c k)
  measurable _ := measurable_const.prodMk (Finset.univ.measurable_sum fun j _ =>
    ((continuous_const.mul continuous_norm).measurable.comp (measurable_pi_apply j)))
  perm n σ k := congrArg (fun E => (n,E)) (Equiv.sum_comp σ (fun j => frequency c (k j)))

/-- Radius of the physical hard-shell energy interval at an original level. -/
def hardWidth (s : QG.ScalarModel.BH.IdleLaw.Setting) (C τ : ℝ) (m : ℕ) : ℝ :=
  C * (mass s m) ^ (-1 + τ)

private def hardEvent (s : QG.ScalarModel.BH.IdleLaw.Setting) (C τ : ℝ) (m : ℕ) : Set (ℕ × ℝ) :=
  {8} ×ˢ {e | |e - mass s m| ≤ hardWidth s C τ m}

private theorem measurable_hardEvent (s : QG.ScalarModel.BH.IdleLaw.Setting) (C τ : ℝ) (m : ℕ) :
    MeasurableSet (hardEvent s C τ m) :=
  (measurableSet_singleton _).prod
    (measurableSet_le (measurable_id.sub_const _).abs measurable_const)

private def hardCut (x : Realized c) (s : QG.ScalarModel.BH.IdleLaw.Setting) (C τ : ℝ) (m : ℕ) :
    Op x.H :=
  ((energyOccupation c).spectral (sectors x)).P (hardEvent s C τ m)

private theorem hardCut_fixed {C τ : ℝ} {m : ℕ} {v : x.H.E}
    (hv : BodyPlacement.Supported x v (fun n k _ => (n,Body.energy c k) ∈ hardEvent s C τ m)) :
    hardCut x s C τ m v = v := by
  apply (sectors x).ext
  intro n
  filter_upwards [hv n, (energyOccupation c).spectral_event (sectors x) _
    (measurable_hardEvent s C τ m) n v] with k hk hcut
  change x.F.wave n (hardCut x s C τ m v) k = x.F.wave n v k
  rw [show x.F.wave n (hardCut x s C τ m v) k =
    if (n, Body.energy c k) ∈ hardEvent s C τ m then x.F.wave n v k else 0 from hcut]
  by_cases h : (n, Body.energy c k) ∈ hardEvent s C τ m
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    funext σ
    exact (not_ne_iff.mp fun hn => h (hk σ hn)).symm

private theorem hardCut_zero {C τ : ℝ} {m : ℕ} {v : x.H.E}
    (hv : BodyPlacement.Supported x v (fun n k _ => (n,Body.energy c k) ∉ hardEvent s C τ m)) :
    hardCut x s C τ m v = 0 := by
  apply (sectors x).ext
  intro n
  filter_upwards [hv n, (energyOccupation c).spectral_event (sectors x) _
    (measurable_hardEvent s C τ m) n v, QG.Scalar.Fields.wave_zero (sectors x) n]
    with k hk hc hz
  change x.F.wave n (hardCut x s C τ m v) k = x.F.wave n 0 k
  rw [show x.F.wave n (hardCut x s C τ m v) k =
    if (n, Body.energy c k) ∈ hardEvent s C τ m then x.F.wave n v k else 0 from hc,
    show x.F.wave n 0 k = 0 from hz]
  by_cases h : (n, Body.energy c k) ∈ hardEvent s C τ m
  · rw [ite_eq_left h]
    funext σ
    exact not_ne_iff.mp fun hn => hk σ hn h
  · exact ite_eq_right h

private theorem hardCut_vacuum {C τ : ℝ} {m : ℕ} :
    hardCut x s C τ m x.o = 0 := by
  apply hardCut_zero
  have ho : x.o = x.F.o := x.Q.vacuum
  rw [ho]
  intro n
  by_cases hn : n = 0
  · exact ae_of_all _ fun _ _ _ h => by simpa [hardEvent, hn] using h.1
  · filter_upwards [vacuum_positive x.F hn] with k hk σ h
    exact (h (congrFun hk σ)).elim

private theorem hardEvent_disjoint {C τ : ℝ} {m m' : ℕ}
    (h : hardWidth s C τ m + hardWidth s C τ m' < |mass s m - mass s m'|) :
    Disjoint (hardEvent s C τ m) (hardEvent s C τ m') := by
  refine Set.disjoint_left.mpr fun e hm hm' => ?_
  have he : |mass s m - mass s m'| ≤
      |e.2 - mass s m| + |e.2 - mass s m'| := by
    have heq : mass s m - mass s m' = (-(e.2 - mass s m)) + (e.2 - mass s m') := by ring
    rw [heq]
    simpa only [abs_neg] using abs_add_le (-(e.2 - mass s m)) (e.2 - mass s m')
  exact (h.trans_le (he.trans (add_le_add hm.2 hm'.2))).false

private theorem vacuum_coherent {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec f,x.o⟫_ℂ = 1 := by
  rw [show x.o = x.F.o from x.Q.vacuum, inner_empty x.F _ _ (fun _ => vacuum_positive x.F),
    vacuum_empty]
  have he := x.F.exponential f hf 0
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at he
  rw [he]
  simp [exponentialSector]

end HardShell


section Resident

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}
variable (G : Feed p P)

private def hardSplit : Iso x.H x.H :=
  splitLift x.F G.divide (frequencyProjection (measurable_hardMomenta c s))

private def residentHardCut (m : ℕ) : Op x.H :=
  let E := (hardSplit G).toContinuousLinearMap
  E.adjoint.comp ((G.divide.left.pull (hardCut x s G.bodies.C G.bodies.τ m)).comp E)

private theorem residentHardCut_adjoint (m : ℕ) :
    (residentHardCut G m).adjoint = residentHardCut G m := by
  unfold residentHardCut
  dsimp only
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← pullAdjoint,
    show (hardCut x s G.bodies.C G.bodies.τ m).adjoint = _ from
      (((energyOccupation c).spectral (sectors x)).symm _
        (measurable_hardEvent s G.bodies.C G.bodies.τ m)).adjoint_eq,
    ContinuousLinearMap.comp_assoc]
  rfl

private theorem residentHardCut_pair {m : ℕ} {v u w : x.H.E}
    (h : hardSplit G v = G.divide.pair u w) :
    residentHardCut G m v = (hardSplit G).toContinuousLinearMap.adjoint
      (G.divide.pair (hardCut x s G.bodies.C G.bodies.τ m u) w) := by
  change (hardSplit G).toContinuousLinearMap.adjoint
    (G.divide.left.pull (hardCut x s G.bodies.C G.bodies.τ m) (hardSplit G v)) = _
  rw [h, G.divide.first]

private theorem split_low {v : x.H.E}
    (hv : BodyPlacement.Supported x v (fun _ k _ => ∀ j, k j ∉ hardMomenta c s)) :
    ∃ w, hardSplit G v = G.divide.pair x.o w := by
  apply split_eq_pair_of_probes (measurable_hardMomenta c s) G.divide
    (u := x.o) (fun hz => by simpa [hz] using (vacuum_coherent (x := x) zero_amplitude))
    (fun g => ⟪x.F.expVec g,v⟫_ℂ)
  intro f g hf hg
  rw [complement_coherent (measurable_hardMomenta c s) hv hf hg, vacuum_coherent hf, one_mul]

private theorem split_high (hw : Windows s G.bodies.C) (a : Fin 2) {m : ℕ}
    (j : Fin (dimension P.d m)) (hm : 0 < m) (hh : threshold s < mass s m)
    (l : P.partnerFrame.Index) (X : Space3) (v : x.H.E) :
    ∃ w, hardSplit G (restore x 0 X (G.stored (.resident a m j.val) l v)) =
      G.divide.pair (restore x 0 X (G.bodies.large m hm hh).hard) w := by
  let L := G.bodies.large m hm hh
  let z := Slot.resident a m j.val
  let t := G.permitted z v
  let g := G.partner.partner m l
  let U := G.stored z l v
  have hprod (f : Amp) (hf : Amplitude f) :
      ⟪x.F.expVec f,U⟫_ℂ =
        ⟪x.F.expVec f,L.filling j⟫_ℂ * ⟪x.F.expVec f,L.hard⟫_ℂ *
          ⟪x.F.expVec f,g⟫_ℂ * ⟪x.F.expVec f,t⟫_ℂ := by
    rw [(G.high a m j hm hh).2 l |>.2 v f hf, G.partner.product m hm hh j l f hf]
  have ht : BodyPlacement.HighTravel x s G.bodies.C t := by
    have h := G.cuts z v
    change (if threshold s < mass s m then _ else _) at h
    simpa only [ite_eq_left hh] using h
  have hHard := hard_supported hw hh L.phased
  have hnon : restore x 0 X L.hard ≠ 0 := by
    intro hz
    have hi := restore_inverse X L.hard
    rw [hz, map_zero] at hi
    have hn := L.phased.2.1
    rw [← hi, norm_zero] at hn
    exact zero_ne_one hn
  apply split_eq_pair_of_probes (measurable_hardMomenta c s) G.divide hnon
    (fun d => ⟪x.F.expVec d,restore x 0 X (L.filling j)⟫_ℂ *
      ⟪x.F.expVec d,restore x 0 X g⟫_ℂ * ⟪x.F.expVec d,restore x 0 X t⟫_ℂ)
  intro f d hf hd
  let hA := measurable_hardMomenta c s
  let amp := (frequencyProjection hA).merge f d
  have ha := (frequencyProjection hA).valid_merge hf hd
  change ⟪x.F.expVec amp, restore x 0 X U⟫_ℂ = _
  rw [restore_probe, restore_expVec (-X) ha, hprod _ (space_valid _ ha),
    ← restore_expVec (-X) ha, ← restore_probe X, ← restore_probe X,
    ← restore_probe X, ← restore_probe X]
  rw [indicator_coherent hA
      (restore_supported X (fun n => (hHard n).mono fun _ hk σ h => (hk σ h).2.2)) hf hd,
    complement_coherent hA (restore_supported X (filling_supported hw hh (L.filled j))) hf hd,
    complement_coherent hA (restore_supported X (partner_supported hw (G.partner.stored m hm hh l))) hf hd,
    complement_coherent hA (restore_supported X (travel_supported hw ht)) hf hd]
  ring

private theorem residentHardCut_high_place (hw : Windows s G.bodies.C)
    (a : Fin 2) {m m' : ℕ} (j : Fin (dimension P.d m')) (hm' : 0 < m')
    (hh : threshold s < mass s m')
    (l : P.partnerFrame.Index) (X : Space3) (v : x.H.E)
    (hcut : ∀ u, BodyPlacement.Supported x u
        (fun n k _ => (n, Body.energy c k) ∈ hardEvent s G.bodies.C G.bodies.τ m') →
      hardCut x s G.bodies.C G.bodies.τ m u = if m = m' then u else 0) :
    let u := restore x 0 X (G.stored (.resident a m' j.val) l v)
    residentHardCut G m u = if m = m' then u else 0 := by
  let u := restore x 0 X (G.stored (.resident a m' j.val) l v)
  let H := restore x 0 X (G.bodies.large m' hm' hh).hard
  obtain ⟨w, hw'⟩ := split_high G hw a j hm' hh l X v
  have hs : BodyPlacement.Supported x H
      (fun n k _ => (n, Body.energy c k) ∈ hardEvent s G.bodies.C G.bodies.τ m') := by
    apply restore_supported
    intro n
    filter_upwards [hard_supported hw hh (G.bodies.large m' hm' hh).phased n] with k hk σ hz
    exact ⟨(hk σ hz).1, (hk σ hz).2.1⟩
  change residentHardCut G m u = _
  rw [residentHardCut_pair G hw', hcut H hs]
  split_ifs
  · rw [← hw']
    exact mergeLift_splitLift x.F G.divide _ u
  · have hzero : G.divide.pair 0 w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), G.divide.inner]
      simp
    rw [hzero, map_zero]

private theorem high_level_pos {m : ℕ} (h : threshold s < mass s m) : 0 < m := by
  by_contra! hm
  have h0 := Nat.eq_zero_of_le_zero hm
  subst m
  simp only [QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold] at h
  exact (not_lt_of_ge (Real.rpow_nonneg (radius_pos s).le _)) h

private theorem residentHardCut_high_field (hw : Windows s G.bodies.C) (a : Fin 2)
    {m m' k : ℕ} (hh : threshold s < mass s m')
    (hcut : ∀ u, BodyPlacement.Supported x u
        (fun n k _ => (n, Body.energy c k) ∈ hardEvent s G.bodies.C G.bodies.τ m') →
      hardCut x s G.bodies.C G.bodies.τ m u = if m = m' then u else 0)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    let u := fieldContinued G v g e (.resident a m' k) q
    residentHardCut G m u = if m = m' then u else 0 := by
  let z := Slot.resident a m' k
  let t := QG.Canonical.BH.IdleLaw.travelling G v g e z
  by_cases hk : k < dimension P.d m'
  · let j : Fin (dimension P.d m') := ⟨k,hk⟩
    dsimp only [QG.Canonical.BH.IdleLaw.fieldContinued]
    rw [map_sum, map_sum]
    by_cases hm : m = m'
    · rw [ite_eq_left hm]
      apply Finset.sum_congr rfl
      intro l _
      cases l with
      | none => simp [Feed.place, PartnerWalk.legal, not_le_of_gt hh, Slot.amount]
      | some l =>
        simpa [Feed.place, PartnerWalk.legal, Slot.amount, hh, hm, j, t, z] using
          residentHardCut_high_place G hw a j (high_level_pos hh) hh l q.2 (t (some l) q) hcut
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro l _
      cases l with
      | none => simp [Feed.place, PartnerWalk.legal, not_le_of_gt hh, Slot.amount]
      | some l =>
        simpa [Feed.place, PartnerWalk.legal, Slot.amount, hh, hm, j, t, z] using
          residentHardCut_high_place G hw a j (high_level_pos hh) hh l q.2 (t (some l) q) hcut
  · have hz : fieldContinued G v g e z q = 0 := by
      unfold QG.Canonical.BH.IdleLaw.fieldContinued
      simp only [z, travelling_eq_zero_of_label G v g e a m' k hk, map_zero, Finset.sum_const_zero]
    change residentHardCut G m (fieldContinued G v g e z q) = _
    rw [hz, map_zero, ite_self]

private theorem residentHardCut_low_field (m : ℕ) (a : Fin 2) {m' k : ℕ}
    (hl : mass s m' ≤ threshold s) (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    residentHardCut G m (fieldContinued G v g e (.resident a m' k) q) = 0 := by
  let z := Slot.resident a m' k
  let u := QG.Canonical.BH.IdleLaw.travelling G v g e z none q
  have he : fieldContinued G v g e z q = restore x 0 q.2 (G.pack z u) := by
    unfold QG.Canonical.BH.IdleLaw.fieldContinued
    congr 1
    rw [Fintype.sum_option]
    simp [Feed.place, PartnerWalk.legal, z, u, Slot.amount, hl, not_lt_of_ge hl]
  have hlow : BodyPlacement.LowRest x s (G.pack z u) := by
    have h := G.cuts z u
    change (if threshold s < mass s m' then _ else _) at h
    simpa only [ite_eq_right (not_lt_of_ge hl)] using h
  rw [show Slot.resident a m' k = z from rfl, he]
  obtain ⟨w, hw⟩ := split_low G (restore_supported q.2 (low_supported hlow))
  rw [residentHardCut_pair G hw, hardCut_vacuum]
  have hz : G.divide.pair 0 w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), G.divide.inner]
    simp
  rw [hz, map_zero]

/-- The exact original high and low coefficient fibres are orthogonal for
all incident columns. This uses the same frequency split at every recoil. -/
theorem high_low_inner (hw : Windows s G.bodies.C) (a : Fin 2) {m m' k k' : ℕ}
    (hh : threshold s < mass s m) (hl : mass s m' ≤ threshold s)
    {u v : x.H.E} {U V : Coefficients P}
    (hU : CoefficientIdentity G u (.resident a m k) U)
    (hV : CoefficientIdentity G v (.resident a m' k') V) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪U q,V q⟫_ℂ = 0 := by
  apply coefficient_inner_of_field_cut G (residentHardCut G m)
    (residentHardCut_adjoint G m) hU hV
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      simpa using residentHardCut_high_field G hw a (m := m) (k := k) hh
        (fun _ h => by simpa using hardCut_fixed h) u g e q
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => residentHardCut_low_field G m a hl v g e q

/-- Distinct high levels with disjoint hard-shell energy intervals have
orthogonal original coefficient fibres for all incident columns. -/
theorem high_high_inner (hw : Windows s G.bodies.C) (a : Fin 2) {m m' k k' : ℕ}
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    (hgap : hardWidth s G.bodies.C G.bodies.τ m + hardWidth s G.bodies.C G.bodies.τ m' <
      |mass s m - mass s m'|)
    {u v : x.H.E} {U V : Coefficients P}
    (hU : CoefficientIdentity G u (.resident a m k) U)
    (hV : CoefficientIdentity G v (.resident a m' k') V) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪U q,V q⟫_ℂ = 0 := by
  have hdisj := hardEvent_disjoint hgap
  have hne : m ≠ m' := by
    intro he
    subst m'
    have hnon : 0 ≤ hardWidth s G.bodies.C G.bodies.τ m :=
      mul_nonneg (by linarith only [G.bodies.range.1])
        (Real.rpow_nonneg ((Real.rpow_nonneg (radius_pos s).le _).trans hh.le) _)
    rw [sub_self, abs_zero] at hgap
    linarith
  apply coefficient_inner_of_field_cut G (residentHardCut G m)
    (residentHardCut_adjoint G m) hU hV
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      simpa using residentHardCut_high_field G hw a (m := m) (k := k) hh
        (fun _ h => by simpa using hardCut_fixed h) u g e q
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      simpa only [ite_eq_right hne] using residentHardCut_high_field G hw a (m := m) (k := k') hh'
        (fun _ h => by
          rw [ite_eq_right hne]
          exact hardCut_zero (fun n => (h n).mono fun _ hk σ hn hm =>
            Set.disjoint_left.mp hdisj hm (hk σ hn))) v g e q

private theorem residentField_zero (a : Fin 2) {m k : ℕ}
    (h : ¬ (0 < m ∧ k < dimension P.d m)) (v : x.H.E)
    (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    fieldContinued G v g e (.resident a m k) q = 0 := by
  have hpair (u : x.H.E) : P.join.joint.pair u 0 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), P.join.joint.inner]
    simp
  simp [QG.Canonical.BH.IdleLaw.fieldContinued, QG.Canonical.BH.IdleLaw.travelling,
    QG.Canonical.BH.IdleLaw.moving, h, hpair]

/-- Omitted labels, including the zero level, give the zero coefficient
on the original incident continuation. -/
theorem coefficient_zero_of_invalid_resident (a : Fin 2) {m k : ℕ}
    (h : ¬ (0 < m ∧ k < dimension P.d m)) {v : x.H.E} {V : Coefficients P}
    (hV : CoefficientIdentity G v (.resident a m k) V) : V = 0 := by
  apply Lp.ext
  filter_upwards [coefficient_fixed G (0 : Op x.H) hV
    (ae_of_all _ fun g e => ae_of_all _ fun q => by rw [residentField_zero G a h v g e q, map_zero]),
    Lp.coeFn_zero x.H.E 2 (polygonMeasure P.frame.μ)] with q hq hz
  exact hq.symm.trans hz.symm

private theorem split_high_body {cutoff : ℝ} (hd : G.bodies.C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m))
    (hh : threshold s < mass s m)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m) G.bodies.C, cutoff < h)
    (l : P.partnerFrame.Index) (X : Space3) (v : x.H.E) :
    let W := {k : Space3 | cutoff < frequency c k}
    let hW : MeasurableSet W := measurableSet_lt measurable_const
      (continuous_const.mul continuous_norm).measurable
    ∃ w, splitLift x.F G.divide (frequencyProjection hW)
      (restore x 0 X (G.stored (.resident a m j.val) l v)) =
        G.divide.pair (restore x 0 X (G.partner.axis m j l)) w := by
  let z := Slot.resident a m j.val
  let A := G.partner.axis m j l
  let U := G.stored z l v
  let t := G.permitted z v
  let W := {k : Space3 | cutoff < frequency c k}
  let hW : MeasurableSet W := measurableSet_lt measurable_const
    (continuous_const.mul continuous_norm).measurable
  have hm := high_level_pos hh
  have hbody : BodyPlacement.Supported x A (fun _ k _ => ∀ i, k i ∈ W) := by
    intro n
    filter_upwards [G.partner.whole m hm hh j l n] with k hk σ hne i
    apply hband
    rw [BodyPlacement.occupiedBands, ite_eq_left hh]
    rcases (hk σ hne).1 i with h | ⟨_, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have htravel : BodyPlacement.Supported x t (fun _ k _ => ∀ i, k i ∉ W) := by
    have h := G.cuts z v
    change (if threshold s < mass s m then _ else _) at h
    rw [ite_eq_left hh] at h
    intro n
    filter_upwards [h n] with k hk σ hne i
    exact not_lt_of_ge (((hk σ hne).2.2 i).trans hd)
  have hnon : restore x 0 X A ≠ 0 := by
    intro hz
    have hi := restore_inverse X A
    rw [hz, map_zero] at hi
    have hn := G.partner.basis m hm hh m hm hh j j l l
    change ⟪A,A⟫_ℂ = _ at hn
    rw [← hi, inner_zero_left] at hn
    simp at hn
  apply split_eq_pair_of_probes hW G.divide hnon
    (fun g => ⟪x.F.expVec g,restore x 0 X t⟫_ℂ)
  intro f g hf hg
  let amp := (frequencyProjection hW).merge f g
  have ha := (frequencyProjection hW).valid_merge hf hg
  change ⟪x.F.expVec amp, restore x 0 X U⟫_ℂ = _
  rw [restore_probe, restore_expVec (-X) ha,
    (G.high a m j hm hh).2 l |>.2 v _ (space_valid _ ha),
    ← restore_expVec (-X) ha, ← restore_probe X, ← restore_probe X,
    indicator_coherent hW (restore_supported X hbody) hf hg,
    complement_coherent hW (restore_supported X htravel) hf hg]

private def bodyReadCut (cutoff : ℝ) (A : Op x.H) : Op x.H :=
  let hW : MeasurableSet {k : Space3 | cutoff < frequency c k} :=
    measurableSet_lt measurable_const (continuous_const.mul continuous_norm).measurable
  let E := (splitLift x.F G.divide (frequencyProjection hW)).toContinuousLinearMap
  E.adjoint.comp ((G.divide.left.pull A).comp E)

private theorem bodyReadCut_adjoint (cutoff : ℝ) (A : Op x.H) (hA : A.adjoint = A) :
    (bodyReadCut G cutoff A).adjoint = bodyReadCut G cutoff A := by
  unfold bodyReadCut
  dsimp only
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ← pullAdjoint, hA, ContinuousLinearMap.comp_assoc]

private theorem bodyReadCut_field {cutoff : ℝ} (A : Op x.H) (μ : ℂ)
    (hd : G.bodies.C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m)) (hh : threshold s < mass s m)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m) G.bodies.C, cutoff < h)
    (hA : ∀ l (X : Space3), A (restore x 0 X (G.partner.axis m j l)) =
      μ • restore x 0 X (G.partner.axis m j l))
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    let u := fieldContinued G v g e (.resident a m j.val) q
    bodyReadCut G cutoff A u = μ • u := by
  dsimp only [QG.Canonical.BH.IdleLaw.fieldContinued]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases l with
  | none => simp [Feed.place, PartnerWalk.legal, Slot.amount, not_le_of_gt hh]
  | some l =>
    let v' := QG.Canonical.BH.IdleLaw.travelling G v g e (.resident a m j.val) (some l) q
    let w := restore x 0 q.2 (G.stored (.resident a m j.val) l v')
    have he : G.place (.resident a m j.val) (some l) = G.stored (.resident a m j.val) l := by
      simp [Feed.place, PartnerWalk.legal, Slot.amount, hh]
    rw [he]
    change bodyReadCut G cutoff A w = μ • w
    let hW : MeasurableSet {k : Space3 | cutoff < frequency c k} :=
      measurableSet_lt measurable_const (continuous_const.mul continuous_norm).measurable
    let E := splitLift x.F G.divide (frequencyProjection hW)
    obtain ⟨t, ht⟩ := split_high_body G hd a j hh hband l q.2 v'
    change E w = _ at ht
    change E.toContinuousLinearMap.adjoint (G.divide.left.pull A (E w)) = _
    rw [ht, G.divide.first, hA]
    change E.toContinuousLinearMap.adjoint
      ((pairWith G.divide t) (μ • restore x 0 q.2 (G.partner.axis m j l))) = _
    rw [map_smul, map_smul]
    change μ • E.toContinuousLinearMap.adjoint
      (G.divide.pair (restore x 0 q.2 (G.partner.axis m j l)) t) = _
    rw [← ht]
    exact congrArg (μ • ·) (mergeLift_splitLift x.F G.divide _ w)

/-- When the common frequency cut isolates the whole high body, its
cross-translation body-frame Gram suffices before recoil Fourier. This
works at one level for different labels as well as across high levels. -/
theorem high_high_inner_of_body (a : Fin 2) {m m' : ℕ}
    (j : Fin (dimension P.d m)) (j' : Fin (dimension P.d m'))
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    {cutoff : ℝ} (hd : G.bodies.C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m) G.bodies.C, cutoff < h)
    (hband' : ∀ h ∈ BodyPlacement.occupiedBands s (mass s m') G.bodies.C, cutoff < h)
    (hBody : ∀ (l l' : P.partnerFrame.Index) (X X' : Space3),
      ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0)
    {u v : x.H.E} {U V : Coefficients P}
    (hU : CoefficientIdentity G u (.resident a m j.val) U)
    (hV : CoefficientIdentity G v (.resident a m' j'.val) V) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪U q,V q⟫_ℂ = 0 := by
  let W : Set x.H.E := {v | ∃ (l : P.partnerFrame.Index) (X : Space3),
    v = restore x 0 X (G.partner.axis m' j' l)}
  let R := (Submodule.span ℂ W)ᗮ
  let : CompleteSpace R := (Submodule.span ℂ W).isClosed_orthogonal.completeSpace_coe
  let A := R.starProjection
  have hA : A.adjoint = A := R.starProjection_isSymmetric.clm_adjoint_eq
  have hfix (l : P.partnerFrame.Index) (X : Space3) :
      A (restore x 0 X (G.partner.axis m j l)) = restore x 0 X (G.partner.axis m j l) := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : Submodule.span ℂ W ≤ (innerSL ℂ (restore x 0 X (G.partner.axis m j l))).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l', X', rfl⟩
      exact hBody l l' X X'
    exact fun v hv => hs hv
  have hzero (l' : P.partnerFrame.Index) (X' : Space3) :
      A (restore x 0 X' (G.partner.axis m' j' l')) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff R).mpr
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    exact (Submodule.mem_orthogonal' _ _).mp hv _
      (Submodule.subset_span ⟨l',X',rfl⟩)
  apply coefficient_inner_of_field_cut G (bodyReadCut G cutoff A)
    (bodyReadCut_adjoint G cutoff A hA) hU hV
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      simpa only [one_smul] using bodyReadCut_field G A 1 hd a j hh hband
        (fun l X => (hfix l X).trans (one_smul ℂ _).symm) u g e q
  · exact ae_of_all _ fun g e => ae_of_all _ fun q => by
      simpa only [zero_smul] using bodyReadCut_field G A 0 hd a j' hh' hband'
        (fun l X => (hzero l X).trans (zero_smul ℂ _).symm) v g e q

/-- The finer filling price separates two high bodies at a common fourth
power when the physical energy intervals for that common filling band
are disjoint. The conclusion allows independent spatial translations. -/
theorem high_body_inner_of_filling_gap {m m' : ℕ}
    (j : Fin (dimension P.d m)) (j' : Fin (dimension P.d m'))
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    (hscale : BodyPlacement.nearestScale (mass s m) = BodyPlacement.nearestScale (mass s m'))
    (hgap :
      let a := BodyPlacement.nearestScale (mass s m)
      |(mass s m / Body.kappa p true) ^ (8 / 3 : ℝ) / a -
        (mass s m' / Body.kappa p true) ^ (8 / 3 : ℝ) / a| >
      G.bodies.C * (mass s m) ^ (-1 + 2 * G.bodies.τ) +
        G.bodies.C * (mass s m') ^ (-1 + 2 * G.bodies.τ))
    (l l' : P.partnerFrame.Index) (X X' : Space3) :
    ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0 := by
  let a := BodyPlacement.nearestScale (mass s m)
  let cen (m : ℕ) := (mass s m / Body.kappa p true) ^ (8 / 3 : ℝ) / a
  let E (n : ℕ) (k : Shell n) := Body.bandSum c k (Body.filling a)
  have supp {m : ℕ} (hm : threshold s < mass s m)
      (hs : BodyPlacement.nearestScale (mass s m) = a)
      (j : Fin (dimension P.d m)) (l : P.partnerFrame.Index) (X : Space3) :
      BodyPlacement.Supported x (restore x 0 X (G.partner.axis m j l))
        (fun n k _ => |E n k - cen m| ≤ G.bodies.C * (mass s m) ^ (-1 + 2 * G.bodies.τ)) := by
    apply restore_supported
    intro n
    filter_upwards [G.partner.support m (high_level_pos hm) hm j l n] with k hk σ hne
    have h₁ := (hk σ hne).1
    have h₂ := h₁.2.2.2.2
    change ‖Body.momentum c k‖ +
      |Body.bandSum c k (Body.filling (BodyPlacement.nearestScale (mass s m))) -
        (mass s m / Body.kappa p true) ^ (8 / 3 : ℝ) /
          BodyPlacement.nearestScale (mass s m)| ≤ _ at h₂
    dsimp only [E, cen]
    rw [hs] at h₂
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h₂
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [supp hh rfl j l X n, supp hh' hscale.symm j' l' X' n] with k hk hk' σ
  by_cases h : x.F.wave n (restore x 0 X (G.partner.axis m j l)) k σ = 0
  · exact Or.inl h
  · refine Or.inr (not_ne_iff.mp fun h' => ?_)
    have hle : |cen m - cen m'| ≤ |E n k - cen m| + |E n k - cen m'| := by
      have he : cen m - cen m' = -(E n k - cen m) + (E n k - cen m') := by ring
      rw [he]
      simpa only [abs_neg] using abs_add_le (-(E n k - cen m)) (E n k - cen m')
    exact (hgap.trans_le (hle.trans (add_le_add (hk σ h) (hk' σ h')))).false

end Resident


section Mesh

/-- Distinct original indices differ by at least one mesh spacing. -/
theorem spacing_le_level_gap {m m' : ℕ} (hspacing : 0 ≤ spacing s) (hne : m ≠ m') :
    spacing s ≤ |mass s m - mass s m'| := by
  simp only [QG.ScalarModel.BH.IdleLaw.mass, ← sub_mul, abs_mul, abs_of_nonneg hspacing]
  have hunit : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (m : ℝ) + 1 ≤ m' := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (m' : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit hspacing

/-- The stated hard tolerance can already be at least one mesh spacing
inside the high dyad. The hard estimate alone gives no adjacent-level gap. -/
theorem spacing_le_hardWidth {C τ : ℝ} {m : ℕ}
    (hC : 1 ≤ C) (hτ : 0 ≤ τ) (hm : 1 ≤ mass s m)
    (hupper : mass s m ≤ 2 * s.2.1) (hlog : 4 * Real.pi ≤ length₂ s) :
    spacing s ≤ hardWidth s C τ m := by
  have ht : 0 < s.2.1 := by linarith
  have hm0 : 0 < mass s m := zero_lt_one.trans_le hm
  have hlog0 : 0 < length₂ s := (mul_pos (by norm_num) Real.pi_pos).trans_le hlog
  have hsp : spacing s ≤ 1 / (2 * s.2.1) := by
    unfold spacing
    apply (div_le_div_iff₀ (mul_pos ht hlog0) (mul_pos (by norm_num) ht)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog ht.le]
  have hinv : 1 / (2 * s.2.1) ≤ 1 / mass s m :=
    one_div_le_one_div_of_le hm0 hupper
  have hpow : 1 / mass s m ≤ (mass s m) ^ (-1 + τ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  exact hsp.trans (hinv.trans (hpow.trans (le_mul_of_one_le_left
    (Real.rpow_nonneg hm0.le _) hC)))

end Mesh

section Opening

set_option maxHeartbeats 800000

open PhysicalPackedCoefficientSynthesis (JointContinuation jointContinuation keyShape recoilKey)
open PhysicalOrderedCoefficientMap (orderedCoefficientMap orderedCoefficientMap_identity
  orderedCoefficientMap_signedSupport)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
  (E : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "O" => PhysicalStationaryOpening.opening D q l E
local notation "setting" => l.val.val


/-- The live radial and shape factors coincide across the entire arm. -/
theorem resident_keyShape_eq (a : Fin 2) (m m' k k' : ℕ)
    (e : PartnerFrame.Signs) (j : Fin (O).packed.n) (ζ : ℝ) (y : Shape41) :
    keyShape O (.resident a m k) e j ζ y = keyShape O (.resident a m' k') e j ζ y :=
  rfl

private def originalContinuation (G : Feed p O) (z : Slot) (v : x.H.E) : JointContinuation G v z :=
  jointContinuation G v z (fun e =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp D q l E G v e z)

private def residentKey (G : Feed p O) (z : Slot) (v : x.H.E) (d : Bool) (j : Fin (O).packed.n)
    (y : PhysicalPolygonRead.Base) : x.H.E :=
  let e := (O).polygonChart.signs y.2.2.2
  recoilKey O ((originalContinuation D q l E G z v).transform (e.1,d)) j (y.1,y.2.1)

private def residentWeight (a : Fin 2) (d : Bool) (j : Fin (O).packed.n)
    (y : PhysicalPolygonRead.Base) : ℂ :=
  let e := (O).polygonChart.signs y.2.2.2
  PartnerEntry.scalarFourier e d * keyShape O (.resident a 0 0) e j y.2.2.1 y.2.2.2

/-- The surviving body-frame pairing, on the original recoil and radial
keys and in the chart sign. Both inputs include the actual placement and
any low post-cut. The scalar weights are common to the arm. -/
def residentFibreInner (G : Feed p O) (a : Fin 2) (m m' k k' : ℕ) (u v : x.H.E)
    (y : PhysicalPolygonRead.Base) : ℂ :=
  ∑ d : Bool, ∑ j : Fin (O).packed.n, ∑ d' : Bool, ∑ j' : Fin (O).packed.n,
    conj (residentWeight D q l E a d j y) * residentWeight D q l E a d' j' y *
      ⟪residentKey D q l E G (.resident a m k) u d j y,
        residentKey D q l E G (.resident a m' k') v d' j' y⟫_ℂ

private theorem orderedCoefficientMap_eq_residentKey (G : Feed p O) (a : Fin 2) (m k : ℕ)
    (v : x.H.E) :
    ∀ᵐ y ∂polygonMeasure (O).frame.μ,
      orderedCoefficientMap D q l E G (.resident a m k) v y =
        ∑ d : Bool, ∑ j : Fin (O).packed.n,
          residentWeight D q l E a d j y • residentKey D q l E G (.resident a m k) v d j y := by
  filter_upwards [orderedCoefficientMap_signedSupport D q l E G (.resident a m k) v]
    with y hy
  rw [hy.1]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; rfl

/-- The weighted surviving fibre pairing is exactly the Hilbert inner
product of the two original synthesized rows. -/
theorem orderedCoefficientMap_residentInner (G : Feed p O) (a : Fin 2) (m m' k k' : ℕ) (u v : x.H.E) :
    ∀ᵐ y ∂polygonMeasure (O).frame.μ,
      ⟪orderedCoefficientMap D q l E G (.resident a m k) u y,
        orderedCoefficientMap D q l E G (.resident a m' k') v y⟫_ℂ =
        residentFibreInner D q l E G a m m' k k' u v y := by
  filter_upwards [orderedCoefficientMap_eq_residentKey D q l E G a m k u,
    orderedCoefficientMap_eq_residentKey D q l E G a m' k' v] with y hu hv
  rw [hu, hv, residentFibreInner]
  simp_rw [sum_inner]
  simp_rw [inner_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [inner_smul_left, inner_smul_right, mul_assoc]

/-- The independently masked Gram integrates the exact surviving body
pairing over the intersection of the two base-charge events. -/
theorem orderedCoefficientMap_masked_eq_fibreIntegral (G : Feed p O)
    (a : Fin 2) (m m' k k' : ℕ) (u v : x.H.E)
    {S T : Set Four} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    let U := orderedCoefficientMap D q l E G (.resident a m k) u
    let V := orderedCoefficientMap D q l E G (.resident a m' k') v
    ⟪rowMaskCLM hS U, rowMaskCLM hT V⟫_ℂ =
      ∫ y : PhysicalPolygonRead.Base,
        (if baseCharge y ∈ S ∩ T then residentFibreInner D q l E G a m m' k k' u v y else 0)
        ∂polygonMeasure (O).frame.μ := by
  dsimp only
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [orderedCoefficientMap_residentInner D q l E G a m m' k k' u v,
    rowMaskCLM_ae hS (orderedCoefficientMap D q l E G (.resident a m k) u),
    rowMaskCLM_ae hT (orderedCoefficientMap D q l E G (.resident a m' k') v)] with y hy hu hv
  rw [hu, hv]
  by_cases hs : baseCharge y ∈ S <;> by_cases ht : baseCharge y ∈ T <;>
    simp [rowMask, hs, ht, hy]

/-- A surviving fibre identity is needed only on the intersection of
the two independent charge events. This applies to distinct labels at
one level as well as to levels whose hard intervals cannot separate. -/
theorem orderedCoefficientMap_masked_of_fibre (G : Feed p O) (a : Fin 2) (m m' k k' : ℕ) (u v : x.H.E)
    {S T : Set Four} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hFibre : ∀ᵐ y ∂polygonMeasure (O).frame.μ,
      baseCharge y ∈ S → baseCharge y ∈ T → residentFibreInner D q l E G a m m' k k' u v y = 0) :
    ⟪rowMaskCLM hS (orderedCoefficientMap D q l E G (.resident a m k) u),
      rowMaskCLM hT (orderedCoefficientMap D q l E G (.resident a m' k') v)⟫_ℂ = 0 := by
  apply masked_inner_of_overlap (P := O) hS hT
  filter_upwards [hFibre, orderedCoefficientMap_residentInner D q l E G a m m' k k' u v]
    with y hy he hs ht
  exact he.trans (hy hs ht)

/-- The level pairs separated by the proved common hard-frequency split. -/
def HardSeparated (s : QG.ScalarModel.BH.IdleLaw.Setting) (C τ : ℝ) (m m' : ℕ) : Prop :=
  (threshold s < mass s m ∧ mass s m' ≤ threshold s) ∨
  (mass s m ≤ threshold s ∧ threshold s < mass s m') ∨
  (threshold s < mass s m ∧ threshold s < mass s m' ∧
    hardWidth s C τ m + hardWidth s C τ m' < |mass s m - mass s m'|)

/-- Distinct high/low levels and separated high levels give the independent
measurable-mask Gram on the original synthesized resident coefficients. -/
theorem orderedCoefficientMap_masked_of_hardSeparated (G : Feed p O) (hw : Windows setting G.bodies.C)
    (a : Fin 2) {m m' k k' : ℕ} (h : HardSeparated setting G.bodies.C G.bodies.τ m m')
    (u v : x.H.E) {S T : Set Four} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ⟪rowMaskCLM hS (orderedCoefficientMap D q l E G (.resident a m k) u),
      rowMaskCLM hT (orderedCoefficientMap D q l E G (.resident a m' k') v)⟫_ℂ = 0 := by
  have hu := orderedCoefficientMap_identity D q l E G (.resident a m k) u
  have hv := orderedCoefficientMap_identity D q l E G (.resident a m' k') v
  apply masked_inner_of_overlap (P := O) hS hT
  rcases h with ⟨hh, hl⟩ | ⟨hl, hh⟩ | ⟨hh, hh', hgap⟩
  · exact (high_low_inner G hw a hh hl hu hv).mono fun _ he _ _ => he
  · filter_upwards [high_low_inner G hw a hh hl hv hu] with y hy _ _
    rw [← inner_conj_symm, hy, map_zero]
  · exact (high_high_inner G hw a hh hh' hgap hu hv).mono fun _ he _ _ => he

/-- A pre-recoil high-body Gram yields the exact surviving fibre input
for the installed consumer. It suffices to supply one common frequency
cut separating all body legs of the pair from both travelling factors. -/
theorem orderedCoefficientMap_fibre_of_high_body (G : Feed p O) (a : Fin 2) {m m' : ℕ}
    (j : Fin (dimension (O).d m)) (j' : Fin (dimension (O).d m'))
    (hh : threshold setting < mass setting m) (hh' : threshold setting < mass setting m')
    {cutoff : ℝ} (hd : G.bodies.C * r setting.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (hband : ∀ h ∈ BodyPlacement.occupiedBands setting (mass setting m) G.bodies.C, cutoff < h)
    (hband' : ∀ h ∈ BodyPlacement.occupiedBands setting (mass setting m') G.bodies.C, cutoff < h)
    (hBody : ∀ (l l' : (O).partnerFrame.Index) (X X' : Space3),
      ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0)
    (u v : x.H.E) :
    ∀ᵐ y ∂polygonMeasure (O).frame.μ,
      residentFibreInner D q l E G a m m' j.val j'.val u v y = 0 := by
  have hu := orderedCoefficientMap_identity D q l E G (.resident a m j.val) u
  have hv := orderedCoefficientMap_identity D q l E G (.resident a m' j'.val) v
  filter_upwards [high_high_inner_of_body G a j j' hh hh' hd hband hband' hBody hu hv,
    orderedCoefficientMap_residentInner D q l E G a m m' j.val j'.val u v] with y hy hf
  exact hf.symm.trans hy

/-- Consume the original synthesized columns in the installed read. The
entrance identity identifies each installed column with its physical
incident. Pairs still sharing the hard test may use a separating residual
band or the exact surviving body-frame pairing on each mask overlap. -/
theorem sharedArmGram_of_synthesizedResidents (G : Feed p O) (hw : Windows setting G.bodies.C) (I : Insertion O)
    (incident : ∀ a m k, (I.space (.resident a m k)).E → x.H.E)
    (hRead : ∀ a m k u,
      I.read (.resident a m k) u = orderedCoefficientMap D q l E G (.resident a m k) (incident a m k u))
    (bands : Fin 2 → ℕ → ResidualBand)
    (hBands : ∀ a m k, PackedResidualSupport I (.resident a m k) (bands a m))
    (hFibre : ∀ (a : Fin 2) (m m' k k' : ℕ), m ≠ m' ∨ k ≠ k' →
      0 < m ∧ k < dimension (O).d m → 0 < m' ∧ k' < dimension (O).d m' →
      ¬ HardSeparated setting G.bodies.C G.bodies.τ m m' →
      (∀ n j, Disjoint (bands a m n j) (bands a m' n j)) ∨
        ∀ (S T : Set Four), MeasurableSet S → MeasurableSet T →
          ∀ (u : (I.space (.resident a m k)).E) (v : (I.space (.resident a m' k')).E),
          ∀ᵐ y ∂polygonMeasure (O).frame.μ, baseCharge y ∈ S → baseCharge y ∈ T →
            residentFibreInner D q l E G a m m' k k' (incident a m k u) (incident a m' k' v) y = 0) :
    SharedArmGram I := by
  apply PhysicalPolygonInstalledGram.sharedArmGram_of_residentBands I bands hBands
  intro a m m' k k' hne
  by_cases hm : 0 < m ∧ k < dimension (O).d m
  swap
  · refine Or.inr ?_
    intro S T hS hT u v
    rw [hRead a m k u, coefficient_zero_of_invalid_resident G a hm
      (orderedCoefficientMap_identity D q l E G (.resident a m k) (incident a m k u)),
      map_zero, inner_zero_left]
  by_cases hm' : 0 < m' ∧ k' < dimension (O).d m'
  swap
  · refine Or.inr ?_
    intro S T hS hT u v
    rw [hRead a m' k' v, coefficient_zero_of_invalid_resident G a hm'
      (orderedCoefficientMap_identity D q l E G (.resident a m' k') (incident a m' k' v)),
      map_zero, inner_zero_right]
  by_cases h : HardSeparated setting G.bodies.C G.bodies.τ m m'
  · refine Or.inr ?_
    intro S T hS hT u v
    rw [hRead a m k u, hRead a m' k' v]
    exact orderedCoefficientMap_masked_of_hardSeparated D q l E G hw a h
      (incident a m k u) (incident a m' k' v) hS hT
  · rcases hFibre a m m' k k' hne hm hm' h with hband | hf
    · exact Or.inl hband
    · refine Or.inr ?_
      intro S T hS hT u v
      rw [hRead a m k u, hRead a m' k' v]
      exact orderedCoefficientMap_masked_of_fibre D q l E G a m m' k k'
        (incident a m k u) (incident a m' k' v) hS hT (hf S T hS hT u v)

end Opening

end QG.Scalar.Microscopic.PhysicalOrderedSameArmGram
