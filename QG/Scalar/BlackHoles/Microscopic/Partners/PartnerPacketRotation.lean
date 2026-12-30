import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularAssembly
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Rotation covariance of the coherent read at the physical partner ports. -/

noncomputable section

open MeasureTheory Filter Matrix
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts QG.Boson
open scoped Classical BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {pairs : ℕ} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ}

private theorem transpose_frame {g : Mat3} (hg : spinFrame g) : spinFrame g.transpose :=
  ⟨by simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hg.1,
    (Matrix.det_transpose g).trans hg.2⟩

private abbrev pullback (g : Mat3) (hg : spinFrame g) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  partnerAngularSpatial g.transpose (transpose_frame hg).1

private theorem spatial_inverse (g : Mat3) (hg : spinFrame g) (A : Lorentz)
    (hA : A.L (1, 0) = (1, 0))
    (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i) (p : Space3) :
    (QG.Scalar.Binding.vacancyLorentzRotation A hA).val.symm p = pullback g hg p := by
  let e := (QG.Scalar.Binding.vacancyLorentzRotation A hA).val
  have hread (u : Space3) (i : Axis) : (e u) i = g.mulVec u i := by
    have he := congrArg (fun z : Four => z.2 i)
      (QG.Scalar.Binding.vacancyLorentzRotation_apply A hA (0,u))
    exact he.symm.trans (hAg u i)
  apply e.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  ext i
  rw [hread]
  change (g *ᵥ (g.transpose *ᵥ fun j => p j)) i = p i
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hg.1, Matrix.one_mulVec]

private theorem scalar_wave_tensor_zero (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (l line : ℕ) (i : Fin (2*l+1)) (p : Space3) (a b : Axis) :
    IdleLaw.wave c H d (PartnerPorts.scalarMode l i, line) slot p (tt a b) = 0 := by
  simp [IdleLaw.wave, dilate, mode, angularFiber, PartnerPorts.scalarMode, tt]

private theorem scalar_wave_pullback (c : Constants) (H : Harmonics) (d : Mesh s)
    (slot : ℤ) (g : Mat3) (hg : spinFrame g) (A : Lorentz)
    (hA : A.L (1,0) = (1,0))
    (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i)
    (l line : ℕ) (i : Fin (2*l+1)) :
    transformAmp A (IdleLaw.wave c H d (PartnerPorts.scalarMode l i, line) slot) =ᵐ[volume]
      ∑ j, (partnerAngularRotation H l (pullback g hg) i j : ℂ) •
        IdleLaw.wave c H d (PartnerPorts.scalarMode l j, line) slot := by
  filter_upwards [ae_momentum_ne_zero] with p hp
  funext a
  rcases a with ⟨a,b⟩ | ⟨⟩
  · change transformAmp A _ p (tt a b) = _
    simp only [transformAmp, Finset.sum_apply, Pi.smul_apply, tt]
    simp only [show ∀ l line i p a b, IdleLaw.wave c H d
      (PartnerPorts.scalarMode l i, line) slot p (.inl (a,b)) = 0 from
        fun l line i p a b => scalar_wave_tensor_zero c H d slot l line i p a b,
      mul_zero, Finset.sum_const_zero, smul_zero]
  · rename_i u
    cases u
    change transformAmp A _ p sc = _
    rw [QG.Scalar.Binding.vacancyLorentzRotation_scalar _ hA _ hp, spatial_inverse g hg A hA hAg]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact partnerAngularScalarWave_read c H d slot l line (pullback g hg) i p

private theorem pair_finset_sum_right {ι : Type*} (S : Finset ι) (f : Amp)
    (hf : Amplitude f) (u : ι → Amp) (hu : ∀ i, Amplitude (u i)) :
    pairAmp f (∑ i ∈ S, u i) = ∑ i ∈ S, pairAmp f (u i) := by
  have ha (T : Finset ι) : Amplitude (∑ i ∈ T, u i) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero_amplitude
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact amplitude_add (hu a) ih
  induction S using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert a S hn ih =>
    rw [Finset.sum_insert hn, pair_add_right (hu a) (ha S) hf, ih, Finset.sum_insert hn]

private theorem pair_congr_ae {u u' v v' : Amp} (hu : u =ᵐ[volume] u')
    (hv : v =ᵐ[volume] v') : pairAmp u v = pairAmp u' v' := by
  apply integral_congr_ae
  filter_upwards [hu, hv] with p hp hq
  rw [hp, hq]

private def scalarRead (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (l line : ℕ) (i : Fin (2*l+1)) (f : Amp) : ℂ :=
  pairAmp f (IdleLaw.wave c H d (PartnerPorts.scalarMode l i, line) slot)

private theorem scalarRead_rotation (c : Constants) (H : Harmonics) (d : Mesh s)
    (hs : 0 < spacing s) (slot : ℤ) (g : Mat3) (hg : spinFrame g) (A : Lorentz)
    (hA : A.L (1,0) = (1,0))
    (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i)
    (l line : ℕ) (hline : 0 < line) (i : Fin (2*l+1)) (f : Amp) (hf : Amplitude f) :
    scalarRead c H d slot l line i (transformAmp (inverseBoost A) f) =
      ∑ j, (partnerAngularRotation H l (pullback g hg) i j : ℂ) *
        scalarRead c H d slot l line j f := by
  have hw (j : Fin (2*l+1)) : Amplitude (IdleLaw.wave c H d (PartnerPorts.scalarMode l j, line) slot) :=
    visitWave_valid d hs c H (PartnerPorts.scalarMode l j, line) hline slot
  have hinv : transformAmp A (transformAmp (inverseBoost A) f) =ᵐ[volume] f := by
    have he : inverseBoost (inverseBoost A) = A := by cases A; rfl
    simpa only [he] using transform_inverse (inverseBoost A) hf
  unfold scalarRead
  rw [← transform_pair A (transform_valid _ hf) (hw i),
    pair_congr_ae hinv
      (scalar_wave_pullback c H d slot g hg A hA hAg l line i)]
  rw [pair_finset_sum_right _ _ hf _ (fun j => amplitude_smul _ (hw j))]
  simp only [pair_smul_right]


private def occupy (bins : List Bin) : IdleLaw.Word :=
  (bins.map fun i => Finsupp.single i 1).sum

private theorem occupy_support {bins : List Bin} {i : Bin}
    (hi : i ∈ (occupy bins).support) : i ∈ bins := by
  induction bins with
  | nil => simp [occupy] at hi
  | cons j bins ih =>
    change i ∈ (Finsupp.single j 1 + occupy bins).support at hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
    · simp only [Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

private theorem occupy_read (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (f : Amp) (bins : List Bin) (h : bins.Nodup) :
    conj (wordOverlap c H d slot (occupy bins) f) =
      (bins.map fun i => pairAmp f (IdleLaw.wave c H d i slot)).prod := by
  induction bins with
  | nil => simp [occupy, wordOverlap]
  | cons i bins ih =>
    have hd : Disjoint (Finsupp.single i (1 : ℕ)).support (occupy bins).support := by
      rw [Finsupp.support_single _ Nat.one_ne_zero, Finset.disjoint_singleton_left]
      exact fun hi => (List.nodup_cons.mp h).1 (occupy_support hi)
    change conj (wordOverlap c H d slot (Finsupp.single i 1 + occupy bins) f) = _
    have he : wordOverlap c H d slot (Finsupp.single i 1 + occupy bins) f =
        pairAmp (IdleLaw.wave c H d i slot) f * wordOverlap c H d slot (occupy bins) f := by
      unfold wordOverlap
      rw [Finsupp.prod_add_index_of_disjoint hd]
      simp [Finsupp.prod_single_index]
    rw [he, map_mul, pair_conj, ih (List.nodup_cons.mp h).2]
    rfl

private def pairBins (L : Layout s pairs) (y : PartnerPairIndex s) : List Bin :=
  [(PartnerPorts.scalarMode (partnerBlockDegree y.1) y.2.1, L.angularLines 0),
   (PartnerPorts.scalarMode (partnerBlockDegree y.1) y.2.2, L.angularLines 1)]

private def singletBins (L : Layout s pairs) (a : PartnerFrame.Signs)
    (σ : Equiv.Perm (Fin 3)) : List Bin :=
  List.ofFn fun q : Fin 3 =>
    (if a.1 then PartnerPorts.scalarMode 1 (σ q) else monopole, L.singletLines q)

private def auxiliaryLines (L : Layout s pairs) (a : PartnerFrame.Signs) : List ℕ :=
  (if a.2 then List.ofFn L.split else [L.unsplit]) ++
    (List.ofFn (fun j : Fin pairs => [L.first j, L.second j])).flatten

private def auxiliaryBins (L : Layout s pairs) (a : PartnerFrame.Signs) : List Bin :=
  (auxiliaryLines L a).map fun l => (monopole,l)

private theorem encoded_occupy (L : Layout s pairs) (hL : L.angularLines 0 ≠ L.angularLines 1)
    (y : PartnerPairIndex s) (a : PartnerFrame.Signs) (σ : Equiv.Perm (Fin 3)) :
    occupy (pairBins L y ++ singletBins L a σ ++ auxiliaryBins L a) =
      L.encode a (partnerPairWordEmbedding L hL y) σ := by
  have hpair : occupy (pairBins L y) = partnerPairWordEmbedding L hL y := by
    simp [occupy, pairBins, partnerPairWordEmbedding, partnerAngularWord]
  have hsing : occupy (singletBins L a σ) = L.singletWord a.1 σ := by
    cases ha : a.1 <;>
      simp [occupy, singletBins, Layout.singletWord, Fin.sum_univ_three, ha, mono, add_assoc]
  have haux : occupy (auxiliaryBins L a) = L.signWord a.2 + L.codeWord := by
    cases ha : a.2 <;>
      simp [occupy, auxiliaryBins, auxiliaryLines, Layout.signWord, Layout.codeWord, mono, ha,
        List.map_ofFn, List.sum_ofFn, List.map_flatten, List.sum_flatten, List.ofFn_succ, add_assoc]
  simp only [occupy, List.map_append, List.sum_append] at hpair hsing haux ⊢
  rw [hpair, hsing, haux, Layout.encode, add_assoc (_ + _) _ _]

private theorem encoded_bins_lines (L : Layout s pairs) (y : PartnerPairIndex s)
    (a : PartnerFrame.Signs) (σ : Equiv.Perm (Fin 3)) :
    (pairBins L y ++ singletBins L a σ ++ auxiliaryBins L a).map Prod.snd = L.lineList a := by
  simp [pairBins, singletBins, auxiliaryBins, auxiliaryLines, Layout.lineList,
    List.map_ofFn, List.ofFn_succ, Function.comp_def]

private def binRead (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (f : Amp) (i : Bin) : ℂ :=
  pairAmp f (IdleLaw.wave c H d i slot)

private theorem encoded_overlap (L : Layout s pairs) (hL : L.angularLines 0 ≠ L.angularLines 1)
    (hN : ∀ a, (L.lineList a).Nodup) (y : PartnerPairIndex s)
    (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ) (f : Amp)
    (a : PartnerFrame.Signs) (σ : Equiv.Perm (Fin 3)) :
    conj (wordOverlap c H d slot (L.encode a (partnerPairWordEmbedding L hL y) σ) f) =
      ((pairBins L y).map (binRead c H d slot f)).prod *
        ((singletBins L a σ).map (binRead c H d slot f)).prod *
        ((auxiliaryBins L a).map (binRead c H d slot f)).prod := by
  have hn : (pairBins L y ++ singletBins L a σ ++ auxiliaryBins L a).Nodup :=
    List.Nodup.of_map Prod.snd (by rw [encoded_bins_lines]; exact hN a)
  rw [← encoded_occupy L hL, occupy_read _ _ _ _ _ _ hn]
  simp only [List.map_append, List.prod_append]
  rfl


private def pairRead (L : Layout s pairs) (r : Bin → ℂ) (y : PartnerPairIndex s) : ℂ :=
  ((pairBins L y).map r).prod

private def singletRead (L : Layout s pairs) (r : Bin → ℂ) (a : PartnerFrame.Signs) : ℂ :=
  if a.1 then
    partnerSignEvaluate (Matrix.of fun q i => r (PartnerPorts.scalarMode 1 i, L.singletLines q))
  else
    ∏ q : Fin 3, r (monopole, L.singletLines q)

private def auxiliaryRead (L : Layout s pairs) (r : Bin → ℂ) (a : PartnerFrame.Signs) : ℂ :=
  ((auxiliaryBins L a).map r).prod

private theorem signed_overlap_factor
    (L : Layout s pairs) (hL : L.angularLines 0 ≠ L.angularLines 1)
    (hN : ∀ a, (L.lineList a).Nodup) (y : PartnerPairIndex s)
    (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ) (f : Amp) (a : PartnerFrame.Signs) :
    signedOverlap L c H d slot a (partnerPairWordEmbedding L hL y) f =
      pairRead L (binRead c H d slot f) y * singletRead L (binRead c H d slot f) a *
        auxiliaryRead L (binRead c H d slot f) a := by
  cases ha : a.1
  · rw [signedOverlap, ite_eq_right (by rw [ha]; decide), encoded_overlap L hL hN]
    simp [pairRead, singletRead, auxiliaryRead, singletBins, ha, Fin.prod_univ_three, mul_assoc]
  · rw [partnerSign_signedOverlap L c H d slot a ha]
    simp only [encoded_overlap L hL hN, singletBins, ha, ite_true, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, pairRead, singletRead, auxiliaryRead, partnerSignEvaluate, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

private def angleRead {H : Harmonics} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs) (r : Bin → ℂ)
    (j : Fin D.n) : ℂ :=
  ∑ y, (partnerAngularFrameMatrix C F y j : ℂ) * pairRead L r y

private theorem canonical_read_factor {H : Harmonics} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (hN : ∀ a, (L.lineList a).Nodup)
    (c : Constants) (d : Mesh s) (slot : ℤ) (f : Amp) (j : D.Index) :
    (partnerAngularFrameColumn C F L hL j.1).sum
        (fun ν z => z * signedOverlap L c H d slot j.2 ν f) =
      angleRead C F L (binRead c H d slot f) j.1 *
        singletRead L (binRead c H d slot f) j.2 * auxiliaryRead L (binRead c H d slot f) j.2 := by
  let fword := partnerPairWordEmbedding L hL
  let w : PartnerPairIndex s →₀ ℂ := Finsupp.equivFunOnFinite.symm
    (fun y => (partnerAngularFrameMatrix C F y j.1 : ℂ))
  change (Finsupp.embDomain fword w).sum _ = _
  rw [Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self]
  change w.sum (fun y z => z * signedOverlap L c H d slot j.2 (fword y) f) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  unfold angleRead
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [signed_overlap_factor L hL hN]
  change (partnerAngularFrameMatrix C F y j.1 : ℂ) * (_ * _ * _) = _ * _ * _
  ring

private theorem monopole_rotation (c : Constants) (H : Harmonics) (d : Mesh s)
    (hs : 0 < spacing s) (slot : ℤ) (g : Mat3) (hg : spinFrame g) (A : Lorentz)
    (hA : A.L (1,0) = (1,0)) (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i)
    (line : ℕ) (hline : 0 < line) (f : Amp) (hf : Amplitude f) :
    binRead c H d slot (transformAmp (inverseBoost A) f) (monopole,line) =
      binRead c H d slot f (monopole,line) := by
  have hone : partnerAngularRotation H 0 (pullback g hg) 0 0 = 1 := by
    have hconst (p : Space3) : H.Y 0 0 p = H.Y 0 0 0 := by
      simpa using (H.homogeneous 0 0 0 p).symm
    have h0 := H.orthogonal 0 0 0 0
    simp only [and_self, ite_true] at h0
    simp_rw [partnerAngularRotation, hconst] at h0 ⊢
    exact h0
  have h := scalarRead_rotation c H d hs slot g hg A hA hAg 0 line hline 0 f hf
  rw [Fin.sum_univ_one, hone, Complex.ofReal_one, one_mul] at h
  exact h

private theorem pair_read_rotation {H : Harmonics} (L : Layout s pairs) (e : Space3 ≃ₗᵢ[ℝ] Space3)
    (r r' : Bin → ℂ)
    (h : ∀ l (q : Fin 2) (i : Fin (2*l+1)),
      r' (PartnerPorts.scalarMode l i, L.angularLines q) =
        ∑ j, (partnerAngularRotation H l e i j : ℂ) *
          r (PartnerPorts.scalarMode l j, L.angularLines q))
    (y : PartnerPairIndex s) :
    pairRead L r' y = ∑ z, (partnerBlockRotation H e z y : ℂ) * pairRead L r z := by
  obtain ⟨b,ij⟩ := y
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp only [pairRead, pairBins, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, h, partnerBlockRotation_same, Complex.ofReal_mul, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro a _ ha
    simp [partnerBlockRotation, Ne.symm ha]
  · simp

private theorem angle_read_rotation {H : Harmonics} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs) (g : Mat3) (hg : spinFrame g)
    (r r' : Bin → ℂ)
    (h : ∀ l (q : Fin 2) (i : Fin (2*l+1)),
      r' (PartnerPorts.scalarMode l i, L.angularLines q) =
        ∑ j, (partnerAngularRotation H l (pullback g hg) i j : ℂ) *
          r (PartnerPorts.scalarMode l j, L.angularLines q))
    (j : Fin D.n) (a : PartnerFrame.Signs) :
    angleRead C F L r' j = ∑ k : Fin D.n, D.rotation g (k,a) (j,a) * angleRead C F L r k := by
  unfold angleRead
  simp_rw [pair_read_rotation L (pullback g hg) r r' h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have hrow (z : PartnerPairIndex s) :
      (∑ y, (partnerAngularFrameMatrix C F y j : ℂ) *
        (partnerBlockRotation H (pullback g hg) z y : ℂ)) =
      ∑ k : Fin D.n, D.rotation g (k,a) (j,a) * (partnerAngularFrameMatrix C F z k : ℂ) := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using
      partnerAngularFrameMatrix_rotate C F g hg z j a
  simp_rw [hrow, Finset.sum_mul]
  rw [Finset.sum_comm]


open private angularPairing_eq from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

private theorem degree_one_rotation (H : Harmonics) (g : Mat3) (hg : spinFrame g) :
    partnerAngularRotation H 1 (pullback g hg) = partnerDegreeOneRotation H g.transpose := by
  ext i j
  change (∫ n : Angle, H.Y 1 i (pullback g hg n.val) * H.Y 1 j n.val ∂solid) = _
  have h (p : Space3) : H.Y 1 i (pullback g hg p) =
      ∑ k, partnerDegreeOneRotation H g.transpose i k * H.Y 1 k p := by
    rw [partnerAngularSpatial_apply]
    exact (partnerDegreeOneRotation_read H g.transpose p i).symm
  exact angularPairing_eq H h j

private theorem singlet_read_rotation (L : Layout s pairs) (H : Harmonics)
    (g : Mat3) (hg : spinFrame g) (r r' : Bin → ℂ) (a : PartnerFrame.Signs)
    (hm : ∀ q : Fin 3, r' (monopole, L.singletLines q) = r (monopole, L.singletLines q))
    (h : ∀ q i : Fin 3, r' (PartnerPorts.scalarMode 1 i, L.singletLines q) =
      ∑ j, (partnerAngularRotation H 1 (pullback g hg) i j : ℂ) *
        r (PartnerPorts.scalarMode 1 j, L.singletLines q)) :
    singletRead L r' a = singletRead L r a := by
  cases ha : a.1
  · simp only [singletRead, ha, Bool.false_eq_true, ite_false, hm]
  · let W (read : Bin → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun q i => read (PartnerPorts.scalarMode 1 i,L.singletLines q)
    let B := (algebraMap ℝ ℂ).mapMatrix (partnerDegreeOneRotation H g.transpose)
    have hW : W r' = W r * B.transpose := by
      ext q i
      change r' (PartnerPorts.scalarMode 1 i, L.singletLines q) = ∑ k,
        r (PartnerPorts.scalarMode 1 k, L.singletLines q) *
          (partnerDegreeOneRotation H g.transpose i k : ℂ)
      simpa only [degree_one_rotation H g hg, mul_comm] using h q i
    have hB : B.det = 1 := by
      dsimp only [B]
      rw [← RingHom.map_det, partnerDegreeOneRotation_det, (transpose_frame hg).2, map_one]
    simp only [singletRead, ha, ite_true]
    change partnerSignEvaluate (W r') = partnerSignEvaluate (W r)
    rw [hW, partnerSignEvaluate_det, partnerSignEvaluate_det, Matrix.det_mul,
      Matrix.det_transpose, hB, mul_one]

private theorem auxiliary_read_rotation (L : Layout s pairs) (r r' : Bin → ℂ)
    (a : PartnerFrame.Signs)
    (h : ∀ l ∈ auxiliaryLines L a, r' (monopole,l) = r (monopole,l)) :
    auxiliaryRead L r' a = auxiliaryRead L r a := by
  unfold auxiliaryRead auxiliaryBins
  simp only [List.map_map]
  exact congrArg List.prod (List.map_congr_left h)

private theorem angular_line_mem (L : Layout s pairs) (a : PartnerFrame.Signs)
    (q : Fin 2) : L.angularLines q ∈ L.lineList a :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨q,rfl⟩)))

private theorem singlet_line_mem (L : Layout s pairs) (a : PartnerFrame.Signs)
    (q : Fin 3) : L.singletLines q ∈ L.lineList a :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨q,rfl⟩)))

private theorem auxiliary_line_mem (L : Layout s pairs) (a : PartnerFrame.Signs)
    {l : ℕ} (hl : l ∈ auxiliaryLines L a) : l ∈ L.lineList a := by
  unfold auxiliaryLines at hl
  unfold Layout.lineList
  rw [List.append_assoc (List.ofFn L.angularLines ++ List.ofFn L.singletLines)]
  exact List.mem_append_right _ hl

private theorem rotation_same_sign_sum (g : Mat3) (j : D.Index) (v : D.Index → ℂ) :
    (∑ k : D.Index, D.rotation g k j * v k) =
      ∑ k : Fin D.n, D.rotation g (k,j.2) j * v (k,j.2) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single j.2]
  · intro a _ ha
    simp [PartnerFrame.Data.rotation, ha]
  · simp

/-- The canonical signed overlap tested at the inverse-transformed coherent
amplitude carries the installed rotation column on each sign sector. -/
theorem partnerPacketRead_rotate {H : Harmonics} (C : PartnerHigherSpin s H)
    (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (hN : ∀ a, (L.lineList a).Nodup)
    (hPos : ∀ a l, l ∈ L.lineList a → 0 < l)
    (c : Constants) (d : Mesh s) (hs : 0 < spacing s) (slot : ℤ)
    (g : Mat3) (A : Lorentz) (hg : spinFrame g) (hA : A.L (1,0) = (1,0))
    (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i)
    (f : Amp) (hf : Amplitude f) (j : D.Index) :
    (partnerAngularFrameColumn C F L hL j.1).sum
      (fun ν z => z * signedOverlap L c H d slot j.2 ν (transformAmp (inverseBoost A) f)) =
      ∑ k : D.Index, D.rotation g k j *
        (partnerAngularFrameColumn C F L hL k.1).sum
          (fun ν z => z * signedOverlap L c H d slot k.2 ν f) := by
  rw [rotation_same_sign_sum, canonical_read_factor C F L hL hN]
  let r := binRead c H d slot f
  let r' := binRead c H d slot (transformAmp (inverseBoost A) f)
  have hswell (q : Fin 3) : 0 < L.singletLines q :=
    hPos j.2 _ (singlet_line_mem L j.2 q)
  have hmono l (hl : 0 < l) : r' (monopole,l) = r (monopole,l) :=
    monopole_rotation c H d hs slot g hg A hA hAg l hl f hf
  have hang : angleRead C F L r' j.1 =
      ∑ k : Fin D.n, D.rotation g (k,j.2) j * angleRead C F L r k :=
    angle_read_rotation C F L g hg r r' (fun l q i =>
      scalarRead_rotation c H d hs slot g hg A hA hAg l _
        (hPos j.2 _ (angular_line_mem L j.2 q)) i f hf) j.1 j.2
  have hsing : singletRead L r' j.2 = singletRead L r j.2 :=
    singlet_read_rotation L H g hg r r' j.2 (fun q => hmono _ (hswell q)) fun q i =>
      scalarRead_rotation c H d hs slot g hg A hA hAg 1 _ (hswell q) i f hf
  have haux : auxiliaryRead L r' j.2 = auxiliaryRead L r j.2 :=
    auxiliary_read_rotation L r r' j.2 fun l hl =>
      hmono l (hPos j.2 l (auxiliary_line_mem L j.2 hl))
  change angleRead C F L r' j.1 * singletRead L r' j.2 * auxiliaryRead L r' j.2 = _
  rw [hang, hsing, haux, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [canonical_read_factor C F L hL hN]
  change _ = D.rotation g (k,j.2) j *
    (angleRead C F L r k * singletRead L r j.2 * auxiliaryRead L r j.2)
  ring

/-- The exact coherent expansion determines the boost law of any family of
physical packet vectors having that expansion in the realized Fock space. -/
theorem partnerPacket_boost_of_read {c : Constants} (x : Realized c) {H : Harmonics}
    (C : PartnerHigherSpin s H) (F : PartnerAngularFrameCoordinates H D) (L : Layout s pairs)
    (hL : L.angularLines 0 ≠ L.angularLines 1) (hN : ∀ a, (L.lineList a).Nodup)
    (hPos : ∀ a l, l ∈ L.lineList a → 0 < l) (d : Mesh s) (hs : 0 < spacing s)
    (slot : ℤ) (v : D.Index → x.H.E)
    (hread : ∀ j f, Amplitude f → ⟪x.F.expVec f, v j⟫_ℂ =
      (partnerAngularFrameColumn C F L hL j.1).sum
        (fun ν z => z * signedOverlap L c H d slot j.2 ν f))
    (g : Mat3) (A : Lorentz) (hg : spinFrame g) (hA : A.L (1,0) = (1,0))
    (hAg : ∀ u i, (A.L (0,u)).2 i = g.mulVec u i) (j : D.Index) :
    x.F.boost A (v j) = ∑ k : D.Index, D.rotation g k j • v k := by
  have htotal : QG.Recognition.Total (fun f : ValidAmp => x.F.expVec f) := by
    rw [QG.Recognition.totalSpan, coherent_range]
    exact x.F.total
  apply QG.Recognition.eqByTotal htotal
  rintro ⟨f,hf⟩
  change ⟪x.F.expVec f, x.F.boost A (v j)⟫_ℂ =
    ⟪x.F.expVec f, ∑ k : D.Index, D.rotation g k j • v k⟫_ℂ
  let f' := transformAmp (inverseBoost A) f
  have hf' : Amplitude f' := transform_valid _ hf
  have he : inverseBoost (inverseBoost A) = A := by cases A; rfl
  have hinv : transformAmp A f' =ᵐ[volume] f := by
    simpa only [f', he] using transform_inverse (inverseBoost A) hf
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hs' : x.F.boost A (x.F.expVec f') = x.F.expVec f := by
    rw [x.F.helicity A f' hf']
    apply S.ext
    intro n
    exact (x.F.exponential _ (transform_valid A hf') n).trans
      ((S.exponential (transform_valid A hf') n).symm.trans (by
        rw [S.expVec_congr (transform_valid A hf') hf hinv]
        exact (S.exponential hf n).trans (x.F.exponential f hf n).symm))
  rw [← hs', LinearIsometryEquiv.inner_map_map, hread j f' hf']
  conv_rhs => rw [hs', inner_sum]
  simp_rw [inner_smul_right, fun k => hread k f hf]
  exact partnerPacketRead_rotate C F L hL hN hPos c d hs slot g A hg hA hAg f hf j

end QG.Scalar.Microscopic
