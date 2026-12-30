import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketFrames

/-! Scalar number and spatial inversion on the physical signed packets. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic

open private PortRole portRoles portRoles_nodup allFixedRoles digitRoles from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout
open private angularOccupation encode_role_sum roleBin from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerEncodedWords
open private partnerShellNeg from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
open private signedColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketFrames
open private AngularWord occupiedVector encodedWord from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSignedPackets

variable {c : Constants} (x : Realized c) (H : Harmonics)
variable {s : IdleLaw.Setting} (d : Mesh s) (hs : 0 < spacing s)
variable (g : PartnerPortIntegers s) {pairs code : ℕ} (hp : 0 < pairs)
  (hc : code < (codeBase s) ^ pairs)

local notation "L" => partnerPortLayout g hp hc

private theorem portRoles_count (b : Bool) :
    (portRoles pairs b).toFinset.card = (if b then 7 else 6) + 2 * pairs := by
  rw [List.toFinset_card_of_nodup (portRoles_nodup pairs b)]
  have hd : (digitRoles pairs).length = 2 * pairs := by
    unfold digitRoles
    rw [List.length_flatMap]
    change ((List.finRange pairs).map (fun _ : Fin pairs => 2)).sum = 2 * pairs
    rw [show (List.finRange pairs).map
      (fun _ : Fin pairs => 2) = List.replicate pairs 2 from by
        rw [List.map_const', List.length_finRange]]
    simp [Nat.mul_comm]
  rw [portRoles, List.length_append, List.length_map, hd]
  cases b <;> rfl

private theorem encodedOccupation_number (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) :
    (encodedWord g hp hc a v σ).val.sum (fun _ k => k) = (if a.2 then 7 else 6) + 2 * pairs := by
  obtain ⟨l,_,i,j,hv⟩ := v.property
  change v.val = angularOccupation g hp hc l i j at hv
  change ((L).encode a v.val σ).sum (fun _ k => k) = _
  rw [hv, encode_role_sum, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index (h := fun (_ : Bin) (k : ℕ) => k) rfl, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact portRoles_count a.2

private def degreeSign (v : IdleLaw.Word) : ℂ :=
  v.prod (fun i m => ((-1 : ℂ) ^ i.1.degree) ^ m)

private theorem degreeSign_add (v w : IdleLaw.Word) : degreeSign (v + w) = degreeSign v * degreeSign w :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private theorem degreeSign_single (i : Bin) :
    degreeSign (Finsupp.single i 1) = (-1 : ℂ) ^ i.1.degree := by
  unfold degreeSign
  simpa only [pow_one] using
    (Finsupp.prod_single_index (a := i) (b := (1 : ℕ))
      (h := fun (p : Bin) m => ((-1 : ℂ) ^ p.1.degree) ^ m) (pow_zero _))

private theorem degreeSign_sum {ι : Type} (v : ι → IdleLaw.Word) (S : Finset ι) :
    degreeSign (∑ i ∈ S, v i) = ∏ i ∈ S, degreeSign (v i) :=
  (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ => pow_add _)).symm

@[simp] private theorem degreeSign_mono (i : ℕ) : degreeSign (mono i) = 1 := by
  rw [mono, degreeSign_single]
  exact pow_zero _

private theorem encodedOccupation_degreeSign (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) :
    degreeSign (encodedWord g hp hc a v σ).val = PartnerFrame.character a (true,false) := by
  obtain ⟨l,_,i,j,hv⟩ := v.property
  change v.val = angularOccupation g hp hc l i j at hv
  change degreeSign ((L).encode a v.val σ) = _
  rw [hv, Layout.encode]
  have ha : degreeSign (angularOccupation g hp hc l i j) = 1 := by
    rw [angularOccupation, degreeSign_add, degreeSign_single, degreeSign_single]
    change ((-1 : ℂ) ^ l) * ((-1 : ℂ) ^ l) = 1
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hc' : degreeSign (L).codeWord = 1 := by
    simp [Layout.codeWord, degreeSign_sum, degreeSign_add]
  have hs : degreeSign ((L).signWord a.2) = 1 := by
    cases a.2 <;> simp [Layout.signWord, degreeSign_add]
  simp only [degreeSign_add, ha, hc', hs, mul_one, one_mul]
  cases h : a.1 <;> norm_num [Layout.singletWord, h, degreeSign_sum, degreeSign_single,
    PartnerPorts.scalarMode, PartnerFrame.character, Finset.prod_const]

private theorem occupiedVector_scalarSign (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) :
    x.θ.boundary.symmetry.sign (occupiedVector x H d hs g hp hc n a v σ) =
      PartnerFrame.character a (false,true) • occupiedVector x H d hs g hp hc n a v σ := by
  rw [occupiedVector, partnerOccupationVector_scalarSign x H d hs _ _
    (fun i hi => partnerEncodedWord_scalar g hp hc a v.property σ i hi),
    encodedOccupation_number g hp hc]
  cases h : a.2 <;>
    norm_num [PartnerFrame.character, h, pow_add, pow_mul, show ((-1 : ℂ)^2) = 1 by norm_num]

private theorem occupiedVector_spatialSign (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (σ : Equiv.Perm (Fin 3)) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (occupiedVector x H d hs g hp hc n a v σ) (-k) b =
      PartnerFrame.character a (true,false) * x.F.wave m (occupiedVector x H d hs g hp hc n a v σ) k b := by
  rw [← encodedOccupation_degreeSign g hp hc a v σ]
  exact partnerOccupationVector_spatialSign x H d hs n _
    (fun i hi => partnerEncodedWord_scalar g hp hc a v.property σ i hi) m

private theorem wave_sum_invert {κ : Type} (I : Finset κ) (v : κ → x.H.E) (z : κ → ℂ)
    {m : ℕ} (e : ℂ)
    (he : ∀ i ∈ I, ∀ᵐ k ∂volume, ∀ b, x.F.wave m (v i) (-k) b = e * x.F.wave m (v i) k b) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (∑ i ∈ I, z i • v i) (-k) b =
      e * x.F.wave m (∑ i ∈ I, z i • v i) k b := by
  let S := visitSectors x
  let w := fun i => z i • v i
  have hneg := (partnerShellNeg m).quasiMeasurePreserving
  have hsum := QG.Scalar.Fields.wave_sum S I w m
  have hz := (Finset.eventually_all I).mpr fun i _ => S.wave_smul m (z i) (v i)
  filter_upwards [hsum, hneg.ae hsum, hz, hneg.ae hz, (Finset.eventually_all I).mpr he] with k hs hsn hz hzn he b
  change S.wave m (∑ i ∈ I, w i) (-k) b = e * S.wave m (∑ i ∈ I, w i) k b
  rw [hs, hsn]
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by
    rw [hzn i hi, hz i hi]
    change z i * x.F.wave m (v i) (-k) b = e * (z i * x.F.wave m (v i) k b)
    rw [he i hi b]
    ring

theorem partnerSignedVector_scalarSign (n : ℤ) (a : PartnerFrame.Signs) (v : AngularWord g hp hc) :
    x.θ.boundary.symmetry.sign (partnerSignedVector x H d hs g hp hc n a v) =
      PartnerFrame.character a (false,true) • partnerSignedVector x H d hs g hp hc n a v := by
  by_cases ha : a.1 = true
  · simp only [partnerSignedVector, ite_eq_left ha, map_sum, map_smul, Finset.smul_sum,
      occupiedVector_scalarSign x H d hs g hp hc]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _
  · rw [partnerSignedVector, ite_eq_right ha, occupiedVector_scalarSign]

theorem partnerSignedVector_spatialSign (n : ℤ) (a : PartnerFrame.Signs)
    (v : AngularWord g hp hc) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerSignedVector x H d hs g hp hc n a v) (-k) b =
      PartnerFrame.character a (true,false) * x.F.wave m (partnerSignedVector x H d hs g hp hc n a v) k b := by
  by_cases ha : a.1 = true
  · rw [partnerSignedVector, ite_eq_left ha]
    exact wave_sum_invert x Finset.univ _ partnerSignWeight _
      fun σ _ => occupiedVector_spatialSign x H d hs g hp hc n a v σ m
  · rw [partnerSignedVector, ite_eq_right ha]
    exact occupiedVector_spatialSign x H d hs g hp hc n a v 1 m

variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (angle : Fin D.n → IdleLaw.Word →₀ ℂ)
variable (hangle : ∀ j v, v ∈ (angle j).support → (partnerPortLayout g hp hc).angularWord v)

include hangle in
theorem partnerFramePacket_scalarSign (n : ℤ) (j : D.Index) :
    x.θ.boundary.symmetry.sign (partnerFramePacket x H d hs g hp hc angle n j) =
      PartnerFrame.character j.2 (false,true) • partnerFramePacket x H d hs g hp hc angle n j := by
  unfold partnerFramePacket Finsupp.sum
  simp only [map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v hv => by
    rw [signedColumn, dite_eq_left (hangle j.1 v hv), partnerSignedVector_scalarSign, smul_comm]

include hangle in
theorem partnerFramePacket_spatialSign (n : ℤ) (j : D.Index) (m : ℕ) :
    ∀ᵐ k ∂volume, ∀ b, x.F.wave m (partnerFramePacket x H d hs g hp hc angle n j) (-k) b =
      PartnerFrame.character j.2 (true,false) * x.F.wave m (partnerFramePacket x H d hs g hp hc angle n j) k b := by
  unfold partnerFramePacket Finsupp.sum
  exact wave_sum_invert x (angle j.1).support _ (angle j.1) _ fun v hv => by
    rw [signedColumn, dite_eq_left (hangle j.1 v hv)]
    exact partnerSignedVector_spatialSign x H d hs g hp hc n j.2 _ m

end QG.Scalar.Microscopic
