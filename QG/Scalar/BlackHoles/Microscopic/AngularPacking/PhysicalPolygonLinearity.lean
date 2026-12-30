import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedNorm

/-! Linearity of the literal packed carrier follows from linearity of the
residual section, using the same ordered chart measures and representatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalPolygonLinearity

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonPackedColumn
open QG.Canonical.BH.IdleLaw (polygonMeasure)

open private rowWithScalar liftRows_preserving rowWithScalar_coords
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonColumn
open private ae_eq_prod_of_slices from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} [SFinite μ]
  {shape : Shape41 → Order} (A : Chart s μ shape) {c : Constants} (x : Realized c)
  (z : QG.ScalarModel.BH.IdleLaw.Slot) {K : Hilbert}
  (V : K.E → PhysicalPolygonRead.Base → x.H.E)

private theorem coordinates_qmp (odd : Bool) :
    Measure.QuasiMeasurePreserving coordinatesOnly (rows μ odd) (polygonMeasure μ) := by
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  have hp := liftRows_preserving (μ := μ) odd
  have hc : Measurable coordinatesOnly := by unfold coordinatesOnly Row.frame Row.momentum Row.energy Row.shape; fun_prop
  refine ⟨hc, ?_⟩
  rw [← hp.map_eq, Measure.map_map hc hp.measurable]
  have he : (coordinatesOnly ∘ fun p : PhysicalPolygonRead.Base × Space3 =>
      rowWithScalar p.1 p.2) = Prod.fst := funext fun p => rowWithScalar_coords p.1 p.2
  rw [he]
  exact (Measure.quasiMeasurePreserving_fst (μ := polygonMeasure μ) (ν := scalarMeasure odd)).2

private theorem coordinates_restrict_qmp (odd : Bool) :
    Measure.QuasiMeasurePreserving coordinatesOnly ((rows μ odd).restrict (A.domain odd))
      (polygonMeasure μ) :=
  (coordinates_qmp (μ := μ) odd).mono_left
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

variable (hRows : ∀ odd n u σ,
    AEMeasurable (polygonCoefficient A c odd n z (V u) σ) (rowProduct A odd n))
  (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))

include hRows in
private theorem coefficient_add (odd : Bool) (n : ℕ) (u w : K.E)
    (h : V (u+w) =ᵐ[polygonMeasure μ] fun q => V u q + V w q)
    (σ : Spins (16 + scalarCount odd + n)) :
    polygonCoefficient A c odd n z (V (u+w)) σ =ᵐ[rowProduct A odd n]
      polygonCoefficient A c odd n z (V u) σ + polygonCoefficient A c odd n z (V w) σ := by
  refine ae_eq_prod_of_slices (hRows odd n (u+w) σ)
    ((hRows odd n u σ).add (hRows odd n w σ)) ?_
  have ha := (coordinates_restrict_qmp A odd).ae h
  filter_upwards [ha] with a hs
  have hw := (fockSections x).wave_add n (V u (coordinatesOnly a)) (V w (coordinatesOnly a))
  filter_upwards [hw] with k hk
  change x.F.wave n (V u (coordinatesOnly a) + V w (coordinatesOnly a)) k =
    x.F.wave n (V u (coordinatesOnly a)) k + x.F.wave n (V w (coordinatesOnly a)) k at hk
  change V (u+w) (coordinatesOnly a) = V u (coordinatesOnly a) + V w (coordinatesOnly a) at hs
  simp only [Pi.add_apply, polygonCoefficient, hs, hk]
  split
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [mul_add]
  · simp

include hRows in
private theorem coefficient_smul (odd : Bool) (n : ℕ) (a : ℂ) (u : K.E)
    (h : V (a • u) =ᵐ[polygonMeasure μ] fun q => a • V u q)
    (σ : Spins (16 + scalarCount odd + n)) :
    polygonCoefficient A c odd n z (V (a • u)) σ =ᵐ[rowProduct A odd n]
      a • polygonCoefficient A c odd n z (V u) σ := by
  refine ae_eq_prod_of_slices (hRows odd n (a • u) σ)
    ((hRows odd n u σ).const_smul a) ?_
  have ha := (coordinates_restrict_qmp A odd).ae h
  filter_upwards [ha] with q hs
  have hw := (fockSections x).wave_smul n a (V u (coordinatesOnly q))
  filter_upwards [hw] with k hk
  change x.F.wave n (a • V u (coordinatesOnly q)) k =
    a • x.F.wave n (V u (coordinatesOnly q)) k at hk
  change V (a • u) (coordinatesOnly q) = a • V u (coordinatesOnly q) at hs
  simp only [Pi.smul_apply, polygonCoefficient, hs, hk, smul_eq_mul]
  split
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [mul_left_comm]
  · simp


private def rawBranch (odd : Bool) (n : ℕ) (u : K.E) : Sector (16 + scalarCount odd + n) :=
  fun q σ => orderedRaw A c odd n (polygonCoefficient A c odd n z (V u) σ) q

include hJ hRows in
private theorem rawBranch_add (odd : Bool) (n : ℕ) (u w : K.E)
    (h : V (u+w) =ᵐ[polygonMeasure μ] fun q => V u q + V w q) :
    rawBranch A x z V odd n (u+w) =ᵐ[volume]
      rawBranch A x z V odd n u + rawBranch A x z V odd n w := by
  have hp := (orderedRow_preserving A c odd n (hJ odd)).quasiMeasurePreserving
  have hφ := ae_all_iff.mpr (coefficient_add A x z V hRows odd n u w h)
  have hr := hp.ae ((withDensity_absolutelyContinuous _ _).ae_le hφ)
  have hfull := (ae_restrict_iff' (orderedImage_measurable A c odd n)).mp hr
  filter_upwards [hfull] with q hq
  funext σ
  by_cases hm : q ∈ orderedImage A c odd n
  · simp only [rawBranch, Pi.add_apply, orderedRaw, hm, ↓reduceIte]
    rw [hq hm σ, Pi.add_apply, mul_add]
  · simp [rawBranch, orderedRaw, hm]

include hJ hRows in
private theorem rawBranch_smul (odd : Bool) (n : ℕ) (a : ℂ) (u : K.E)
    (h : V (a • u) =ᵐ[polygonMeasure μ] fun q => a • V u q) :
    rawBranch A x z V odd n (a • u) =ᵐ[volume] a • rawBranch A x z V odd n u := by
  have hp := (orderedRow_preserving A c odd n (hJ odd)).quasiMeasurePreserving
  have hφ := ae_all_iff.mpr (coefficient_smul A x z V hRows odd n a u h)
  have hr := hp.ae ((withDensity_absolutelyContinuous _ _).ae_le hφ)
  have hfull := (ae_restrict_iff' (orderedImage_measurable A c odd n)).mp hr
  filter_upwards [hfull] with q hq
  funext σ
  by_cases hm : q ∈ orderedImage A c odd n
  · simp only [rawBranch, Pi.smul_apply, orderedRaw, hm, ↓reduceIte]
    rw [hq hm σ]
    simp [mul_left_comm]
  · simp [rawBranch, orderedRaw, hm]

private theorem symmetricCarrier_congr {d n : ℕ} {f g : Sector (d+n)}
    (h : f =ᵐ[volume] g) : symmetricCarrier f =ᵐ[volume] symmetricCarrier g := by
  have hp : ∀ᵐ k : Shell (d+n) ∂volume, ∀ π : Equiv.Perm (Fin (d+n)),
      f (k ∘ π) = g (k ∘ π) :=
    ae_all_iff.mpr fun π => (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae h
  filter_upwards [hp] with k hk
  funext σ
  simp only [symmetricCarrier, symmetrize, Pi.smul_apply, hk]

private theorem symmetricCarrier_add {d n : ℕ} (f g : Sector (d+n)) :
    symmetricCarrier (f+g) = symmetricCarrier f + symmetricCarrier g := by
  funext k σ
  simp [symmetricCarrier, symmetrize, Finset.sum_add_distrib, add_div, mul_add]

private theorem symmetricCarrier_smul {d n : ℕ} (a : ℂ) (f : Sector (d+n)) :
    symmetricCarrier (a • f) = a • symmetricCarrier f := by
  funext k σ
  simp only [symmetricCarrier, symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_assoc, mul_left_comm]

include hJ hRows in
private theorem branch_add (odd : Bool) (n : ℕ) (u w : K.E)
    (h : V (u+w) =ᵐ[polygonMeasure μ] fun q => V u q + V w q) :
    branch A x z V odd (u+w) n =ᵐ[volume] branch A x z V odd u n + branch A x z V odd w n := by
  refine (symmetricCarrier_congr (rawBranch_add A x z V hRows hJ odd n u w h)).trans ?_
  exact EventuallyEq.of_eq (symmetricCarrier_add _ _)

include hJ hRows in
private theorem branch_smul (odd : Bool) (n : ℕ) (a : ℂ) (u : K.E)
    (h : V (a • u) =ᵐ[polygonMeasure μ] fun q => a • V u q) :
    branch A x z V odd (a • u) n =ᵐ[volume] a • branch A x z V odd u n := by
  refine (symmetricCarrier_congr (rawBranch_smul A x z V hRows hJ odd n a u h)).trans ?_
  exact EventuallyEq.of_eq (symmetricCarrier_smul _ _)

private theorem shifted_add {d : ℕ} {f g h : ∀ n, Sector (d+n)}
    (ha : ∀ n, f n =ᵐ[volume] g n + h n) (N : ℕ) :
    shiftedSectors f N =ᵐ[volume] shiftedSectors g N + shiftedSectors h N := by
  unfold shiftedSectors
  by_cases hN : d ≤ N
  · simp only [hN, dite_eq_left]
    have hcast (a b : ℕ) (e : a = b) (f' g' h' : Sector a)
        (he : f' =ᵐ[volume] g' + h') :
        cast (congrArg Sector e) f' =ᵐ[volume]
          cast (congrArg Sector e) g' + cast (congrArg Sector e) h' := by
      cases e
      exact he
    exact hcast _ _ (Nat.add_sub_of_le hN) _ _ _ (ha (N-d))
  · simp [hN]

private theorem shifted_smul {d : ℕ} {f g : ∀ n, Sector (d+n)} (a : ℂ)
    (ha : ∀ n, f n =ᵐ[volume] a • g n) (N : ℕ) :
    shiftedSectors f N =ᵐ[volume] a • shiftedSectors g N := by
  unfold shiftedSectors
  by_cases hN : d ≤ N
  · simp only [hN, dite_eq_left]
    have hcast (l m : ℕ) (e : l = m) (f' g' : Sector l)
        (he : f' =ᵐ[volume] a • g') :
        cast (congrArg Sector e) f' =ᵐ[volume] a • cast (congrArg Sector e) g' := by
      cases e
      exact he
    exact hcast _ _ (Nat.add_sub_of_le hN) _ _ (ha (N-d))
  · simp [hN]

include hJ hRows in
theorem total_add {u w : K.E} (h : V (u+w) =ᵐ[polygonMeasure μ] fun q => V u q + V w q)
    (N : ℕ) : total A x z V N (u+w) =ᵐ[volume] total A x z V N u + total A x z V N w := by
  have he := shifted_add (fun n => branch_add A x z V hRows hJ false n u w h) N
  have ho := shifted_add (fun n => branch_add A x z V hRows hJ true n u w h) N
  simpa only [PhysicalPolygonPackedColumn.total, add_add_add_comm] using he.add ho

include hJ hRows in
theorem total_smul {a : ℂ} {u : K.E} (h : V (a • u) =ᵐ[polygonMeasure μ] fun q => a • V u q)
    (N : ℕ) : total A x z V N (a • u) =ᵐ[volume] a • total A x z V N u := by
  have he := shifted_smul a (fun n => branch_smul A x z V hRows hJ false n a u h) N
  have ho := shifted_smul a (fun n => branch_smul A x z V hRows hJ true n a u h) N
  simpa only [PhysicalPolygonPackedColumn.total, smul_add] using he.add ho

end QG.Scalar.Microscopic.PhysicalPolygonLinearity
