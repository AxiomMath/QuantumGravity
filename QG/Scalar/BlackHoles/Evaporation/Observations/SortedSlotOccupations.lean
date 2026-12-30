import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

/-! Normalized occupation columns in a physical slot factor and its
orthogonal complement. The split is the same one as for the Weyl read. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.SortedSlotAlgebra

open private slotCoherent slotCoherent_total slotSplit_coherent
  vacuumComplementLabel vacuumComplement_norm coherentPair_total
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private visitRemainder remainderCoherent remainderCoherent_total modeInclusion
  modeInclusion_coherent_finite modeInclusion_separate occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {H : Hilbert} {ι : Type} (S : Sectors H) (e : ι → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The normalized number column in the slot factor of the displacement operators. -/
def slotNumber (n : ι →₀ ℕ) : (slotFock S e).E :=
  let v := remainderCoherent e S (vacuumComplementLabel e)
  (pairWith (slotSplit S e he) v).adjoint (modeInclusion e he ho S n v)

theorem slotNumber_coherent (n : ι →₀ ℕ) (z : ι →₀ ℂ) :
    ⟪slotNumber S e he ho n, slotCoherent S e z⟫_ℂ = occupationProduct z n := by
  rw [slotNumber]
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪modeInclusion e he ho S n (remainderCoherent e S (vacuumComplementLabel e)),
    (slotSplit S e he).pair (slotCoherent S e z) (remainderCoherent e S (vacuumComplementLabel e))⟫_ℂ = _
  rw [slotSplit_coherent, modeInclusion_coherent_finite, inner_self_eq_norm_sq_to_K,
    vacuumComplement_norm]
  simp

/-- The original coherent occupation insertion is the slot number column
paired with the unchanged complement, for every complement vector. -/
theorem slotNumber_pair (n : ι →₀ ℕ) (v : (complementFock S e).E) :
    (slotSplit S e he).pair (slotNumber S e he ho n) v = modeInclusion e he ho S n v := by
  apply eqByTotal (physicalCoherent_total e he S)
  rintro ⟨z, r⟩
  apply star_injective
  change conj ⟪physicalCoherent e S (z, r), (slotSplit S e he).pair (slotNumber S e he ho n) v⟫_ℂ =
    conj ⟪physicalCoherent e S (z, r), modeInclusion e he ho S n v⟫_ℂ
  rw [inner_conj_symm, inner_conj_symm, modeInclusion_coherent_finite, ← slotSplit_coherent S e he,
    (slotSplit S e he).inner, slotNumber_coherent]

/-- The slot numbers have the physical Kronecker Gram. -/
theorem slotNumber_inner (n m : ι →₀ ℕ) :
    ⟪slotNumber S e he ho n, slotNumber S e he ho m⟫_ℂ = if n = m then 1 else 0 := by
  let v := remainderCoherent e S (vacuumComplementLabel e)
  have hn : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, vacuumComplement_norm]
    simp
  have hp := (slotSplit S e he).inner (slotNumber S e he ho n) v (slotNumber S e he ho m) v
  rw [slotNumber_pair, slotNumber_pair, hn, mul_one] at hp
  rw [← hp]
  by_cases h : n = m
  · subst m
    rw [LinearIsometry.inner_map_map, hn, ite_eq_left rfl]
  · rw [modeInclusion_separate e he ho S _ _ h, ite_eq_right h]

/-- The zero digit is the actual slot vacuum. -/
theorem slotNumber_zero : slotNumber S e he ho 0 = slotCoherent S e 0 := by
  apply eqByTotal (slotCoherent_total S e)
  intro z
  apply star_injective
  change conj ⟪slotCoherent S e z, slotNumber S e he ho 0⟫_ℂ =
    conj ⟪slotCoherent S e z, slotCoherent S e 0⟫_ℂ
  rw [inner_conj_symm, inner_conj_symm, slotNumber_coherent]
  change occupationProduct z 0 = ⟪S.expVec (portSum e 0), S.expVec (portSum e z)⟫_ℂ
  rw [map_zero, S.coherent_pair zero_amplitude (portSum_valid e he z)]
  simp [occupationProduct, pairAmp]

end QG.Scalar.Evaporation.SortedSlotAlgebra
