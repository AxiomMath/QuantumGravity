import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentRow
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedFirstGraphRows
import QG.Scalar.Integration.Calibration.WeightedShellOccupation
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval

/-! Coherent matrix elements of the original capped graph, and the
ladder duality used to turn annihilation forms into row identities. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Integration
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private cappedJointWeight_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedEnergyClosure
open private sqrtJointCap from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderWeight
open private graph_operator_of_shift from QG.Scalar.Fields.Probes.Moments.ResponseEnergyParseval

private theorem pair_weight_left (w : Space3 → ℝ) (f g : Amp) :
    pairAmp (weightAmp w f) g = pairAmp f (weightAmp w g) := by
  unfold pairAmp
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro i _
  change conj ((w k : ℂ) * f k i) * g k i = conj (f k i) * ((w k : ℂ) * g k i)
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- The physical weighted rows resolve the untransformed capped first
graph between coherent columns via complex Parseval on the original
one-particle space. -/
theorem oneDateCapped_coherentParseval {H : Hilbert} (S : Sectors H) {ι : Type*}
    (B : HilbertBasis ι ℂ RealFrameAmbient) (e : ι → Amp)
    (he : ∀ i, Amplitude (e i)) (hB : ∀ i, ampLp (e i) = B i)
    {h D : ℝ} (hh : 0 ≤ h) (hD : 1 ≤ D) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {y : H.E} (hy : Graph ((oneDateCappedJointSpectrum S h D).power 1) (S.expVec g) y) :
    let u (i : ι) := oneDateCappedLadderWeight h D (e i)
    HasSum (fun i => ⟪pairAmp (u i) f • S.expVec f, pairAmp (u i) g • S.expVec g⟫_ℂ)
      ⟪S.expVec f, y - S.expVec g⟫_ℂ := by
  intro u
  let w (k : Space3) := min D (1 + h * ‖k‖)
  let f' := oneDateCappedLadderWeight h D f
  let g' := oneDateCappedLadderWeight h D g
  have hf' : Amplitude f' := oneDateCappedLadderWeight_valid hf h D
  have hg' : Amplitude g' := oneDateCappedLadderWeight_valid hg h D
  have hw := cappedJointWeight_measurable h D
  have hSquare : weightAmp (sqrtJointCap h D) g' = weightAmp w g := by
    funext k i
    change (sqrtJointCap h D k : ℂ) * ((sqrtJointCap h D k : ℂ) * g k i) =
      (w k : ℂ) * g k i
    rw [← mul_assoc, ← Complex.ofReal_mul, sqrtJointCap, Real.mul_self_sqrt]
    exact le_min (zero_le_one.trans hD) (by positivity)
  have hy' : Graph (Spectrum.operator ((weightedCountShell hw).spectral S)) (S.expVec g) (y - S.expVec g) :=
    graph_operator_of_shift hy
  have hPair := weightedCount_coherent_pair S hw hf hg
    (hSquare ▸ oneDateCappedLadderWeight_valid hg' h D) hy'
  rw [hPair, ← hSquare, ← pair_weight_left]
  change HasSum _ (pairAmp f' g' * Complex.exp (pairAmp f g))
  rw [← ampLp_inner hf' hg']
  refine ((B.hasSum_inner_mul_inner (ampLp f') (ampLp g')).mul_right
    (Complex.exp (pairAmp f g))).congr_fun fun i => ?_
  rw [inner_smul_left, inner_smul_right, S.coherent_pair hf hg,
    pair_conj, ← hB i, ampLp_inner hf' (he i), ampLp_inner (he i) hg']
  symm
  change pairAmp f' (e i) * pairAmp (e i) g' * Complex.exp (pairAmp f g) =
    pairAmp f (weightAmp (sqrtJointCap h D) (e i)) *
      (pairAmp (weightAmp (sqrtJointCap h D) (e i)) g * Complex.exp (pairAmp f g))
  have hLeft : pairAmp f' (e i) = pairAmp f (weightAmp (sqrtJointCap h D) (e i)) :=
    pair_weight_left (sqrtJointCap h D) f (e i)
  have hRight : pairAmp (weightAmp (sqrtJointCap h D) (e i)) g = pairAmp (e i) g' :=
    pair_weight_left (sqrtJointCap h D) (e i) g
  rw [hLeft, hRight]
  ring

/-- The maximal Stone ladders are adjoint in the pairing whenever both
vectors are in their common graph domains. -/
theorem oneDateLadder_creator_pair {H : Hilbert} {S : Sectors H} {f : Amp}
    (L : OneDateLadder S f) {v a b z d e : H.E}
    (hv : L.graph v a b) (hz : L.graph z d e) :
    ⟪b, z⟫_ℂ = ⟪v, d⟫_ℂ := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hv
  obtain ⟨x', y', hx', hy', rfl, rfl⟩ := hz
  have hX := symmetricPair (symmetricOfSelfAdjoint (L.X.real id measurable_id)) hx hx'
  have hY := symmetricPair (symmetricOfSelfAdjoint (L.Y.real id measurable_id)) hy hy'
  rw [inner_smul_left, inner_add_left, inner_smul_left, hX, hY, inner_smul_right,
    inner_sub_right, inner_smul_right, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- Use a sesquilinear annihilation form for the weak premise of the full
first graph consumer. This assumes the stated row sums and the power
bound for the normal-ordered difference. -/
theorem oneDateFirstGraph_of_ladderForm {H : Hilbert} {S : Sectors H} {ι : Type*}
    {f : ι → Amp} (L : ∀ i, OneDateLadder S (f i)) (A : Spectrum H) (U : Unitary H H)
    (r q d a c : ι → H.E) (j : ℕ) {v y e w : H.E} {K : ℝ}
    (hBase : HasSum r (y-v)) (hErr : HasSum (fun i => q i-r i) e) (hPow : HasSum d w)
    (hTerm : ∀ i, Graph (A.power j) (q i-r i) (d i)) (hPrice : ‖w‖ ≤ K)
    (hRow : ∀ i, (L i).graph (a i) (c i) (U (q i)))
    (hForm : ∀ z u, Graph (A.power 1) z u → ∃ l m : ι → H.E,
      (∀ i, (L i).graph z (l i) (m i)) ∧
        HasSum (fun i => ⟪a i, l i⟫_ℂ) ⟪U v, u-z⟫_ℂ) :
    Graph (A.power 1) (U v) (U (y+e)) ∧ A.graphBound j e K := by
  apply oneDateFirstGraph_of_normalRows A U r q d j hBase hErr hPow hTerm hPrice
  intro z u hu
  obtain ⟨l, m, hTest, h⟩ := hForm z u hu
  exact h.congr_fun fun i => oneDateLadder_creator_pair (L i) (hRow i) (hTest i)

end QG.Scalar.Laboratory
