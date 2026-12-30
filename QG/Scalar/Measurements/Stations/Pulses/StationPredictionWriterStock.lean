import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixDerivative
import QG.Canonical.Stations

/-! The exact writer stock is supported below twice the letter level on
every port, and its common ladder moments initialize the prefix invariant. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private letterCoeff_in_range from QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
open private stationSharp_letterCovariance from QG.Scalar.Measurements.Stations.Readout.StationSharpMean
open private stationLift_pair_derivative from QG.Scalar.Measurements.Stations.Readout.StationQuadrature

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

private theorem stationWriterStock_letter_zero (p : k.Ports) (a : k.Ports → ℕ)
    (ha : ¬ a p ≤ 2*k.level) (word : k.Codewords) :
    (∏ j, letterCoeff k.level (word j) (a j)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  by_contra hn
  obtain ⟨t, ht⟩ := letterCoeff_in_range (word p) hn
  have hm : k.level * t.val ≤ k.level * 2 := Nat.mul_le_mul_left _ (by omega)
  exact ha (ht ▸ (mul_comm k.level 2 ▸ hm))

/-- The cutoff follows from the canonical encoded-column law, including
for an arbitrary installed Writer whose encoding is specified by its pull. -/
theorem stationPredictionWriterStock_cut (W : Writer w S P A E θ L C)
    (p : k.Ports) (v : k.Message.E) :
    stationColumnProjection W.R {a | a.1 p ≤ 2*k.level} (W.encoded v) = W.encoded v := by
  let Q := stationColumnProjection W.R {a | a.1 p ≤ 2*k.level}
  obtain ⟨_, z, _, V, hPull, hV⟩ := W.fresh
  have hSame : isometry W.encoded = isometry V := W.encodedPull.symm.trans hPull
  have hAdj : Q.adjoint = Q := (stationColumnProjection_selfAdjoint W.R _).adjoint_eq
  have hVfix : Q.comp V.toContinuousLinearMap = V.toContinuousLinearMap := by
    apply onTotal (basisTotal (stationRegisterBasis k.Data))
    intro i
    rw [stationRegisterBasis_ket]
    change Q (V (ket i)) = V (ket i)
    apply eqByTotal (stationColumns_total W.R)
    rintro ⟨⟨a,y⟩, u⟩
    rw [← ContinuousLinearMap.adjoint_inner_left, hAdj]
    change ⟪stationColumnProjection W.R _ (W.R.V (a,y) u), V (ket i)⟫_ℂ =
      ⟪W.R.V (a,y) u, V (ket i)⟫_ℂ
    rw [stationColumnProjection_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs with hp
    · rfl
    · rw [inner_zero_left, hV i (a,y) u]
      simp only [stationWriterStock_letter_zero p a hp, Complex.ofReal_zero, mul_zero,
        Finset.sum_const_zero, ite_self]
  let D := Q - 1
  have hDV : D (V v) = 0 := by
    change Q (V v) - V v = 0
    exact sub_eq_zero.mpr (DFunLike.congr_fun hVfix v)
  have hRead := congrArg (fun F : Pull k.Message W.lab.equipment =>
    ⟪v,F (D.adjoint.comp D) v⟫_ℂ) hSame
  change ⟪v, sandwich W.encoded.toContinuousLinearMap (D.adjoint.comp D) v⟫_ℂ =
    ⟪v, sandwich V.toContinuousLinearMap (D.adjoint.comp D) v⟫_ℂ at hRead
  rw [sandwichEntry, sandwichEntry] at hRead
  change ⟪W.encoded v, D.adjoint (D (W.encoded v))⟫_ℂ =
    ⟪V v, D.adjoint (D (V v))⟫_ℂ at hRead
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    hDV, inner_zero_left] at hRead
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hRead)

private theorem stationWriterStock_graph (W : Writer w S P A E θ L C)
    (v : k.Message.E) (j : AxisIndex k.Ports) :
    Graph (W.letterMoments.quad j).operator (W.encoded v)
      (stationBoundedQuadrature W.R (2*k.level) j (W.encoded v)) := by
  let Q := stationColumnProjection W.R {a | a.1 j.1 ≤ 2*k.level}
  let B := stationBoundedQuadrature W.R (2*k.level) j
  have h := stationGraph_onTotal (A := W.letterMoments.quad j) (stationColumns_total W.R)
    Q (B.comp Q) ?_ (W.encoded v)
  · change Graph _ (Q (W.encoded v)) (B (Q (W.encoded v))) at h
    rwa [show Q (W.encoded v) = W.encoded v from stationPredictionWriterStock_cut W j.1 v] at h
  · rintro ⟨⟨a,y⟩,u⟩
    change Graph _ (stationColumnProjection W.R _ (W.R.V (a,y) u))
      (B (stationColumnProjection W.R _ (W.R.V (a,y) u)))
    rw [stationColumnProjection_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs with hp
    · change Graph _ (W.R.V (a,y) u) (stationBoundedQuadrature W.R _ j (W.R.V (a,y) u))
      rw [stationBoundedQuadrature_apply, ite_eq_left hp]
      exact W.letterMoments.ladder j a y u
    · rw [map_zero]
      exact graphMem.mpr ((W.letterMoments.quad j).operator.graph.zero_mem)

def stationWriterPrefixEquipment (W : Writer w S P A E θ L C) (j : AxisIndex k.Ports) : Op W.lab.H :=
  W.lab.split.right.pull (stationBoundedQuadrature W.R (2*k.level) j)

def stationWriterPrefixCut (W : Writer w S P A E θ L C) (i : k.Ports) : Op W.lab.H :=
  W.lab.split.right.pull (stationColumnProjection W.R {a | a.1 i ≤ 2*k.level})

theorem stationPredictionWriterStock (W : Writer w S P A E θ L C) (F : Sectors x.H)
    (hF : x.F = F.fock c.hbar) (v : k.Message.E) (hv : ‖v‖ = 1) :
    Nonempty (StationPrefixMoments (stationPrefixOrbit W.lab) (stationWriterPrefixEquipment W)
      Set.univ (W.lab.split.pair x.o (W.encoded v))
      (fun f g => 2 * (pairAmp f g).re) (2*(k.level : ℝ)+1)) ∧
      ∀ p, stationWriterPrefixCut W p (W.lab.split.pair x.o (W.encoded v)) =
        W.lab.split.pair x.o (W.encoded v) := by
  let e := W.encoded v
  have he : ⟪e,e⟫_ℂ = 1 := by
    rw [W.encoded.inner_map_map, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow]
  have ho : x.o = F.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hoi : ⟪x.o,x.o⟫_ℂ = 1 := by rw [ho]; exact F.vac_unit
  obtain ⟨q,hq,hqc,hqv⟩ := stationSharp_letterCovariance W.letterMoments v hv
  have hqEq (j : AxisIndex k.Ports) : stationBoundedQuadrature W.R (2*k.level) j e = q j :=
    QG.Spectral.graphUnique (stationWriterStock_graph W v j) (hq j)
  have hB (j : AxisIndex k.Ports) :
      stationWriterPrefixEquipment W j (W.lab.split.pair x.o e) = W.lab.split.pair x.o (q j) := by
    rw [stationWriterPrefixEquipment, W.lab.split.second, hqEq]
  obtain ⟨p,hp,hpc,hpv⟩ := stationVacuumQuadratures w F hF (fun f : {f : Amp // Amplitude f} => f.val)
    (fun f => f.property)
  let z (f : Amp) : W.lab.H.E :=
    if hf : Amplitude f then W.lab.split.pair (p ⟨f,hf⟩) e else 0
  refine ⟨⟨⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro f hf
    rw [show z f = _ from dite_eq_left hf]
    exact stationLift_pair_derivative w W.lab hf e (hp ⟨f,hf⟩)
  · intro f hf
    rw [show z f = _ from dite_eq_left hf, W.lab.split.inner, hpc ⟨f,hf⟩, zero_mul]
  · intro f g hf hg
    rw [show z f = _ from dite_eq_left hf, show z g = _ from dite_eq_left hg,
      W.lab.split.inner, he, mul_one, hpv ⟨f,hf⟩ ⟨g,hg⟩]
  · intro j _
    rw [hB, W.lab.split.inner, hqc, mul_zero]
  · intro f j hf _
    rw [show z f = _ from dite_eq_left hf, hB, W.lab.split.inner, hqc, mul_zero, Complex.zero_re]
  · intro j l _ _
    rw [hB, hB, W.lab.split.inner, hoi, one_mul, hqv]
    by_cases h : j = l <;> simp [h]
  · intro p
    rw [stationWriterPrefixCut, W.lab.split.second, stationPredictionWriterStock_cut]

end QG.Scalar.Measurements.Stations
