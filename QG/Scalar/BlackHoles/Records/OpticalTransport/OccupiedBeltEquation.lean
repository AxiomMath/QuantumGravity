import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPropagationGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedFreeGraph
import QG.Scalar.BlackHoles.Records.OpticalTransport.PhysicalBeltLeg

/-! The occupied moving-date equation on the true free Fock graph. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Scalar.Geometry (amplitudeSpace)
open QG.Canonical.RelayBank
open QG.Canonical.BH.Driven (Refinement)

variable {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}

/-- A physical belt leg in the harmonic that the schedule assigned to its port. -/
def occupiedBeltLeg (c : Constants) (H : Harmonics) (L : Route t) (hR : 0 < R)
    (u : t.Port) (q : ℝ) : amplitudeSpace :=
  physicalBeltSynthesis c H (t.lineAt u) L.light (beltPacket L hR u q)

/-- The true frequency component omitted by the finite optical compression. -/
def occupiedBeltLeak (c : Constants) (H : Harmonics) (L : Route t) (hR : 0 < R)
    (u : t.Port) (q : ℝ) : amplitudeSpace :=
  let v := beltPacket L hR u q
  physicalBeltFrequency c H (t.lineAt u) L.light v -
    physicalBeltSynthesis c H (t.lineAt u) L.light (L.light.H v)

/-- Simultaneous in-flight legs, with repetitions allowed, in the original
realized Fock space. The wave function is the normalized symmetrizer applied
to the ordered product. -/
def occupiedBeltColumn (x : Realized c) (H : Harmonics) (L : Route t) (hR : 0 < R)
    {n : ℕ} (u : Fin n → t.Port) (q : ℝ) : x.H.E :=
  occupiedProduct x n (fun j => occupiedBeltLeg c H L hR (u j) q)

set_option maxHeartbeats 800000 in
/-- Lift the installed moving-date equation on each leg. The energy is the
true free Fock graph in units of `c.mass`. The optical term includes the
actual belt generator and each leg's carrier subtraction. The residual norm
pays the sum of the finite-date errors and omitted free-frequency norms. -/
theorem occupiedBeltColumn_equation (G : Belt x H L δ) (hR : 0 < R)
    {n : ℕ} (u : Fin n → t.Port) (q : ℝ) (e : Fin n → (Dits L.light.n).E)
    (he : ∀ j, let v := beltPacket L hR (u j) q
      HasDerivAt (beltPacket L hR (u j))
        (-Complex.I • (L.light.H v + G.generator q v - price t (u j) • v) + e j) q) :
    let v := fun j => occupiedBeltLeg c H L hR (u j) q
    let S := fun j => physicalBeltSynthesis c H (t.lineAt (u j)) L.light
    let a := fun j => S j (G.generator q (beltPacket L hR (u j) q) -
      price t (u j) • beltPacket L hR (u j) q)
    let K := ∑ j, occupiedProduct x n (Function.update v j (a j))
    ∃ A r : x.H.E,
      Graph x.F.energy.operator (occupiedBeltColumn x H L hR u q) (c.mass • A) ∧
      HasDerivAt (occupiedBeltColumn x H L hR u) (-Complex.I • (A + K) + r) q ∧
      ‖r‖ ≤ ∑ j, (‖e j‖ + ‖occupiedBeltLeak c H L hR (u j) q‖) := by
  dsimp only
  let J := occupiedProduct x n
  let p j := beltPacket L hR (u j) q
  let S j := physicalBeltSynthesis c H (t.lineAt (u j)) L.light
  let W j := physicalBeltFrequency c H (t.lineAt (u j)) L.light (p j)
  let v j := occupiedBeltLeg c H L hR (u j) q
  let a j := S j (G.generator q (p j) - price t (u j) • p j)
  let E j := S j (e j) + Complex.I • occupiedBeltLeak c H L hR (u j) q
  let A := ∑ j, J (Function.update v j (W j))
  let K := ∑ j, J (Function.update v j (a j))
  let r := ∑ j, J (Function.update v j (E j))
  have hd (j : Fin n) : HasDerivAt (occupiedBeltLeg c H L hR (u j))
      (-Complex.I • (W j + a j) + E j) q := by
    have h := (((S j).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt q (he j)
    convert h using 1
    · rfl
    · change _ = S j (-Complex.I • (L.light.H (p j) + G.generator q (p j) -
        price t (u j) • p j) + e j)
      rw [map_add, map_smul]
      change -Complex.I • (W j + a j) + (S j (e j) + Complex.I • (W j - S j (L.light.H (p j)))) = _
      rw [show L.light.H (p j) + G.generator q (p j) - price t (u j) • p j =
        L.light.H (p j) + (G.generator q (p j) - price t (u j) • p j) by abel,
        map_add]
      change -Complex.I • (W j + a j) + (S j (e j) + Complex.I • (W j - S j (L.light.H (p j)))) =
        -Complex.I • (S j (L.light.H (p j)) + a j) + S j (e j)
      simp only [smul_add, smul_sub, neg_smul]
      abel
  have hn (j : Fin n) : ‖v j‖ ≤ 1 :=
    ((S j).norm_map (p j)).trans_le (beltPacket_norm_le L hR (u j) q)
  obtain ⟨hder, hres⟩ := occupiedProduct_derivative x hd hn
  refine ⟨A, r, ?_, ?_, ?_⟩
  · have hgraph := occupiedProduct_energy_graph x v (fun j => c.mass • W j)
      (fun j => physicalBeltEnergy_rep c H (t.lineAt (u j)) L.light (p j))
    rw [show (∑ j, J (Function.update v j (c.mass • W j))) = c.mass • A by
      simp only [A, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => J.map_update_smul v j (c.mass : ℂ) (W j)] at hgraph
    exact hgraph
  · have hd' : (∑ j, J (Function.update v j (W j + a j))) = A + K := by
      simp only [J.map_update_add, Finset.sum_add_distrib, A, K]
    change HasDerivAt (occupiedBeltColumn x H L hR u)
      (-Complex.I • (∑ j, J (Function.update v j (W j + a j))) + r) q at hder
    exact hd' ▸ hder
  · refine hres.trans (Finset.sum_le_sum fun j _ => ?_)
    change ‖E j‖ ≤ _
    calc
      ‖E j‖ ≤ ‖S j (e j)‖ + ‖Complex.I • occupiedBeltLeak c H L hR (u j) q‖ :=
        norm_add_le _ _
      _ = _ := by rw [(S j).norm_map, norm_smul, Complex.norm_I, one_mul]

end QG.Scalar.Records
