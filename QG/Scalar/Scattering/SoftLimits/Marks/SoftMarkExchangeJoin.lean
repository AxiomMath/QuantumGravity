import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeRaw
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchangeLimit

/-! The routed exchange estimate in the physical coordinates of the terminal join. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift

theorem SoftMarkExchange.joined (A : SoftMarkExchange) {c : Constants} {D : RareGapCut} {B : ℝ}
    {a t s d : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {u : ℕ → Sector 2} {χ : Shell 1 × Shell 2 → ℝ}
    {ρ : Equiv.Perm (Fin 3)} {η : Equiv.Perm (Fin 4)} (τ : Equiv.Perm (Fin 2))
    (hroute : ∀ (q : Shell 2) (k p : Space3),
      let x := Fin.append q (![k] : Shell 1) ∘ ρ
      x 0 = (q ∘ τ) 0 ∧ fastTreeDaughters x p ∘ η =
        Fin.insertNth (2 : Fin 4) k
          (A.post (q ∘ τ) (if A.turn then (q ∘ τ) 0-p else p)))
    (hF : SoftMarkSum (fun j => A.row c (a j))
      (fun j => A.sample c D B j (a j) (t j) (s j) (d j) (u j) χ)) :
    SoftMarkJoined c D B a s d A.join ρ η (fun x => χ (x.1,x.2 ∘ τ)) A.emitter A.output A.spin
      (fun j => softMarkSplitValue c D A.split A.order A.pair A.input j (a j) (t j) (u j)) := by
  let x' (x : Shell 1 × Shell 2) : Shell 1 × Shell 2 := (x.1, x.2 ∘ τ)
  let p' (x : Shell 1 × Shell 2) (p : Space3) := if A.turn then (x' x).2 0 - p else p
  have hChart (r : ℝ) (x : Shell 1 × Shell 2) (p : Space3) :
      softMarkExit r ρ x 0 = r • (x' x).2 0 ∧
        softMarkPoint r ρ η x p = softMarkInsert r x.1 (A.post (x' x).2 (p' x p)) := by
    have hTail : (![r^6 • x.1 0] : Shell 1) = r^6 • x.1 := by
      funext i
      fin_cases i
      rfl
    have h := hroute (r • x.2) (r^6 • x.1 0) (r • p)
    dsimp only at h
    rw [hTail] at h
    have hTransfer : (if A.turn then ((r • x.2) ∘ τ) 0 - r • p else r • p) = r • p' x p := by
      change (if A.turn then r • (x' x).2 0 - r • p else r • p) = r • p' x p
      rw [← smul_sub]
      unfold p'
      split <;> rfl
    rw [hTransfer] at h
    refine ⟨h.1, ?_⟩
    change fastTreeDaughters (softMarkExit r ρ x) (r • p) ∘ η = _
    rw [show softMarkExit r ρ x = Fin.append (r • x.2) (r^6 • x.1) ∘ ρ from rfl, h.2]
    change Fin.insertNth (α := fun _ => Space3) (2 : Fin 4) (r^6 • x.1 0)
      (A.post (r • (x' x).2) (r • p' x p)) = _
    rw [A.post_smul]
    rfl
  have hTurn (x : Shell 1 × Shell 2) (p : Space3) :
      (softMarkTurn A.turn (x' x).2 (p' x p)).1 = p := by
    dsimp only [softMarkTurn, p']
    cases A.turn
    · rfl
    · exact sub_sub_cancel _ _
  unfold SoftMarkJoined
  refine (hF.relabel τ A.turn).congr (.of_forall fun j => ?_) ?_
  · funext x p
    change A.row c (a j) (x' x) (p' x p) = softMarkSlot c (softMarkPoint (a j) ρ η x p)
    rw [(hChart (a j) x p).2, softMarkSlot_insert]
    rfl
  · filter_upwards [ha.eventually self_mem_nhdsWithin] with j hj
    funext x p z
    change A.sample c D B j (a j) (t j) (s j) (d j) (u j) χ (x' x) (p' x p) z = _
    rw [A.raw c D B j (show 0 < a j from hj), hTurn,
      ← (hChart (a j) x p).1, ← (hChart (a j) x p).2]

end QG.Scalar.Scattering
