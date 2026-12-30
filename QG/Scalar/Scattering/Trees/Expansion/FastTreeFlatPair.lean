import QG.Scalar.Scattering.Trees.Expansion.FastTreeEvent
import QG.Scalar.Scattering.Trees.Expansion.FastTreeOutputChart
import QG.Scalar.Scattering.Trees.Expansion.FastTreeIterated

/-! A fixed-spin branch pairing in the terminal linear chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields

private theorem flatPair_total_perm {n : ℕ} (p : Shell n) (σ : Equiv.Perm (Fin n)) :
    (total (p ∘ σ)).1 = (total p).1 := by
  simp only [total, Prod.fst_sum, nullVec, Function.comp_apply]
  exact Equiv.sum_comp σ (fun a => ‖p a‖)

private theorem flatPair_energy_image {ι : Type} (C : Finset ι)
    (π : ι → Fin 7) (hπ : Function.Injective π) (neg : Fin 7 → Bool) (k : Shell 4) :
    (∑ i ∈ C, ‖fastTreeMomentum neg (π i) k‖) = fastTreeEnergy (C.image π) k := by
  simp only [fastTreeEnergy, Finset.sum_image hπ.injOn, fastTreeMomentum_norm]

private theorem flatPair_total_energy {n : ℕ} (p : Fin n → Fin 7)
    (hp : Function.Injective p) (neg : Fin 7 → Bool) (k : Shell 4) :
    (total (fastTreePacket neg p k)).1 = fastTreeEnergy (Finset.univ.image p) k := by
  simp only [total, Prod.fst_sum, nullVec, fastTreePacket]
  exact flatPair_energy_image Finset.univ p hp neg k

private theorem flatPair_cis_add (x y : ℝ) : cis x * cis y = cis (x + y) := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem flatPair_cis_conj (x : ℝ) : conj (cis x) = cis (-x) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem flatPair_clock (r r' U C V : ℝ) :
    conj (cis (-(r' * V))) * cis (-((r' - r) * C)) * cis (-(r * U)) =
      cis (r * (C - U) - r' * (C - V)) := by
  rw [flatPair_cis_conj, neg_neg, flatPair_cis_add, flatPair_cis_add]
  congr 1
  ring

/-- A flattened tensor-output branch gives the iterated pairing in the same
chronological chart, with the two laboratory dates and the live-edge cut. -/
theorem FastTreeFlat.pair (c : Constants) (D : RareGapCut)
    (hp : ∀ {H : List FastTreeEvent} {s : Spins 7} {l : Fin 3 → Fin 7},
      FastTreeTrace 7 (Finset.univ.image l) ∅ (H.map FastTreeEvent.node) →
      H.length = 3 → Function.Injective l → s 0 = sc → s 1 = sc →
      (∀ i, s (l i) ≠ sc) → (∀ e ∈ H, e.Even s) → FastTreePresentation H s l)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    (out : Bool) (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G) :
    let r := fun j => if out then (t j).outgoing else (t j).incoming
    let r' := fun j => if out then (t j).incoming else (t j).outgoing
    let U := fun j => cartesian c (rescalePacket (a j) (u j))
    let V := fun j => cartesian c (rescalePacket (a j) (v j))
    ∀ (i : Spins 3) (w : ℕ → Shell 3 → ℂ), (∀ l, i l ≠ sc) →
      FastTreeFlat c D r r' U i w →
      Tendsto (fun j => (∫ k, conj (labTimedSector (r' j) (V j) k i) * w j k) /
        (a j : ℂ)^3) atTop (𝓝 0) := by
  intro r r' U V i w hi hFlat
  obtain ⟨H, s, l, d, C, f, hTrace, hLen, hl, hsi, hs₀, hs₁, hEven, hd, hw, hf⟩ := hFlat
  have hs (j : Fin 3) : s (l j) ≠ sc := by
    have hj : s (l j) = i j := congrFun hsi j
    exact hj ▸ hi j
  obtain ⟨L, π, tS, X, Y, Z, σ, τ, hFit, hπ, hSpin, hIn, hOut, hCons, hProduct⟩ :=
    hp hTrace hLen hl hs₀ hs₁ hs hEven
  let g (k : Shell 4) (b : Fin 7) := fastTreeMomentum L.neg (π b) k
  have hd' (e : FastTreeNode) (he : e ∈ H.map FastTreeEvent.node) (ho : e.fst < e.parent) :
      d = e.fst ∨ d = e.snd := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp he
    exact hd E hE ho
  have hCons' (e : FastTreeNode) (he : e ∈ H.map FastTreeEvent.node) (k : Shell 4) :
      g k e.fst + g k e.snd = g k e.parent := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp he
    exact hCons k E hE
  obtain ⟨E, hE, hChart⟩ := hTrace.chart L.neg π hπ l rfl d hd' hCons'
  have hMomIn (k : Shell 4) :
      fastTreePacket L.neg L.input k ∘ σ = g k ∘ fastTreeStart := by
    change (fun e => fastTreeMomentum L.neg e k) ∘ (L.input ∘ σ) =
      (fun e => fastTreeMomentum L.neg e k) ∘ (π ∘ fastTreeStart)
    rw [hIn]
  have hMomOut (k : Shell 4) :
      fastTreePacket L.neg L.output k ∘ τ = g k ∘ l := by
    change (fun e => fastTreeMomentum L.neg e k) ∘ (L.output ∘ τ) =
      (fun e => fastTreeMomentum L.neg e k) ∘ (π ∘ l)
    rw [hOut]
  have hSpinIn : (tS ∘ L.input) ∘ σ = s ∘ fastTreeStart := by
    rw [Function.comp_assoc, hIn, ← Function.comp_assoc, hSpin]
  have hSpinOut : (tS ∘ L.output) ∘ τ = i := by
    rw [Function.comp_assoc, hOut, ← Function.comp_assoc, hSpin, hsi]
  have hStart : Function.Injective fastTreeStart := by decide
  have hInjIn : Function.Injective L.input :=
    (hIn.symm ▸ hπ.comp hStart).of_comp_right σ.surjective
  have hInjOut : Function.Injective L.output :=
    (hOut.symm ▸ hπ.comp hl).of_comp_right τ.surjective
  have hEnergyIn (k : Shell 4) :
      (total (g k ∘ fastTreeStart)).1 = fastTreeEnergy L.incoming k := by
    rw [← hMomIn, flatPair_total_perm]
    exact flatPair_total_energy L.input hInjIn L.neg k
  have hEnergyOut (k : Shell 4) :
      (total (g k ∘ l)).1 = fastTreeEnergy L.outgoing k := by
    rw [← hMomOut, flatPair_total_perm]
    exact flatPair_total_energy L.output hInjOut L.neg k
  have hEnergyCut (k : Shell 4) : (∑ b ∈ C, ‖g k b‖) = fastTreeEnergy (C.image π) k :=
    flatPair_energy_image C π hπ L.neg k
  have hTrialIn (j : ℕ) (k : Shell 4) :
      fastCubicTrial c σ (rescalePacket (a j) (u j))
        (fastTreePacket L.neg L.input k) (tS ∘ L.input) = U j (g k ∘ fastTreeStart) (s ∘ fastTreeStart) := by
    rw [fastCubicTrial, hMomIn, hSpinIn]
  have hTrialOut (j : ℕ) (k : Shell 4) :
      fastCubicTrial c τ (rescalePacket (a j) (v j))
        (fastTreePacket L.neg L.output k) (tS ∘ L.output) = V j (g k ∘ l) i := by
    rw [fastCubicTrial, hMomOut, hSpinOut]
  let z (j : ℕ) (q : Shell 3) (p : Space3) :=
    conj (labTimedSector (r' j) (V j) q i) * f j q p
  have hz (j : ℕ) (k : Shell 4) :
      z j (E k).1 (E k).2 = L.phase (C.image π) (r j) (r' j) k *
        L.amplitude c (lateShear c).cut D tS X Y Z σ τ j 1 (rescalePacket (a j) (u j))
          (rescalePacket (a j) (v j)) k := by
    rw [hChart]
    change conj (labTimedSector (r' j) (V j) (g k ∘ l) i) * f j (g k ∘ l) (g k d) = _
    rw [hf j (g k) (hCons k), ← hProduct c D j k]
    simp only [labTimedSector, hEnergyIn, hEnergyOut, hEnergyCut, map_mul,
      FastTreeLayout.amplitude, hTrialIn, hTrialOut]
    let K := L.product c (lateShear c).cut D tS X Y Z j 1 k
    let A := U j (g k ∘ fastTreeStart) (s ∘ fastTreeStart)
    let B := conj (V j (g k ∘ l) i)
    let eU := fastTreeEnergy L.incoming k
    let eV := fastTreeEnergy L.outgoing k
    let eC := fastTreeEnergy (C.image π) k
    calc
      _ = (conj (cis (-(r' j * eV))) * cis (-((r' j - r j) * eC)) *
          cis (-(r j * eU))) * (K * A * B) := by ring
      _ = _ := by rw [flatPair_clock]; rfl
  have hLimit := hFit.iterated c (lateShear c).cut D X Y Z σ τ ht ha out
    (C.image π) hard hF hG hu hv E hE z hz
  refine hLimit.congr fun j => ?_
  simp only [z, integral_const_mul, ← hw]

end QG.Scalar.Scattering
