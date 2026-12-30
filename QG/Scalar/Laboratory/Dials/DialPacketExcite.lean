import QG.Scalar.Laboratory.Dials.DialPacketDensity
import QG.Scalar.Laboratory.Dials.DialPacketInsertion

/-! Exact sector insertion after drawing the original finite total-number cut. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Microscopic
open private dropSlot_quasiMeasurePreserving from QG.Scalar.Laboratory.Dials.DialVacuumExcitation

variable {c : Constants} {x : Realized c}

private def dialInsertCut (e f : Amp) (N : ℕ) : ∀ n, Sector n
  | 0 => 0
  | n + 1 => if n ≤ N then dialInsertSector e f n else 0

private theorem dialInsertCut_vector {e f : Amp} (he : Amplitude e) (hf : Amplitude f) (N : ℕ) :
    ∃ v : x.H.E, ∀ n, x.F.wave n v =ᵐ[volume] dialInsertCut e f N n := by
  apply (visitSectors x).full
  · intro n
    cases n with
    | zero => exact Fields.empty_sector 0
    | succ n =>
      by_cases h : n ≤ N
      · simpa only [dialInsertCut, ite_eq_left h] using dialInsertSector_valid he hf n
      · simp only [dialInsertCut, ite_eq_right h]
        exact Fields.empty_sector _
  · apply summable_of_ne_finset_zero (s := Finset.range (N+2))
    intro n hn
    cases n with
    | zero => simp [dialInsertCut, sectorInner]
    | succ n =>
      have hn' : ¬ n ≤ N := by simp only [Finset.mem_range] at hn; omega
      simp [dialInsertCut, hn', sectorInner]

/-- The coherent identity for the same occupied column fixes its exact
wave after finite total-number truncation of the zero-column vector. -/
theorem dialTruncatedCoherent_excite {e f : Amp} (he : Amplitude e) (hf : Amplitude f)
    (N : ℕ) (u : x.H.E)
    (hSymbol : ∀ g, Amplitude g →
      ⟪(visitSectors x).expVec g, u⟫_ℂ =
        pairAmp g e * ⟪(visitSectors x).expVec g, dialTruncatedCoherent x N f⟫_ℂ) :
    excite x e (dialTruncatedCoherent x N f) u := by
  let S := visitSectors x
  obtain ⟨v, hv⟩ := dialInsertCut_vector (x := x) he hf N
  have hEq : u = v := by
    have ht : Total (fun f : {f : Amp // Amplitude f} => S.expVec f.val) := by
      rw [totalSpan, show Set.range (fun f : {f : Amp // Amplitude f} => S.expVec f.val) =
        S.expVec '' {f | Amplitude f} from by
        ext v
        exact ⟨fun ⟨f, hv⟩ => ⟨f.val, f.property, hv⟩, fun ⟨f, hf, hv⟩ => ⟨⟨f, hf⟩, hv⟩⟩]
      exact S.expVec_total
    apply eqByTotal ht
    rintro ⟨g, hg⟩
    change ⟪S.expVec g, u⟫_ℂ = ⟪S.expVec g, v⟫_ℂ
    rw [hSymbol g hg]
    let A (n : ℕ) := sectorInner (S.wave n (S.expVec g)) (S.wave n v)
    let B (n : ℕ) := sectorInner (S.wave n (S.expVec g))
      (S.wave n (dialTruncatedCoherent x N f))
    have hA : HasSum A ⟪S.expVec g, v⟫_ℂ := S.inner _ _
    have hB : HasSum B ⟪S.expVec g, dialTruncatedCoherent x N f⟫_ℂ := S.inner _ _
    have hZero : A 0 = 0 := by
      change sectorInner (S.wave 0 (S.expVec g)) (x.F.wave 0 v) = 0
      rw [sectorInner_congr (S.exponential hg 0) (hv 0)]
      simp [dialInsertCut, sectorInner]
    have hStep (n : ℕ) : A (n+1) = pairAmp g e * B n := by
      change sectorInner (S.wave (n+1) (S.expVec g)) (x.F.wave (n+1) v) =
        pairAmp g e * sectorInner (S.wave n (S.expVec g))
          (x.F.wave n (dialTruncatedCoherent x N f))
      rw [sectorInner_congr (S.exponential hg _) (hv (n+1)),
        sectorInner_congr (S.exponential hg _) (dialTruncatedCoherent_wave x N n hf)]
      simp only [dialInsertCut]
      split_ifs
      · exact dialInsertSector_pair he hf hg n
      · simp [sectorInner]
    rw [← hA.tsum_eq, hA.summable.tsum_eq_zero_add, hZero, zero_add,
      ← hB.tsum_eq, ← tsum_mul_left]
    exact tsum_congr (fun n => (hStep n).symm)
  rw [hEq]
  refine ⟨hv 0, ?_⟩
  intro n
  have hcut : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1),
      x.F.wave n (dialTruncatedCoherent x N f) (k ∘ i.succAbove) =
        (if n ≤ N then exponentialSector f n else 0) (k ∘ i.succAbove) := by
    apply ae_all_iff.mpr
    intro i
    exact (dropSlot_quasiMeasurePreserving n i).ae (dialTruncatedCoherent_wave x N n hf)
  filter_upwards [hv (n+1), hcut] with k hk hcut a
  rw [hk]
  simp only [hcut, dialInsertCut]
  split_ifs
  · exact dialInsertSector_formula e f n k a
  · simp

private theorem dial_excite_zero (e : Amp) : excite x e 0 0 := by
  let S := visitSectors x
  refine ⟨Fields.wave_zero S 0, ?_⟩
  intro n
  have hz : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1),
      x.F.wave n 0 (k ∘ i.succAbove) = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (dropSlot_quasiMeasurePreserving n i).ae (Fields.wave_zero S n)
  filter_upwards [Fields.wave_zero S (n+1), hz] with k hk hz a
  change x.F.wave (n+1) 0 k a = _
  rw [show x.F.wave (n+1) 0 k = 0 from hk]
  simp [hz]

private theorem dial_excite_add {e : Amp} {v v' u u' : x.H.E}
    (h : excite x e v u) (h' : excite x e v' u') : excite x e (v+v') (u+u') := by
  let S := visitSectors x
  have hz : x.F.wave 0 (u+u') =ᵐ[volume] x.F.wave 0 u + x.F.wave 0 u' := S.wave_add 0 u u'
  refine ⟨hz.trans (by simpa using h.1.add h'.1), ?_⟩
  intro n
  have hDrop : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1),
      x.F.wave n (v+v') (k ∘ i.succAbove) =
        (x.F.wave n v + x.F.wave n v') (k ∘ i.succAbove) := by
    apply ae_all_iff.mpr
    intro i
    exact (dropSlot_quasiMeasurePreserving n i).ae (S.wave_add n v v')
  filter_upwards [S.wave_add (n+1) u u', h.2 n, h'.2 n, hDrop] with k hk hu hu' hDrop a
  change x.F.wave (n+1) (u+u') k = (x.F.wave (n+1) u + x.F.wave (n+1) u') k at hk
  rw [hk, Pi.add_apply, Pi.add_apply, hu, hu']
  simp only [hDrop, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dial_excite_smul {e : Amp} {v u : x.H.E} (h : excite x e v u) (z : ℂ) :
    excite x e (z • v) (z • u) := by
  let S := visitSectors x
  have hz : x.F.wave 0 (z • u) =ᵐ[volume] z • x.F.wave 0 u := S.wave_smul 0 z u
  refine ⟨hz.trans (by simpa using h.1.const_smul z), ?_⟩
  intro n
  have hDrop : ∀ᵐ k : Shell (n+1) ∂volume, ∀ i : Fin (n+1),
      x.F.wave n (z • v) (k ∘ i.succAbove) =
        (z • x.F.wave n v) (k ∘ i.succAbove) := by
    apply ae_all_iff.mpr
    intro i
    exact (dropSlot_quasiMeasurePreserving n i).ae (S.wave_smul n z v)
  filter_upwards [S.wave_smul (n+1) z u, h.2 n, hDrop] with k hk hu hDrop a
  change x.F.wave (n+1) (z • u) k = (z • x.F.wave (n+1) u) k at hk
  rw [hk, Pi.smul_apply, Pi.smul_apply, hu]
  simp only [hDrop, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The coherent insertion identity extends along the linear packet span
with respect to the literal physical wave formula. -/
theorem dialPhysicalPacketSpace_excite {ι : Type} (e : ι → Amp)
    {g : Amp} (hg : Amplitude g) (A : Op x.H)
    (hSymbol : ∀ v ∈ dialPacketGenerators x e, ∀ f, Amplitude f →
      ⟪(visitSectors x).expVec f, A v⟫_ℂ = pairAmp f g * ⟪(visitSectors x).expVec f, v⟫_ℂ)
    (v : x.H.E) (hv : v ∈ dialPhysicalPacketSpace x e) : excite x g v (A v) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨N, f, hf, rfl⟩ := hv
    exact dialTruncatedCoherent_excite hg f.val.property N _ (hSymbol _ ⟨N, f, hf, rfl⟩)
  | zero => rw [map_zero]; exact dial_excite_zero g
  | add v w _ _ hv hw => rw [map_add]; exact dial_excite_add hv hw
  | smul z v _ h => rw [map_smul]; exact dial_excite_smul h z

end QG.Scalar.Laboratory
