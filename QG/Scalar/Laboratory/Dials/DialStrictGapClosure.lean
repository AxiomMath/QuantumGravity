import QG.Scalar.Laboratory.Dials.DialStrictGapSector
import QG.Scalar.Laboratory.Dials.DialRadialSmoothRange
import QG.Scalar.Laboratory.Dials.DialRadialStrongLimit

/-! Strict-gap density for the original sharp-energy zero-clock packet core. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private AmbientSector sectorRep sectorInner_rep from QG.Boson.Completion

private theorem dialFockSectorRead_inner {H : Hilbert} (s : Sectors H) (n : ℕ) (v u : H.E) :
    ⟪dialFockSectorRead s n v, dialFockSectorRead s n u⟫_ℂ = sectorInner (s.wave n v) (s.wave n u) := by
  change ⟪(dialFockSectorRead s n v : AmbientSector n), (dialFockSectorRead s n u : AmbientSector n)⟫_ℂ = _
  rw [← sectorInner_rep]
  exact sectorInner_congr (dialFockSectorRead_rep s n v) (dialFockSectorRead_rep s n u)

variable {c : Constants} (x : Realized c) {ι : Type} [Fintype ι] (e : ι → Amp)

/-- The finite-packet vectors in the original zero-clock span fixed by the physical energy projection. -/
def dialCappedPhysicalPacketSpace (D : ℝ) : Submodule ℂ x.H.E :=
  dialPhysicalPacketSpace x e ⊓
    (x.F.energy.P (Iic D) - ContinuousLinearMap.id ℂ x.H.E).toLinearMap.ker

/-- For a fixed strict gap, every zero-clock vector below the inner sharp
cut belongs to the Hilbert norm closure of original packets below the outer
sharp cut, with no particle-number restriction on the input. -/
theorem dialCappedPhysicalPacketSpace_closure_of_strictGap (he : ∀ i, Annular (e i))
    {d D : ℝ} (hGap : d < D) (v : x.H.E)
    (hv : v ∈ dialOrthogonalCoherentSpan (visitSectors x) e)
    (hCut : x.F.energy.P (Iic d) v = v) :
    v ∈ (dialCappedPhysicalPacketSpace x e D).topologicalClosure := by
  classical
  let Z := dialCappedPhysicalPacketSpace x e D
  let s := visitSectors x
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro u hu
  apply inner_eq_zero_symm.mp
  have hSector (n : ℕ) : sectorInner (s.wave n u) (s.wave n v) = 0 := by
    choose lo hi hlo hhi hAnn using fun i => (he i).2.2
    let R := ∑ i, max 0 (hi i)
    have hR (i : ι) : hi i ≤ R := (le_max_right _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (hi j)) (Finset.mem_univ i))
    obtain ⟨δ, hδ, m, hTopR, hTop, hD⟩ := exists_dialStrictGrid c.quantum hGap n R
    let a := dialGridLower (m := m) δ
    let b := dialGridUpper (m := m) δ
    let t := dialGridBlocks c.hbar d δ m n
    let J := (i : Fin m) → Finset (dialRadialPackets (a i) (b i))
    choose C M hNorm hFin hSmooth hPair hLim using
      fun i : Fin m => exists_dialRadial_smoothers (a i) (b i) e (fun j => (he j).1)
    have hEval (i : Fin m) : Tendsto (fun j : J => j i) atTop atTop := by
      apply tendsto_atTop.mpr
      intro p
      let j : J := fun k => if h : k = i then h.symm ▸ p else ∅
      have hj : j i = p := dite_eq_left rfl
      filter_upwards [eventually_ge_atTop j] with q hq
      rw [← hj]
      exact hq i
    have hC (i : Fin m) : 0 ≤ C i := (norm_nonneg (M i ∅)).trans (hNorm i ∅)
    have hReach (j : ι) : ∀ᵐ k : Space3 ∂volume, (m : ℝ) * δ ≤ ‖k‖ → e j k = 0 :=
      Eventually.of_forall fun k hk =>
        hAnn j k (fun hm => (lt_of_le_of_lt hm.2 ((hR j).trans_lt hTopR)).not_ge hk)
    let A (q : J) := dialRadialAssembly a b (fun i => M i (q i))
    have hSupp : ∀ᵐ k : Shell n ∂volume,
        (∀ p ∈ t, k ∉ univ.pi (fun j => dialRadialBand (a (p j)) (b (p j)))) →
          sectorRep (dialFockSectorRead s n v : AmbientSector n) k = 0 := by
      filter_upwards [(labEnergyCutoff_iff_wave x d v).mp hCut n,
        dialGridBlocks_ae_cover c.quantum hδ m n hTop, dialFockSectorRead_rep s n v]
          with k hOff hCov hRep hOut
      rw [hRep]
      change x.F.wave n v k = 0
      by_cases hIn : (freeTotal c.hbar k).1 ≤ d
      · obtain ⟨p, hp, hpIn⟩ := hCov hIn
        exact (hOut p hp (fun j _ => hpIn j)).elim
      · exact hOff (lt_of_not_ge hIn)
    have hLimSector := dialRadialAssembly_ordered_tendsto (l := (atTop : Filter J)) a b
      (fun i q => M i (q i)) C hC (fun i q => hNorm i (q i))
      (fun i z => (hLim i z).comp (hEval i)) (dialGrid_disjoint hδ m)
      n t (dialFockSectorRead s n v) hSupp
    have hZero (q : J) : ⟪dialFockSectorRead s n u, dialOrderedMap (A q) n
        (dialFockSectorRead s n v)⟫_ℂ = 0 := by
      obtain ⟨W, hWFinite, hW, hRange⟩ := exists_dialGrid_assembly_range hδ m e
        (fun j => (he j).1) hReach (fun i => M i (q i)) (fun i => hFin i (q i))
        (fun i => hSmooth i (q i)) (fun i => hPair i (q i))
      let : Module.Finite ℂ W := hWFinite
      obtain ⟨w, hw, hCap, hZero, hWave⟩ := exists_dialStrictGap_mappedSector x e
        hδ hTop hD (fun i => M i (q i)) W (fun j => (he j).1) hW hRange v hv hCut
      have hwZ : w ∈ Z := ⟨hw, sub_eq_zero.mpr hCap⟩
      have hUW := (Submodule.mem_orthogonal' _ _).mp hu w hwZ
      change dialFockSectorRead s n w = dialOrderedMap (A q) n (dialFockSectorRead s n v) at hWave
      rw [← hWave, dialFockSectorRead_inner, ← Fields.sector_only_pairing s hZero u]
      exact hUW
    have hLimPair : Tendsto (fun q : J => ⟪dialFockSectorRead s n u,
        dialOrderedMap (A q) n (dialFockSectorRead s n v)⟫_ℂ) atTop
        (𝓝 ⟪dialFockSectorRead s n u, dialFockSectorRead s n v⟫_ℂ) :=
      tendsto_const_nhds.inner hLimSector
    rw [← dialFockSectorRead_inner]
    exact tendsto_nhds_unique hLimPair
      (tendsto_const_nhds.congr' (Eventually.of_forall fun q => (hZero q).symm))
  exact (s.inner u v).unique (by simpa only [hSector] using
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0))

end QG.Scalar.Laboratory
