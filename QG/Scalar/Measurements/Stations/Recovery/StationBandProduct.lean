import QG.Scalar.Measurements.Stations.Writing.StationBandCommand
import QG.Scalar.Measurements.Stations.Writing.StationCopyRapid
import QG.Scalar.Measurements.Stations.Writing.StationCopyEvolution
import QG.Scalar.Measurements.Stations.Writing.StationCopyProduct
import QG.Scalar.Measurements.Stations.Writing.StationCopyRecords
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentSum

/-! The ordinary comparison with one full vacuum word for each band. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {K Y : Hilbert}
  {ι α : Type} [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient}
  [∀ i, CompleteSpace (Z i)]

/-- Both equations use the original time paths. The product of installed
unitaries acts on the common carrier. The equipment fold uses a fresh
vacuum on every band and keeps all spectator and record legs. -/
def StationBandProduct (R : Split x.H K Y) (P : StationCopies x Z)
    (row : α → ι) (G : ℝ → Op Y) (F : α → ℝ → Op Y) (a b C δ : ℝ) : Prop :=
  ∃ (U : ℝ → Unitary Y Y) (V : α → ℝ → Unitary Y Y),
    (∀ v, U a v = v) ∧ (∀ i v, V i a v = v) ∧
    (∀ s v, HasDerivAt (fun t => U t v) (G s (U s v)) s) ∧
    (∀ i s v, HasDerivAt (fun t => V i t v) (F i s (V i s v)) s) ∧
    ∀ t ∈ Icc a b, let l := (Finset.univ : Finset α).toList
      StationWeylCost (originalSectors x) R (unitaryOp (U t)) C ∧
      StationColumnChange x R ((P.common.install R).left.pull (unitaryOp (U t)))
        (l.map (fun i => ((P.own (row i)).install R).left.pull (unitaryOp (V i t)))).prod (δ/2) ∧
      ∀ E : Op K, ‖E‖ ≤ 1 →
        ‖stationVacuum x R (sandwich (unitaryOp (U t)) (R.right.pull E)) -
          l.foldl (fun B i => stationVacuum x R (sandwich (unitaryOp (V i t)) (R.right.pull B))) E‖
          ≤ δ

/-- Group all dates on one band before applying commutation. No
commutation or time separation within a band is needed. -/
theorem stationBandProduct {M H : ℝ} (hM : 0 < M) (hH : 0 < H) (d : ℕ)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {K Y : Hilbert}
      (R : Split x.H K Y) {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient}
      [∀ i, CompleteSpace (Z i)] (P : StationCopies x Z)
      {α β : Type} [Fintype α] [Fintype β] (row : α → ι), Function.Injective row →
      ∀ (G : α × β → ℝ → Op Y) (B D : α × β → ℝ),
      (∀ i, StationBandCommand x R (Z (row i.1)) N M (η N) (G i) (B i) (D i)) →
      (∑ i, (B i + D i)) ≤ H*(N:ℝ)^d →
      (∀ i j, i ≠ j → ∀ k l s t, StationEquipmentApart R (G (i,k) s) (G (j,l) t)) →
      ∀ a b : ℝ, b-a ≤ H →
      StationBandProduct R P row (fun s => ∑ i, G i s)
        (fun i s => ∑ k, G (i,k) s) a b (H^2*(N:ℝ)^d) (δ N) := by
  obtain ⟨ε,hε,he,hevol⟩ := stationBandEvolution hM hη hr
  obtain ⟨δ,hδ,hd,hbound⟩ := stationCopyRapid hH d hε he
  refine ⟨δ,hδ,hd,?_⟩
  filter_upwards [hevol,hbound] with N hevolN hN
  intro c x K Y R ι Z _ P α β _ _ row hinj G B D hG hsum heq a b hab
  let F (i : α) (s : ℝ) := ∑ k, G (i,k) s
  let M₀ (i : α) := ∑ k, B (i,k)
  have hB (i) := (norm_nonneg _).trans ((hG i).bound a)
  have hD (i) := ((hG i).cost a).1
  have hF (i : α) (s : ℝ) : (F i s).adjoint = - F i s := by
    simp only [F,map_sum,fun k => (hG (i,k)).skew s,Finset.sum_neg_distrib]
  have hM₀ (i : α) (s : ℝ) : ‖F i s‖ ≤ M₀ i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hG (i,k)).bound s)
  have hc (i : α) (v : Y.E) : Continuous (fun s => F i s v) := by
    simp only [F,sum_apply]
    exact continuous_finsetSum _ (fun k _ => (hG (i,k)).strong v)
  have heq' (i j : α) (hij : i ≠ j) (s t : ℝ) :
      StationEquipmentApart R (F i s) (F j t) :=
    StationEquipmentApart.sum x.o (Cutoffs.vacuumNorm x.D) (fun k l => heq i j hij k l s t)
  obtain ⟨U,W,hu,hw,hU,hW,hchange⟩ := hevolN R P (row ∘ Prod.fst) G B D hG a
  have hDrive (s : ℝ) :
      stationCopyDrive R (P.own ∘ (row ∘ Prod.fst)) (fun i => G i s) =
      stationCopyDrive R (P.own ∘ row) (fun i => F i s) := by
    simp only [stationCopyDrive,F,Fintype.sum_prod_type,map_sum,Function.comp_apply]
  obtain ⟨V,hv,hV,hprod⟩ := P.evolution R row hinj F M₀ hF hM₀ hc heq' a W hw
    (fun s v => by rw [← hDrive]; exact hW s v)
  refine ⟨U,V,hu,hv,hU,hV,?_⟩
  intro t ht l
  have hta := sub_nonneg.mpr ht.1
  have htH := (sub_le_sub_right ht.2 a).trans hab
  obtain ⟨hC,hΔ,hz⟩ := hchange t ht.1
  have hT := hN B D hB hD hsum (t-a) hta htH
  have hDsum : (∑ i, D i) ≤ H*(N:ℝ)^d :=
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hB i)).trans hsum
  have hC' : (t-a)*(∑ i, D i) ≤ H^2*(N:ℝ)^d :=
    (mul_le_mul htH hDsum (Finset.sum_nonneg (fun i _ => hD i)) hH.le).trans_eq (by ring)
  refine ⟨hC.mono hC',?_,?_⟩
  · rw [← hprod]
    exact hΔ.mono (by linarith only [hT])
  · intro E hE
    rw [← P.product R row hinj l (Finset.nodup_toList _) (fun i => unitaryOp (V i t)) E,
      ← hprod]
    exact (P.common.test R (U t) (W t) hΔ.1 hz E hE).trans hT

end QG.Scalar.Measurements.Stations
