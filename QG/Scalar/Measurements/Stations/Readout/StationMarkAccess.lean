import QG.Scalar.Measurements.Stations.Readout.StationMarkDisks

/-! The displaced disk units give every bounded operator on the selected
occupation factor in the lifted marked algebra. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral QG.Scalar.Records
open QG.Canonical.StationRows QG.Canonical.MarkRead
open QG.Scalar.Evaporation.InstalledArrayFactor (number split_column unit_matrix)
open private left_of_matrix_commutes from QG.Scalar.BlackHoles.Evaporation.Observations.InstalledArrayFactor
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}

def stationMarkAccess (A : Apparatus x) (patch : Fin 5 → Algebra x.H) (Q : Mask) :
    Algebra A.H :=
  liftAlgebra A.split (generated (stationMarkPatchUnion patch Q))

private theorem stationCountSplit_access {H R : Hilbert} {ι : Type} [Countable ι]
    (J : Split (StationCountRegister ι) R H) (z : ι) {M : Algebra H}
    (hM : ∀ a b, J.left.pull (outer (stationCountBasis ι a) (stationCountBasis ι b)) ∈ generated M) :
    Accessible (generated M) J.left.pull := by
  let F := stationSplitColumns J (stationCountBasis ι)
  let S := QG.Scalar.Evaporation.InstalledArrayFactor.split F
  have hp (u : R.E) (v : (StationCountRegister ι).E) : S.pair u v = J.pair v u :=
    DFunLike.congr_fun (onTotal (basisTotal (stationCountBasis ι))
      (T := pairWith (swapLegs S) u) (U := pairWith J u) (fun j => split_column F j u)) v
  have hRight (T : Op (StationCountRegister ι)) : S.right.pull T = J.left.pull T := by
    apply onTotal (pairTotal S)
    rintro ⟨u,v⟩
    change S.right.pull T (S.pair u v) = J.left.pull T (S.pair u v)
    rw [S.second, hp u (T v), hp u v, J.first]
  intro T U hU
  have hc (a b : ι) : Commute U (S.right.pull (outer (number a) (number b))) := by
    rw [hRight]
    exact (hM a b U hU).symm
  obtain ⟨B, rfl⟩ := left_of_matrix_commutes F z U hc
  rw [← hRight]
  exact (split_commute S _ _).symm

private theorem markLabColumns_total {F : Frame w k L axis patch} {P : Apparatus x} {Q : Mask}
    (G : SurvivorMarkFactors F P Q) :
    Total (fun p : ((k.Ports → ℕ) × F.osc.rem.E) × P.equipment.E =>
      P.split.pair (F.column p.1.1 p.1.2) p.2) := by
  let b₁ := stationCountBasis (SurvivorPorts k Q → ℕ)
  let b₂ := stationCountBasis (SurvivorMarkRest k Q)
  let f (p : SurvivorMarkRest k Q × F.osc.rem.E) := G.field.restSplit.pair (b₂ p.1) p.2
  have hf : Total f := pair_left_total (basisTotal b₂) G.field.restSplit
  have hg := pair_left_total hf G.equipment
  have hh := pair_total_of_total G.input (basisTotal b₁) hg
  apply (totalSpan _).mpr
  apply ((totalSpan _).mp hh).mono
  apply Submodule.span_mono
  rintro _ ⟨⟨v,⟨⟨s,u⟩,e⟩⟩,rfl⟩
  let n := (survivorMarkIndex k Q).symm (v,s)
  have h : survivorMarkIndex k Q n = (v,s) := Equiv.apply_symm_apply _ _
  refine ⟨((n,u),e), ?_⟩
  change P.split.pair (F.column n u) e = _
  rw [← G.column n u e]
  change G.input.pair (b₁ (survivorMarkIndex k Q n).1)
    (G.equipment.pair (G.field.restSplit.pair (b₂ (survivorMarkIndex k Q n).2) u) e) = _
  rw [h]

private theorem stationMarkLabMatrix_mem {F : Frame w k L axis patch} {P : Apparatus x} {Q : Mask}
    (G : SurvivorMarkFactors F P Q) (a b : SurvivorPorts k Q → ℕ) :
    G.input.left.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) ∈
      stationMarkAccess P patch Q := by
  let e := survivorMarkIndex k Q
  let a₀ := e.symm (a,0)
  let b₀ := e.symm (b,0)
  have ha : (e a₀).1 = a := congrArg Prod.fst (e.apply_symm_apply (a,0))
  have hb : (e b₀).1 = b := congrArg Prod.fst (e.apply_symm_apply (b,0))
  obtain ⟨X,hX,hAction⟩ := stationMarkMatrix_exists F Q Q (fun _ h => h) a₀ b₀
  have hOp : P.split.left.pull X =
      G.input.left.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) := by
    apply onTotal (markLabColumns_total G)
    rintro ⟨⟨n,u⟩,v⟩
    change P.split.left.pull X (P.split.pair (F.column n u) v) =
      G.input.left.pull (outer (stationCountBasis _ a) (stationCountBasis _ b))
        (P.split.pair (F.column n u) v)
    have hcond : markMatches Q b₀ n ↔ (e n).1 = b := by
      rw [← hb]
      exact ⟨fun h => funext (fun j => h j.val j.property),
        fun h j hj => congrFun h ⟨j,hj⟩⟩
    have ha' : (e (markReplace Q a₀ n)).1 = a := by
      rw [← ha]
      funext j
      change markReplace Q a₀ n j.val = a₀ j.val
      exact ite_eq_left j.property
    have hn' : (e (markReplace Q a₀ n)).2 = (e n).2 := by
      funext j
      change markReplace Q a₀ n j.val = n j.val
      exact ite_eq_right j.property
    rw [P.split.first, hAction, ← G.column n u v, G.input.first, outer,
      InnerProductSpace.rankOne_apply, stationBasis_inner]
    change P.split.pair (if markMatches Q b₀ n then F.column (markReplace Q a₀ n) u else 0) v =
      G.input.pair ((@ite ℂ (b = (e n).1) (Classical.propDecidable _) 1 0) • stationCountBasis _ a)
        (G.equipment.pair (G.field.restSplit.pair (stationCountBasis _ (e n).2) u) v)
    by_cases h : (e n).1 = b
    · rw [ite_eq_left (hcond.mpr h), ite_eq_left h.symm, one_smul,
        ← G.column (markReplace Q a₀ n) u v]
      change G.input.pair (stationCountBasis _ (e (markReplace Q a₀ n)).1)
        (G.equipment.pair (G.field.restSplit.pair (stationCountBasis _ (e (markReplace Q a₀ n)).2) u) v) = _
      rw [ha', hn']
    · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right (Ne.symm h), zero_smul]
      rw [show P.split.pair 0 v = 0 from map_zero (pairWith P.split v),
        show G.input.pair 0 _ = 0 from map_zero (pairWith G.input _)]
  rw [← hOp]
  exact fun T hT => (hT _ (Or.inl ⟨X,hX,rfl⟩)).symm

theorem SurvivorMarkFactors.selected_access {F : Frame w k L axis patch} {P : Apparatus x} {Q : Mask}
    (G : SurvivorMarkFactors F P Q) :
    Accessible (stationMarkAccess P patch Q) G.input.left.pull :=
  stationCountSplit_access G.input 0 (stationMarkLabMatrix_mem G)

theorem SurvivorMarkFactors.inner_access {F : Frame w k L axis patch} {P : Apparatus x} {Q : Mask}
    (G : SurvivorMarkFactors F P Q) {C : Encoder}
    {D : SurvivorRead C k Q} (V : SurvivorLift D G.input) :
    Accessible (stationMarkAccess P patch Q) V.channel.pull := by
  intro X
  rw [V.channel_pull]
  exact G.selected_access _

end QG.Scalar.Measurements.Stations
