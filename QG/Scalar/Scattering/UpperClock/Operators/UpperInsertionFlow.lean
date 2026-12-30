import QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly

/-! The exact upper insertion as a closed canonical flow. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay LogMass RadialGroup Spectral QG.Scalar.Scattering

open private upperEnergyEvent upperEnergy_partition
  from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds
open private upperFullCells_eventually_zero
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellAssembly
open private energy_number_commute
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private lowerClock_derivative_closed
  from QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ} {d : Design c M}
variable (h : FullCollisionCoreBounds p A)
variable {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
variable (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
  (T : Carrier h.fullSignedRealization ϑ width)

private theorem upperEnergy_projection_core (x : Realized c) {E : Set ℝ}
    (hE : MeasurableSet E) {v : x.H.E} (hv : v ∈ collisionCore x) :
    x.F.energy.P E v ∈ collisionCore x := by
  obtain ⟨n, D, hd, hn⟩ := hv
  refine ⟨n, D, ?_, ?_⟩
  · change (x.F.energy.P (Iic D) * x.F.energy.P E) v = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic hE, inter_comm,
      x.F.energy.inter _ _ hE measurableSet_Iic]
    change x.F.energy.P E (x.F.energy.P (Iic D) v) = _
    rw [show x.F.energy.P (Iic D) v = v from hd]
  · change (x.F.number.P (Iic (n : ℝ)) * x.F.energy.P E) v = _
    rw [(energy_number_commute x hE measurableSet_Iic).symm.eq]
    change x.F.energy.P E (x.F.number.P (Iic (n : ℝ)) v) = _
    rw [show x.F.number.P (Iic (n : ℝ)) v = v from hn]

private theorem upperFullGroup_below_projection (s : ℝ) (v : h.fullSignedRealization.H.E) :
    h.fullSignedRealization.F.energy.P (Iio (c.mass * M.B)) ((upperFullGroup h F hc T).U s v) =
      h.fullSignedRealization.F.energy.P (Iio (c.mass * M.B)) v := by
  let P := h.fullSignedRealization.F.energy.P (Iio (c.mass * M.B))
  let U := (upperFullGroup h F hc T).U s
  have hP : P.adjoint = P :=
    (h.fullSignedRealization.F.energy.symm _ measurableSet_Iio).adjoint_eq
  apply ext_inner_left ℂ
  intro z
  change ⟪z, P (U v)⟫_ℂ = ⟪z, P v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, hP]
  calc
    _ = ⟪U (P z), U v⟫_ℂ := by rw [upperFullGroup_fixes_below h F hc T]
    _ = _ := U.inner_map_map _ _

private theorem upperFullGroup_derivative_closed (u y : h.fullSignedRealization.H.E) :
    HasDerivAt (fun s => (upperFullGroup h F hc T).U s u) y 0 ↔
      (u,y) ∈ closure {q : h.fullSignedRealization.H.E × h.fullSignedRealization.H.E |
        q.1 ∈ collisionCore h.fullSignedRealization ∧
          HasDerivAt (fun s => (upperFullGroup h F hc T).U s q.1) q.2 0} := by
  let z := h.fullSignedRealization
  let G := upperFullGroup h F hc T
  let E := upperEnergyEvent c M
  let P (j : ℕ) := z.F.energy.P (E j)
  let D : AddSubmonoid (z.H.E × z.H.E) :=
    { carrier := {q | q.1 ∈ collisionCore z ∧ HasDerivAt (fun s => G.U s q.1) q.2 0}
      zero_mem' := ⟨(collisionCoreSubmodule z).zero_mem, by
        simpa only [Prod.fst_zero, Prod.snd_zero, map_zero] using hasDerivAt_const (0 : ℝ) (0 : z.H.E)⟩
      add_mem' := by
        rintro ⟨a,b⟩ ⟨v,w⟩ ⟨ha,hb⟩ ⟨hv,hw⟩
        exact ⟨(collisionCoreSubmodule z).add_mem ha hv, by
          simpa only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_def] using hb.add hw⟩ }
  change HasDerivAt (fun s => G.U s u) y 0 ↔ (u,y) ∈ closure (D : Set _)
  have hsum (w : z.H.E) : HasSum (fun j => P j w) w := upperEnergy_partition z M w
  have hmaps (j : ℕ) (w : z.H.E) (hw : w ∈ collisionCore z) : P j w ∈ collisionCore z := by
    apply upperEnergy_projection_core z _ hw
    cases j
    · exact measurableSet_Iio
    · exact cellEvent_measurable c M _
  constructor
  · intro hy
    have hrows (j : ℕ) : (P j u, P j y) ∈ closure (D : Set _) := by
      cases j with
      | zero =>
        have hd := ((P 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
        have he (s : ℝ) : P 0 (G.U s u) = P 0 u := upperFullGroup_below_projection h F hc T s u
        have hd' : HasDerivAt (fun _ : ℝ => P 0 u) (P 0 y) 0 := by
          change HasDerivAt (fun s => P 0 (G.U s u)) (P 0 y) 0 at hd
          rwa [funext he] at hd
        rw [hd'.unique (hasDerivAt_const (0 : ℝ) (P 0 u))]
        have hm : MapsTo (fun w : z.H.E => (P 0 w, (0 : z.H.E))) (collisionCore z) D := by
          intro w hw
          refine ⟨hmaps 0 w hw, ?_⟩
          change HasDerivAt (fun s => G.U s (P 0 w)) 0 0
          rw [show (fun s => G.U s (P 0 w)) = (fun _ : ℝ => P 0 w) from
            funext fun s => upperFullGroup_fixes_below h F hc T s w]
          exact hasDerivAt_const (0 : ℝ) (P 0 w)
        exact hm.closure ((P 0).continuous.prodMk continuous_const) (dense_collisionCore z u)
      | succ j =>
        let L := upperFullCellGroup h F hc T j
        have hd := ((P (j+1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
        have he (s : ℝ) : P (j+1) (G.U s u) = L.U s (P (j+1) u) :=
          upperFullGroup_projection h F hc T j s u
        have hd' : HasDerivAt (fun s => L.U s (P (j+1) u)) (P (j+1) y) 0 := by
          change HasDerivAt (fun s => P (j+1) (G.U s u)) (P (j+1) y) 0 at hd
          rwa [funext he] at hd
        obtain ⟨S, hS, hcore⟩ := upperFullCellGroup_graphCore h F hc T j
        have ha := (lowerClock_derivative_closed hS hcore _ _).mp hd'
        let B := {q : z.H.E × z.H.E | q.1 ∈ collisionCore z ∧
          HasDerivAt (fun s => L.U s q.1) q.2 0}
        let proj (q : z.H.E × z.H.E) := (P (j+1) q.1, P (j+1) q.2)
        have hm : MapsTo proj B D := by
          rintro ⟨v,w⟩ ⟨hv,hw⟩
          refine ⟨hmaps (j+1) v hv, ?_⟩
          have hk := ((P (j+1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw
          change HasDerivAt (fun s => G.U s (P (j+1) v)) (P (j+1) w) 0
          change HasDerivAt (fun s => P (j+1) (L.U s v)) (P (j+1) w) 0 at hk
          rwa [show (fun s => P (j+1) (L.U s v)) = (fun s => G.U s (P (j+1) v)) from
            funext fun s => (upperFullCellGroup_commutes_cell h F hc T j s v).trans
              (upperFullGroup_on_cell h F hc T j s v).symm] at hk
        have hproj : proj (P (j+1) u, P (j+1) y) = (P (j+1) u, P (j+1) y) :=
          Prod.ext (DFunLike.congr_fun (cellProjection_idempotent z M j) u)
            (DFunLike.congr_fun (cellProjection_idempotent z M j) y)
        have hh := hm.closure (((P (j+1)).continuous.comp continuous_fst).prodMk
          ((P (j+1)).continuous.comp continuous_snd)) ha
        rw [hproj] at hh
        exact hh
    have ht : HasSum (fun j => (P j u, P j y)) (u,y) := by
      change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, (P j u, P j y)) atTop (𝓝 (u,y))
      have hu := (hsum u : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, P j u) atTop (𝓝 u))
      have hv := (hsum y : Tendsto (fun s : Finset ℕ => ∑ j ∈ s, P j y) atTop (𝓝 y))
      exact (hu.prodMk_nhds hv).congr fun s => (Prod.ext
        (by simp only [Prod.fst_sum]) (by simp only [Prod.snd_sum])).symm
    apply IsClosed.mem_of_tendsto (s := closure (D : Set _)) isClosed_closure ht
    exact Eventually.of_forall fun s => D.topologicalClosure.sum_mem fun j _ => hrows j
  · obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
    let f (q : z.H.E × z.H.E) := (q.1, (-Complex.I) • q.2)
    have hf : Continuous f := continuous_fst.prodMk (continuous_const.smul continuous_snd)
    have hgraph (q : z.H.E × z.H.E) :
        f q ∈ (S.operator.graph : Set _) ↔ HasDerivAt (fun s => G.U s q.1) q.2 0 := by
      change (q.1, (-Complex.I) • q.2) ∈ S.operator.graph ↔ _
      rw [← graphMem]
      rw [← hS.2, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hclosed : IsClosed (f ⁻¹' (S.operator.graph : Set _)) :=
      (S.real id measurable_id).isClosed.preimage hf
    exact fun hy => (hgraph (u,y)).mp
      (closure_minimal (fun q hq => (hgraph q).mpr hq.2) hclosed hy)

/-- The upper insertion is the closed flow of the full collision form on the
canonical finite-energy, finite-occupation core. -/
def upperFullFlow : Flow h.fullSignedRealization where
  run := (upperFullGroup h F hc T).U
  zero := (upperFullGroup h F hc T).zero
  group := fun s t v => ((upperFullGroup h F hc T).add s t v).symm
  continuous := (upperFullGroup h F hc T).continuous
  core u hu := by
    have hcore := hu
    obtain ⟨_, D, hD, _⟩ := hu
    obtain ⟨N, hN⟩ := upperFullCells_eventually_zero h (M := M) hD
    exact ⟨_, upperFullGroup_derivative_of_support h F hc T ⟨u,hcore⟩ N hN⟩
  closed := upperFullGroup_derivative_closed h F hc T

theorem upperFullFlow_entries : (upperFullFlow h F hc T).entries (upperEntry d V F T.op) := by
  intro N D u v y hu hv hnu hnv hy
  exact upperFullGroup_entries h F hc T ⟨u,N,D,hu,hnu⟩ ⟨v,N,D,hv,hnv⟩ y hy N

end QG.Canonical.UpperClock
