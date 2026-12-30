import QG.Scalar.Fields.Operators.PlaneAxes
import QG.Scalar.Fields.Operators.HermiteAxes
import QG.Scalar.Fields.Operators.Reindex
import QG.Approximation.Symbols.Axes

/-! Finite regular CCR with arbitrary multiplicity on the physical carrier.
The columns apply simultaneously to all the prescribed pairs. -/

noncomputable section
namespace QG.Scalar.Fields
open ScalarModel Approximation Oscillator Recognition Boson Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {K : Hilbert} {g s n : ℕ}

theorem PlaneAction.ladder (A : PlaneAction x.H (g+s)) (B : Resolution g s)
    (U : K.E ≃ₗᵢ[ℂ] Osc (g+s)) (i : Fin (g+s)) {Q P : Spectrum x.H}
    (hQ : Stone Q fun t => A.W (PlaneAction.point B (t • axisKick B i)))
    (hP : Stone P fun t => A.W (PlaneAction.point B (t • phaseTurn (axisKick B i)))) :
    ladderAt (A.columns B U (hermiteKet_total one_pos B U))
      (LinearIsometryEquiv.refl ℂ x.H.E) Q P i := by
  intro a v
  have ht := hermiteKet_total one_pos B U
  obtain ⟨hq,hp⟩ := hermiteAxis_graphs B U a i
  have hq' := A.copy_graph B U ht v _ hQ hq
  have hp' := A.copy_graph B U ht v _ hP hp
  simpa only [PlaneAction.column_apply, LinearIsometryEquiv.coe_refl, id_eq,
    map_smul, map_add, map_sub, ← Complex.coe_smul] using! And.intro hq' hp'

private theorem representation_ladders {ι : Type} [Fintype ι]
    (W : Amp → Unitary x.H x.H) (Φ : Amp → Spectrum x.H)
    (hs : ∀ f, Amplitude f → Stone (Φ f) fun t => W (t • f))
    (hr : ∀ {n : ℕ} {q p : Fin n → Amp}, Shift q p →
      ∃ A : PlaneAction x.H n, ∀ z, A.W z = W (planeAmp q p z))
    {q p : ι → Amp} (h : Shift q p) :
    ∃ T : ScalarModel.Columns x.H (ι → ℕ), ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (Φ (q i)) (Φ (p i)) i := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨m,hm⟩ := dense_axes
  let n := Fintype.card ι
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n+0) := LinearIsometryEquiv.refl ℂ _
  obtain ⟨A,ha⟩ := hr (shift_reindex e h)
  let T := A.columns B U (hermiteKet_total one_pos B U)
  refine ⟨reindexColumns e T, fun i => reindex_ladder e T _ _ _ i ?_⟩
  apply PlaneAction.ladder
  · simp_rw [PlaneAction.point_q_axis, ha, planeAmp_q_axis, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hs _ (h.1 i).1
  · simp_rw [PlaneAction.point_p_axis, ha, planeAmp_p_axis, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hs _ (h.1 i).2

variable (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hx : x.θ.boundary = a.boundary S b) (w : Field x)
include hx

theorem physical_ladders {ι : Type} [Fintype ι] {q p : ι → Amp} (h : Shift q p) :
    ∃ T : ScalarModel.Columns x.H (ι → ℕ), ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (q i)) (w.Φ (p i)) i :=
  representation_ladders (x := x) w.W w.Φ w.physical
    (fun hs => ⟨physicalPlane a S b hx w hs, fun _ => rfl⟩) h

theorem ordinary_ladders {ι : Type} [Fintype ι] {q p : ι → Amp} (h : Shift q p) :
    ∃ T : ScalarModel.Columns x.H (ι → ℕ), ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (q i)) (w.freeΦ (p i)) i :=
  representation_ladders (x := x) S.displacement w.freeΦ (fun _ => field_ordinary x a S b hx w)
    (fun hs => ⟨ordinaryPlane S hs, fun _ => rfl⟩) h

theorem ordinaryFrame {ι : Type} [Fintype ι] (F : OscFrame w ι) : Nonempty (Lab.Ordinary F) := by
  obtain ⟨T,ht⟩ := ordinary_ladders a S b hx w F.skew
  exact ⟨⟨T,ht⟩⟩

theorem oscillatorFrame {ι : Type} [Fintype ι] {q p : ι → Amp} (h : Shift q p) :
    ∃ F : OscFrame w ι, F.q = q ∧ F.p = p := by
  obtain ⟨T,ht⟩ := physical_ladders a S b hx w h
  exact ⟨⟨T,q,p,h,ht⟩,rfl,rfl⟩

end QG.Scalar.Fields
