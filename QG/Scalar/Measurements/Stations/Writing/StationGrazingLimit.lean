import QG.Scalar.Measurements.Stations.Writing.StationMoveLimit
import QG.Scalar.Measurements.Stations.Writing.StationGrazingCommute
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! Strong continuity of returned grazing compressions for arbitrary frame identifications. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false

open QG.Scalar.Laboratory.NativePilotAdmission (grazingCompressionCLM grazingCompression_eq)
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

theorem stationGrazingLimit {c : Constants} {x : Realized c} {w : Field x}
    {ι α : Type} [Fintype ι] {T : OscFrame w ι} {l : Filter α}
    {f : AxisIndex ι → Amp} {g : α → AxisIndex ι → Amp}
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : ∀ᶠ i in l, Shift (fun j => g i (j,false)) (fun j => g i (j,true)))
    (hd : ∀ j, Tendsto (fun i => normAmp (g i j - f j)) l (𝓝 0))
    {U : Unitary x.H x.H} {V : α → Unitary x.H x.H}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • f j) v))
    (hV : ∀ᶠ i in l, ∀ j (t : ℝ) v,
      w.W (t • axis T j) (V i v) = V i (x.F.D (t • g i j) v))
    {P A : Op x.H} {B : α → Op x.H} {K : ℝ}
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    {u : ι → Bool → ℝ} {d : α → ι → Bool → ℝ}
    (hA : Canonical.PilotSettings.linearCut T u K P A)
    (hB : ∀ᶠ i in l, Canonical.PilotSettings.linearCut T (d i) K P (B i))
    (hu : Tendsto d l (𝓝 u)) (v : x.H.E) :
    Tendsto (fun i => pullOp (V i) (B i) v) l (𝓝 (pullOp U A v)) := by
  obtain ⟨W, hW, hLim⟩ := stationMoveLimit x f g hf hg hd
  have hInverse (j : AxisIndex ι) (t : ℝ) (z : x.H.E) :
      U.symm (w.W (t • axis T j) z) = x.F.D (t • f j) (U.symm z) := by
    apply U.injective
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hU j t (U.symm z)
  have hMatch :
      (fun i => W i (pullOp U A ((W i).symm v))) =ᶠ[l] fun i => pullOp (V i) A v := by
    filter_upwards [hW, hV] with i hi hVi
    let J₀ := (U.symm.trans (W i)).trans (V i)
    have hLine (j : AxisIndex ι) (t : ℝ) :
        Commute (unitaryOp J₀) (unitaryOp (w.W (t • axis T j))) := by
      apply ContinuousLinearMap.ext
      intro z
      change V i (W i (U.symm (w.W (t • axis T j) z))) =
        w.W (t • axis T j) (V i (W i (U.symm z)))
      rw [hInverse j t z, hi j t (U.symm z), ← hVi j t (W i (U.symm z))]
    have hComm : Commute (unitaryOp J₀) A :=
      stationGrazingCommute hP hA _ (fun j => ⟨hLine (j,false), hLine (j,true)⟩)
    have hAComm (z : x.H.E) : J₀ (A z) = A (J₀ z) := DFunLike.congr_fun hComm.eq z
    apply (V i).injective
    change V i (W i (U.symm (A (U ((W i).symm v))))) = V i ((V i).symm (A (V i v)))
    rw [(V i).apply_symm_apply]
    change J₀ (A (U ((W i).symm v))) = A (V i v)
    rw [hAComm]
    simp only [J₀, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  let I : Unitary x.H x.H := LinearIsometryEquiv.refl ℂ _
  have hWL (z : x.H.E) : Tendsto (fun i => W i z) l (𝓝 (I z)) := hLim z
  have hConj : Tendsto (fun i => W i (pullOp U A ((W i).symm v))) l (𝓝 (pullOp U A v)) :=
    unitary_tendsto_apply hWL
      ((pullOp U A).continuous.continuousAt.tendsto.comp (tendsto_unitary_symm_apply hWL v))
  have hFixed : Tendsto (fun i => pullOp (V i) A v) l (𝓝 (pullOp U A v)) :=
    hConj.congr' hMatch
  let C := grazingCompressionCLM T P K
  have hLimit : A = C u := grazingCompression_eq T P A K u hA
  have hActual : (fun i => C (d i)) =ᶠ[l] B :=
    hB.mono fun i hi => (grazingCompression_eq T P (B i) K (d i) hi).symm
  have hNorm : Tendsto B l (𝓝 A) := by
    rw [hLimit]
    exact ((C.continuous.tendsto u).comp hu).congr' hActual
  have hSmall : Tendsto (fun i => ‖B i - A‖ * ‖v‖) l (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hNorm).mul_const ‖v‖
  have hError : Tendsto (fun i => pullOp (V i) (B i - A) v) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hSmall
    change ‖(V i).symm ((B i - A) (V i v))‖ ≤ ‖B i - A‖ * ‖v‖
    rw [(V i).symm.norm_map, ← (V i).norm_map v]
    exact (B i - A).le_opNorm (V i v)
  rw [← add_zero (pullOp U A v)]
  refine (hFixed.add hError).congr fun i => ?_
  change (V i).symm (A (V i v)) + (V i).symm ((B i - A) (V i v)) =
    (V i).symm (B i (V i v))
  rw [← map_add, sub_apply, add_comm (A (V i v)), sub_add_cancel]

end QG.Scalar.Measurements.Stations
