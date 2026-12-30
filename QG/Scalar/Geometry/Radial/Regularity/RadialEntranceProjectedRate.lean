import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceNativeRate
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileAtOrder
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedSignedPath

/-! Project the strong native entrance derivatives onto the screened
energy rows of the same signed generator. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def tensorRows : (Axis × Axis → RealL2) →L[ℝ] TensorL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap

/-- For a given momentum or Cartesian-gradient slot, leave the scalar
entry alone and apply the spatial TT projection to the full tensor. -/
def radialEntranceProjectedRow
    (F : ScalarModel.Component → Option Axis → RealL2) (c : ScalarModel.Component) (q : Option Axis) : RealL2 :=
  match c with
  | .inr _ => F c q
  | .inl ij => spatialTT.starProjection (tensorRows fun kl => F (tt kl.1 kl.2) q) ij

private theorem zero_profile_eq_linearWord {v : Amp} (hv : SmoothEnergy v)
    (i : RadialEnergySlot 0) :
    radialRawProfileCLM i (coordinates 0 v) =
      radialLinearWord (coordinates 6 v) i.1.2 i.2 [] (by simp) := by
  rcases i with ⟨⟨⟨n, l⟩, c⟩, q⟩
  have hl : List.ofFn l = [] := List.eq_nil_of_length_eq_zero (by simp)
  have h := radial_raw_profile_clm_ae hv (⟨⟨⟨n,l⟩,c⟩,q⟩ : RadialEnergySlot 0)
  apply Lp.ext
  cases q with
  | none =>
    exact (by simpa only [rawRadialProfile,hl,spatialDerivative,List.foldr_nil] using h :
      ⇑(radialRawProfileCLM (⟨⟨⟨n,l⟩,c⟩,none⟩ : RadialEnergySlot 0) (coordinates 0 v))
        =ᵐ[volume] velocity v c).trans (phaseSixVelocityDerivativeLp_ae [] (by simp) c hv).symm
  | some a =>
    exact (by simpa only [rawRadialProfile,hl,spatialDerivative,List.foldr_nil] using h :
      ⇑(radialRawProfileCLM (⟨⟨⟨n,l⟩,c⟩,some a⟩ : RadialEnergySlot 0) (coordinates 0 v))
        =ᵐ[volume] partialD (position v c) a).trans (by
      simpa only [radialLinearWord,List.nil_append,spatialDerivative,List.foldr_cons,List.foldr_nil] using
        (phaseSixPositionDerivativeLp_ae [a] (by simp) (by simp) c hv).symm)

/-- One family of native L² representatives for the literal selected solve
at a fixed entrance date gives all projected order-zero parameter derivatives.
The derivative is the physical readout of the same screened signed generator. -/
theorem radial_entrance_projected_rows_hasDerivAt
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ F : ℝ → ScalarModel.Component → Option Axis → RealL2,
      (∀ᶠ s in 𝓝 0, ∀ c q, ⇑(F s c q) =ᵐ[volume] radialAffineRow A t w c q s) ∧
      ∀ i : RadialEnergySlot 0,
        HasDerivAt (fun s => radialEntranceProjectedRow (F s) i.1.2 i.2)
          (radialRawProfileCLM i (coordinates 0 (radialSignedGenerator A t w))) 0 := by
  classical
  let v := radialSignedGenerator A t w
  obtain ⟨hv,hRate⟩ := radial_signed_generator_spec A t hw
  choose F d hd hRep hDeriv hPoint using
    fun c q => radial_affine_native_row_hasDerivAt A t w hw c q
  let L (s : ℝ) (c : ScalarModel.Component) (q : Option Axis) := F c q s
  have hAll : ∀ᶠ s in 𝓝 0, ∀ c q, ⇑(L s c q) =ᵐ[volume] radialAffineRow A t w c q s :=
    eventually_all.mpr fun c => eventually_all.mpr fun q => hRep c q
  refine ⟨L,hAll,fun i => ?_⟩
  rw [zero_profile_eq_linearWord hv i]
  have h (c : ScalarModel.Component) (q : Option Axis) :
      HasDerivAt (fun s => radialEntranceProjectedRow (L s) c q)
        (radialLinearWord (coordinates 6 v) c q [] (by simp)) 0 := by
    rcases c with ⟨i,j⟩ | ⟨⟩
    · let T (q : Option Axis) : TensorL2 :=
        tensorRows (fun kl => (hd (tt kl.1 kl.2) q).toLp (d (tt kl.1 kl.2) q))
      have hT (q : Option Axis) :
          HasDerivAt (fun s => tensorRows (fun kl => F (tt kl.1 kl.2) q s)) (T q) 0 :=
        tensorRows.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun kl =>
          hDeriv (tt kl.1 kl.2) q)
      let M : TensorL2 →L[ℝ] RealL2 := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Axis × Axis => RealL2) (i,j) ∘L spatialTT.starProjection
      have hProj := M.hasFDerivAt.comp_hasDerivAt 0 (hT q)
      change HasDerivAt (fun s => radialEntranceProjectedRow (L s) (tt i j) q)
        (spatialTT.starProjection (T q) (i,j)) 0 at hProj
      cases q with
      | none =>
        obtain ⟨_,_,hM⟩ := HighScalar.radial_affine_tensor_momentum_jet_price A
          (K := {t}) isCompact_singleton 6 (by decide)
        obtain ⟨X,hX,_,hXD⟩ := hM t (mem_singleton t) w hw
        let N (k l : Axis) := X (k,l)
        have hN (k l : Axis) : SpatialLpJets 2 6 (N k l) := hX (k,l)
        have hTN : T none = spatialTensorL2 (fun x => Matrix.of fun k l => N k l x)
            (fun k l => (hN k l).value) := by
          ext ⟨k,l⟩ : 1
          apply Lp.ext
          exact ((hd (tt k l) none).coeFn_toLp.trans (.of_forall fun x =>
            (hPoint (tt k l) none x).unique (hXD k l x))).trans ((hN k l).value.coeFn_toLp.symm)
        rw [hTN] at hProj
        have he := congrArg (fun z : TensorL2 => z (i,j))
          (hRate.momentum N hN hXD)
        change radialLinearWord (coordinates 6 v) (tt i j) none [] (by simp) = _ at he
        exact he.symm ▸ hProj
      | some a =>
        let N (x : Space3) : Mat3 := Matrix.of fun k l => d (tt k l) (some a) x
        have hN (k l : Axis) : MemLp (fun x => N x k l) 2 volume := hd (tt k l) (some a)
        have hTN : T (some a) = spatialTensorL2 N hN := by
          ext ⟨k,l⟩ : 1
          rfl
        rw [hTN] at hProj
        have he := hRate.gradient a N hN (fun k l x => hPoint (tt k l) (some a) x) i j
        exact he.symm ▸ hProj
    · have he := hRate.scalar q (d sc q) (hd sc q) (hPoint sc q)
      change HasDerivAt (fun s => L s sc q) (radialLinearWord (coordinates 6 v) sc q [] (by simp)) 0
      rw [he]
      exact hDeriv sc q
  exact h i.1.2 i.2


/-- Canonical native L² row on the affine entrance. The extension outside
the local L² domain allows an ordinary two-sided parameter derivative. -/
def radialEntranceNativeL2Row
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (s : ℝ)
    (c : ScalarModel.Component) (q : Option Axis) : RealL2 := by
  classical
  exact if h : MemLp (radialAffineRow A t w c q s) 2 volume then
    h.toLp (radialAffineRow A t w c q s) else 0

/-- The literal entrance native rows belong to spatial Lebesgue L² near
the centre. Projecting their canonical L² classes gives the derivative
of each order-zero row of the screened signed generator. -/
theorem radial_entrance_canonical_rows_hasDerivAt
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    (∀ᶠ s in 𝓝 0, ∀ c q, MemLp (radialAffineRow A t w c q s) 2 volume) ∧
    ∀ i : RadialEnergySlot 0,
      HasDerivAt (fun s => radialEntranceProjectedRow (radialEntranceNativeL2Row A t w s) i.1.2 i.2)
        (radialRawProfileCLM i (coordinates 0 (radialSignedGenerator A t w))) 0 := by
  obtain ⟨F,hRep,hDeriv⟩ := radial_entrance_projected_rows_hasDerivAt A t w hw
  have hMem : ∀ᶠ s in 𝓝 0, ∀ c q, MemLp (radialAffineRow A t w c q s) 2 volume :=
    hRep.mono fun s hs c q => (Lp.memLp _).ae_eq (hs c q)
  refine ⟨hMem,fun i => (hDeriv i).congr_of_eventuallyEq ?_⟩
  filter_upwards [hRep, hMem] with s hs hm
  have he : radialEntranceNativeL2Row A t w s = F s := by
    funext c q
    rw [radialEntranceNativeL2Row, dite_eq_left (hm c q)]
    exact Lp.ext ((hm c q).coeFn_toLp.trans (hs c q).symm)
  rw [he]

end QG.Scalar.Geometry.Dirichlet
