import QG.Scalar.Fields.Peierls.WaitAngularInverse
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! The installed Fourier screen is the spatial Lebesgue L² TT projection. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal FourierTransform InnerProductSpace LineDeriv

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Scalar.Fields QG.Boson QG.Boson.Labels QG.Boson.TensorTests

open private angularScaleLp angularScaleLp_norm realInverseAngular
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private complexAngularForward complexAngularInverse complexAngularForward_inverse
  from QG.Scalar.Fields.Peierls.WaitAngularInverse
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private radialMeshFibreProjection_inner from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private screenedEntry_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private theorem real_inverse_pair (g : PhysicalL2) (f : FourierLp) :
    ⟪g, realInverseAngular f⟫_ℝ = (⟪angularFourierL2 g, f⟫_ℂ).re := by
  let G := Complex.ofRealCLM.compLpL 2 volume g
  let F := complexAngularInverse f
  let D : FourierLp →ₗᵢ[ℝ] FourierLp := ⟨angularScaleLp.toLinearMap, angularScaleLp_norm⟩
  let : InnerProductSpace ℝ FourierLp := InnerProductSpace.complexToReal
  calc
    ⟪g, realInverseAngular f⟫_ℝ = (⟪G, F⟫_ℂ).re := by
      change ⟪g, Complex.reCLM.compLpL 2 volume F⟫_ℝ = _
      rw [L2.inner_def, L2.inner_def]
      change _ = RCLike.re (∫ x, ⟪G x, F x⟫_ℂ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) G F)]
      apply integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL g,
        Complex.reCLM.coeFn_compLpL F] with x hx hy
      change ⟪g x, (Complex.reCLM.compLpL 2 volume F) x⟫_ℝ = (⟪G x, F x⟫_ℂ).re
      rw [show G x = (g x : ℂ) from hx, hy, Real.inner_apply, RCLike.inner_apply']
      simp [Complex.mul_re]
    _ = (⟪complexAngularForward G, complexAngularForward F⟫_ℂ).re := by
      change (⟪G, F⟫_ℂ).re = (⟪D (𝓕 G), D (𝓕 F)⟫_ℂ).re
      rw [show (⟪D (𝓕 G), D (𝓕 F)⟫_ℂ).re = (⟪(𝓕 G : FourierLp), 𝓕 F⟫_ℂ).re
        from D.inner_map_map _ _]
      exact congrArg Complex.re ((Lp.fourierTransformₗᵢ Space3 ℂ).inner_map_map G F).symm
    _ = _ := by rw [show F = complexAngularInverse f from rfl, complexAngularForward_inverse]; rfl

private theorem inverse_pair_entry (g : PhysicalL2) {f A : Space3 → ℂ}
    (h : MemLp f 2 volume) (hg : ⇑(angularFourierL2 g) =ᵐ[volume] A) :
    ⟪g, realInverseAngular (h.toLp f)⟫_ℝ = (∫ k, conj (A k) * f k).re := by
  rw [real_inverse_pair, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hg, h.coeFn_toLp] with k h₁ h₂
  simp only [RCLike.inner_apply', h₁, h₂]

private theorem angular_projection_memLp {u : Amp}
    (hu : ∀ a, MemLp (fun k => u k a) 2 volume) (b : Component) :
    MemLp (fun k => radialMeshFibreProjection k (u k) b) 2 volume := by
  apply (memLp_finsetSum' Finset.univ (fun a _ => screenedEntry_memLp a b (hu a))).ae_eq
  exact Eventually.of_forall fun k => by simp [radialMeshFibreProjection, screenedEntry, mul_comm]

private def inverseTensor (f : Amp) (h : ∀ i j, MemLp (fun k => f k (tt i j)) 2 volume) :
    TensorL2 :=
  WithLp.toLp 2 (fun ij : Axis × Axis => realInverseAngular ((h ij.1 ij.2).toLp _))

private theorem inverseTensor_weakTT {f : Amp} (h : ∀ i j, MemLp (fun k => f k (tt i j)) 2 volume)
    (hs : ∀ᵐ k ∂volume, Screen k (f k)) : WeakTT (inverseTensor f h) := by
  constructor
  · intro i j
    change realInverseAngular ((h i j).toLp _) = realInverseAngular ((h j i).toLp _)
    congr 1
    apply Lp.ext
    filter_upwards [(h i j).coeFn_toLp, (h j i).coeFn_toLp, hs] with k h₁ h₂ hscreen
    rw [h₁, h₂, hscreen.1 i j]
  · change (∑ i, realInverseAngular ((h i i).toLp _)) = 0
    rw [← map_sum, ← map_zero realInverseAngular]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ)
      (f := fun i : Axis => (h i i).toLp _),
      Lp.coeFn_zero ℂ 2 (volume : Measure Space3),
      eventually_all.mpr (fun i : Axis => (h i i).coeFn_toLp), hs] with k hsum hz hEntry hscreen
    rw [hsum, hz, Pi.zero_apply]
    change (∑ i, (h i i).toLp _ k) = 0
    simp_rw [hEntry]
    exact hscreen.2.1
  · intro j g
    have hDeriv (i : Axis) : ⇑(angularFourierL2 (scalarL2 (testD i g))) =ᵐ[volume]
        fun k => Complex.I * (k i : ℂ) * transformSchwartz g k := by
      change ⇑(angularFourierL2 ((testD i g).toLp 2 volume)) =ᵐ[volume] _
      exact (angularFourierL2_schwartz (testD i g)).mono fun k hk =>
        hk.trans (transformSchwartz_lineDeriv g k i)
    have hInt (i : Axis) : Integrable (fun k =>
        conj (Complex.I * (k i : ℂ) * transformSchwartz g k) * f k (tt i j)) :=
      ((Lp.memLp (angularFourierL2 (scalarL2 (testD i g)))).ae_eq (hDeriv i)).star.integrable_mul (h i j)
    change (∑ i, ⟪realInverseAngular ((h i j).toLp _), scalarL2 (testD i g)⟫_ℝ) = 0
    have hEntry (i : Axis) : ⟪realInverseAngular ((h i j).toLp _), scalarL2 (testD i g)⟫_ℝ =
        (∫ k, conj (Complex.I * (k i : ℂ) * transformSchwartz g k) * f k (tt i j)).re :=
      (real_inner_comm _ _).trans (inverse_pair_entry _ (h i j) (hDeriv i))
    simp_rw [hEntry, ← Complex.re_sum]
    rw [← integral_finsetSum _ (fun i _ => hInt i)]
    have hz : (fun k => ∑ i, conj (Complex.I * (k i : ℂ) * transformSchwartz g k) *
        f k (tt i j)) =ᵐ[volume] 0 := by
      filter_upwards [hs] with k hscreen
      calc
        _ = (-Complex.I * conj (transformSchwartz g k)) * ∑ i, (k i : ℂ) * f k (tt i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          ring
        _ = _ := by rw [hscreen.2.2 j, mul_zero, Pi.zero_apply]
    rw [integral_congr_ae hz]
    simp

private def tensorSpectrum (u : TensorL2) : Amp :=
  fun k => Sum.elim (fun ij : Axis × Axis => angularFourierL2 (u ij) k) (fun _ => 0)

private theorem tensorSpectrum_memLp (u : TensorL2) (a : Component) :
    MemLp (fun k => tensorSpectrum u k a) 2 volume := by
  rcases a with ij | a
  · exact Lp.memLp (angularFourierL2 (u ij))
  · exact MemLp.zero

private theorem projection_of_spectral_pairings (u : TensorL2) {v : Amp}
    (hv : ∀ i j, MemLp (fun k => v k (tt i j)) 2 volume)
    (h0 : ∀ᵐ k ∂volume, v k sc = 0)
    (hPair : ∀ (q : TT) i j, ⟪scalarL2 (q.val i j), u (i,j)⟫_ℝ =
      (∫ k, conj (fourierSlice (q, 0) k (tt i j)) * v k (tt i j)).re) :
    let f k := radialMeshFibreProjection k (v k)
    ∀ h : ∀ i j, MemLp (fun k => f k (tt i j)) 2 volume,
      inverseTensor f h = spatialTT.starProjection u := by
  intro f h
  symm
  refine projectTT_iff.mpr ⟨inverseTensor_weakTT h (.of_forall fun k =>
    radialMeshFibreProjection_screen k (v k)), fun q => ?_⟩
  rw [real_inner_comm (tensorL2 q.val) (inverseTensor f h), real_inner_comm (tensorL2 q.val) u]
  have hq (i j : Axis) : ⇑(angularFourierL2 (scalarL2 (q.val i j))) =ᵐ[volume]
      fun k => fourierSlice (q, 0) k (tt i j) :=
    (angularFourierL2_schwartz (q.val i j)).mono fun k hk =>
      hk.trans (fourierSlice_component (q, 0) k (tt i j)).symm
  have hleft (i j : Axis) : Integrable (fun k => conj (fourierSlice (q, 0) k (tt i j)) *
      f k (tt i j)) :=
    ((Lp.memLp (angularFourierL2 (scalarL2 (q.val i j)))).ae_eq (hq i j)).star.integrable_mul (h i j)
  have hright (i j : Axis) : Integrable (fun k => conj (fourierSlice (q, 0) k (tt i j)) *
      v k (tt i j)) :=
    ((Lp.memLp (angularFourierL2 (scalarL2 (q.val i j)))).ae_eq
      (hq i j)).star.integrable_mul (hv i j)
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [tensorL2_apply]
  change (∑ i, ∑ j, ⟪scalarL2 (q.val i j), realInverseAngular ((h i j).toLp _)⟫_ℝ) = _
  simp_rw [inverse_pair_entry _ _ (hq _ _), hPair q, ← Complex.re_sum]
  simp_rw [← integral_finsetSum _ (fun j _ => hleft _ j),
    ← integral_finsetSum _ (fun j _ => hright _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hleft i j)),
    ← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hright i j))]
  congr 1
  apply integral_congr_ae
  filter_upwards [h0, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hne
  let Q := fourierSlice (q, 0) k
  have he := radialMeshFibreProjection_inner k Q (v k)
  rw [radialMeshFibreProjection_eq_of_screen hne (fourierSlice_screen (q, 0) k)] at he
  have zeroSlot : radialMeshFibreProjection k (v k) sc = 0 :=
    (radialMeshFibreProjection_scalar _ _).trans hk
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [Fintype.sum_unique, show (Sum.inr (default : Unit) : Component) = sc from rfl,
    zeroSlot, hk, mul_zero, add_zero] at he
  simpa only [tt, f, Q] using he.symm

/-- The inverse of every entry of the screened angular spectrum is the
corresponding component of the physical L² orthogonal projection. -/
theorem radial_physical_tt_projection (u : TensorL2) {v : Amp}
    (hv : ∀ i j, (fun k => v k (tt i j)) =ᵐ[volume] ⇑(angularFourierL2 (u (i,j))))
    (h0 : ∀ᵐ k ∂volume, v k sc = 0) :
    ∃ h : ∀ i j, MemLp (fun k => radialMeshFibreProjection k (v k) (tt i j)) 2 volume,
      ∀ i j, spatialTT.starProjection u (i,j) = realInverseAngular ((h i j).toLp _) := by
  have he : v =ᵐ[volume] tensorSpectrum u := by
    filter_upwards [eventually_all.mpr (fun i : Axis => eventually_all.mpr (hv i)), h0] with k hk hz
    funext a
    rcases a with ⟨i,j⟩ | ⟨⟩
    · exact hk i j
    · exact hz
  let hu (a : Component) := (tensorSpectrum_memLp u a).ae_eq (he.symm.mono fun k hk => congrFun hk a)
  let h (i j : Axis) := angular_projection_memLp hu (tt i j)
  have hPair (q : TT) (i j : Axis) : ⟪scalarL2 (q.val i j), u (i,j)⟫_ℝ =
      (∫ k, conj (fourierSlice (q, 0) k (tt i j)) * v k (tt i j)).re := by
    rw [← angularFourierL2_real_inner, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv i j, angularFourierL2_schwartz (q.val i j)] with k hk hq
    rw [RCLike.inner_apply', hk]
    congr 2
    exact hq.trans (fourierSlice_component (q, 0) k (tt i j)).symm
  have hProj := projection_of_spectral_pairings u (fun i j => hu (tt i j)) h0 hPair h
  exact ⟨h, fun i j => congrArg (fun w : TensorL2 => w (i,j)) hProj.symm⟩

/-- The physical projection also commutes with real angular reconstruction
from arbitrary complex L² entries. The input has zero scalar slot. -/
theorem radial_physical_tt_projection_of_inverse (u : TensorL2) {v : Amp}
    (hv : ∀ i j, MemLp (fun k => v k (tt i j)) 2 volume)
    (h0 : ∀ᵐ k ∂volume, v k sc = 0)
    (hInv : ∀ i j, u (i,j) = realInverseAngular ((hv i j).toLp _)) :
    ∃ h : ∀ i j, MemLp (fun k => radialMeshFibreProjection k (v k) (tt i j)) 2 volume,
      ∀ i j, spatialTT.starProjection u (i,j) = realInverseAngular ((h i j).toLp _) := by
  have hu (a : Component) : MemLp (fun k => v k a) 2 volume := by
    rcases a with ⟨i,j⟩ | ⟨⟩
    · exact hv i j
    · have hz : (fun k => v k sc) =ᵐ[volume] (0 : Space3 → ℂ) := h0
      exact MemLp.zero.ae_eq hz.symm
  let h (i j : Axis) := angular_projection_memLp hu (tt i j)
  have hPair (q : TT) (i j : Axis) : ⟪scalarL2 (q.val i j), u (i,j)⟫_ℝ =
      (∫ k, conj (fourierSlice (q, 0) k (tt i j)) * v k (tt i j)).re := by
    rw [hInv i j]
    exact inverse_pair_entry _ (hv i j) ((angularFourierL2_schwartz (q.val i j)).mono fun k hk =>
      hk.trans (fourierSlice_component (q, 0) k (tt i j)).symm)
  have hProj := projection_of_spectral_pairings u hv h0 hPair h
  exact ⟨h, fun i j => congrArg (fun w : TensorL2 => w (i,j)) hProj.symm⟩

end QG.Scalar.Geometry
