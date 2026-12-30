import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Fields.Flight.Screen.FlightFrameScreenPair
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSinglePrice
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Cartesian compression with different input and output weights. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped BoundedContinuousFunction InnerProductSpace ComplexConjugate Convolution

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Op" => FourierLp →L[ℝ] FourierLp

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

theorem flight_frame_coordinate (i : Component) :
    ∃ (P : amplitudeSpace →L[ℝ] FourierLp) (J : FourierLp →L[ℝ] amplitudeSpace),
      (∀ u, ⇑(P u) =ᵐ[volume] fun k => frameRep u.val k i) ∧
      (∀ v, ∀ᵐ k ∂volume,
        frameRep (J v).val k = radialMeshFibreProjection k (Pi.single i (v k))) ∧
      (∀ v u, ⟪J v,u⟫_ℂ = ∫ k, conj (v k) * P u k) := by
  obtain ⟨U,V,hU,hV,_⟩ := flight_frame_slots
  let P := (ContinuousLinearMap.proj i).comp (U.restrictScalars ℝ)
  let J := (V.restrictScalars ℝ).comp (ContinuousLinearMap.single ℝ (fun _ => FourierLp) i)
  have hz : ∀ᵐ k ∂volume, (0:FourierLp) k = 0 := Lp.coeFn_zero ℂ 2 volume
  have hEntry (v : FourierLp) (k : Space3) (hk : (0:FourierLp) k = 0) (j : Component) :
      (Pi.single i v : Component → FourierLp) j k = (Pi.single i (v k) : Fibre) j := by
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,hk]
  refine ⟨P,J,fun u => hU u i,?_,?_⟩
  · intro v
    filter_upwards [hV (Pi.single i v),hz] with k hk hk₀
    exact hk.trans (congrArg (radialMeshFibreProjection k) (funext (hEntry v k hk₀)))
  · intro v u
    change ⟪V (Pi.single i v),u⟫_ℂ = _
    rw [flight_frame_screen_pair (hV (Pi.single i v)) (hU u),Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      rfl
    · intro j _ h
      rw [Pi.single_eq_of_ne h]
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with k hk
      rw [hk,map_zero,zero_mul]
      rfl
    · simp

private theorem entry_graph {i j : Component}
    {P : amplitudeSpace →L[ℝ] FourierLp} {J : FourierLp →L[ℝ] amplitudeSpace}
    (hP : ∀ u, ⇑(P u) =ᵐ[volume] fun k => frameRep u.val k j)
    (hJ : ∀ v, ∀ᵐ k ∂volume,
      frameRep (J v).val k = radialMeshFibreProjection k (Pi.single i (v k)))
    {R : Op} {w w' : Space3 → ℝ} (hw' : Measurable w') {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u : FourierLp, MemLp (fun k => w k • u k) 2 volume →
      MemLp (fun k => w' k • R u k) 2 volume ∧
      lpNorm (fun k => w' k • R u k) 2 volume ≤ M * lpNorm (fun k => w k • u k) 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : amplitudePoint hg = J (R (P (amplitudePoint hf)))) (hfw : Amplitude (weightedAmp f w)) :
    Amplitude (weightedAmp g w') ∧ normAmp (weightedAmp g w') ≤ M * normAmp (weightedAmp f w) := by
  let u := P (amplitudePoint hf)
  have hu : ⇑u =ᵐ[volume] fun k => f k j := by
    filter_upwards [hP (amplitudePoint hf), frameRep_ampLp hf] with k hk hfk
    exact hk.trans (congrFun hfk j)
  have hv : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (Pi.single i (R u k)) := by
    have he' : ampLp g = (J (R u)).val := congrArg Subtype.val he
    filter_upwards [frameRep_ampLp hg,hJ (R u)] with k hk hk'
    rw [← hk,he',hk']
  exact flight_frame_single_price hg hu hv hw' hfw hM (h u)

theorem flight_frame_coordinate_shift {i j : Component}
    {P Q : amplitudeSpace →L[ℝ] FourierLp} {J K : FourierLp →L[ℝ] amplitudeSpace}
    (hP : ∀ u, ⇑(P u) =ᵐ[volume] fun k => frameRep u.val k j)
    (hJ : ∀ v, ∀ᵐ k ∂volume,
      frameRep (J v).val k = radialMeshFibreProjection k (Pi.single i (v k)))
    (hQ : ∀ u, ⇑(Q u) =ᵐ[volume] fun k => frameRep u.val k i)
    (hK : ∀ v, ∀ᵐ k ∂volume,
      frameRep (K v).val k = radialMeshFibreProjection k (Pi.single j (v k)))
    {X Y : Op} {b M : ℝ} (hM : 0 ≤ M)
    (hAdj : ∀ u v, ⟪J (X (P u)),v⟫_ℂ = ⟪K (Y (Q v)),u⟫_ℂ)
    (hXY : ∀ R ∈ ({X,Y} : Set (Op)), ∀ n m : ℕ, n ≤ 8 → m ≤ 8 → m ≤ n+1 →
      let w := fun k : Space3 => 1+b*‖k‖
      ∀ u : FourierLp, MemLp (fun k => w k ^ n • u k) 2 volume →
        MemLp (fun k => w k ^ m • R u k) 2 volume ∧
        lpNorm (fun k => w k ^ m • R u k) 2 volume ≤ M * lpNorm (fun k => w k ^ n • u k) 2 volume) :
    FlightFrameShift b M (J.comp (X.comp P), K.comp (Y.comp Q)) := by
  let A := J.comp (X.comp P)
  let B := K.comp (Y.comp Q)
  let w (n : ℕ) (k : Space3) := (1+b*‖k‖)^n
  have graph (T : FrameOp) (hT : T ∈ ({A,B} : Set (FrameOp))) (n m : ℕ)
      (hn : n ≤ 8) (hm : m ≤ 8) (he : m ≤ n+1) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      amplitudePoint hg = T (amplitudePoint hf) → Amplitude (weightedAmp f (w n)) →
      Amplitude (weightedAmp g (w m)) ∧ normAmp (weightedAmp g (w m)) ≤
        M * normAmp (weightedAmp f (w n)) := by
    have hw : Measurable (w m) := by unfold w; fun_prop
    rcases mem_insert_iff.mp hT with rfl | ht
    · exact entry_graph hP hJ hw hM (hXY X (by simp) n m hn hm he) hf hg
    rw [mem_singleton_iff.mp ht]
    exact entry_graph hQ hK hw hM (hXY Y (by simp) n m hn hm he) hf hg
  have zero (f : Amp) : weightedAmp f (w 0) = f := by
    funext k
    simp only [weightedAmp,w,pow_zero,one_smul]
  have bound (T : FrameOp) (hT : T ∈ ({A,B} : Set (FrameOp))) : ‖T‖ ≤ M := by
    apply T.opNorm_le_bound hM
    intro u
    obtain ⟨f,hf,rfl⟩ := point_repr u
    obtain ⟨g,hg,he⟩ := point_repr (T (amplitudePoint hf))
    rw [← he]
    change ‖ampLp g‖ ≤ M * ‖ampLp f‖
    rw [ampLp_norm hg,ampLp_norm hf]
    have h := graph T hT 0 0 (by decide) (by decide) (by decide) hf hg he
    rw [zero,zero] at h
    exact (h hf).2
  refine ⟨⟨fun u v => ?_,bound A (by simp),bound B (by simp),?_⟩,?_⟩
  · exact (congrArg Complex.re (hAdj u v)).trans (inner_re_symm (𝕜 := ℂ) (B v) u)
  · intro n _ hn T hT w f g hf hg
    exact graph T hT n n hn hn (Nat.le_succ _) hf hg
  intro T hT f g hf hg he
  have h := graph T hT 0 1 (by decide) (by decide) (by decide) hf hg he
  rw [zero] at h
  simpa only [w,pow_one] using h hf

end QG.Scalar.Fields
