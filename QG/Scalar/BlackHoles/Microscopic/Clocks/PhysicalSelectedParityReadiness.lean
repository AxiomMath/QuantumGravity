import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedSource
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityHighBodyGraph

/-! The original selected mesh rate with the parity rank and occupation budgets. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Live Opening)
open QG.Scalar.Records (refiningMesh)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedParitySource

open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedBodyWidth (width width_gt_ports filling_le_half_width)
open PhysicalStationaryOpening (StageDesign roundedCutoffExponent)
open PhysicalStationaryLevelFilling (MeshFilling)
open PhysicalInstalledParityFilling (MountedMesh MountedLevel Installed)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {τ : ℝ} {k : ℕ}

abbrev parityWidth (W : StageFilling B p τ k) (D : StageDesign) : ℝ :=
  width k D (W.count + 3)

abbrev OriginalMesh (W : StageFilling B p τ k) (D : StageDesign)
    {s : IdleLaw.Setting} (P : Opening B s) :=
  MeshFilling p P τ (width k D W.count / 2) W.rate W.count W.exteriorRadius W.bound

abbrev ParityMesh (W : StageFilling B p τ k) (D : StageDesign)
    {s : IdleLaw.Setting} (P : Opening B s) :=
  MountedMesh p P τ (parityWidth W D / 2) (refiningMesh k).rate W.count W.exteriorRadius
    (fun n => Real.sqrt 2 * W.bound n)

/-- Fix the hard family and the original collar before selecting the dyad.
The graph quantifies over the actual parity-installed full angular bodies. -/
structure Fixed (W : StageFilling B p τ k) (D : StageDesign) where
  hard : ℝ → x.H.E
  physical : ∀ m > 0, BodyPlacement.Hard x b m τ (parityWidth W D) (hard m)
  graph : ∀ σ > (0:ℝ), ∀ q > (0:ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
    ∀ s : Live B, s.val.1 = j → ∀ m,
      σ*r j ≤ mass s.val m → threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
      ∀ (P : Opening B s.val) {Cf : ℝ}
        (M : MountedMesh p P τ Cf (refiningMesh k).rate W.count W.exteriorRadius
          (fun n => Real.sqrt 2 * W.bound n))
        (hf : Assigned x f) (hr : 1 < parityWidth W D ∧ τ ∈ Ioc 0 (1/2048))
        (I : Installed M hf hr hard),
      I.assembly.install.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l

theorem exists_fixed (W : StageFilling B p τ k) (D : StageDesign)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) : Nonempty (Fixed W D) := by
  have hC : 0 < parityWidth W D :=
    (by norm_num : (0:ℝ) < 392).trans (width_gt_ports k D (W.count + 3))
  obtain ⟨hard, hHard, hGraph⟩ := PhysicalInstalledParityFilling.exists_hard_with_live_interior
    (B := B) p (rate := (refiningMesh k).rate) (bound := fun n => Real.sqrt 2 * W.bound n)
    hτ hτ' hC W.count_pos.le W.exteriorRadius_pos W.exteriorRadius_lt
  exact ⟨⟨hard, hHard, hGraph⟩⟩

variable {W : StageFilling B p τ k} {D : StageDesign} (H : Fixed W D)

def Fixed.GraphReady (j : ℕ) : Prop :=
  ∀ s : Live B, s.val.1 = j → ∀ m,
    roundedCutoffExponent k*r j ≤ mass s.val m →
    threshold s.val < mass s.val m → mass s.val m ≤ 2*s.val.2.1 →
    ∀ (P : Opening B s.val) (M : ParityMesh W D P)
      (hf : Assigned x f) (hr : 1 < parityWidth W D ∧ τ ∈ Ioc 0 (1/2048))
      (I : Installed M hf hr H.hard),
    I.assembly.install.interior m (dagger b.b*mass s.val m) (r j^(1/4:ℝ))
      (r j^(-((k:ℝ)+1))) k

/-- The half-width pays the three extra legs, and the strict gap in the
original shell pays the compression at the original selected mesh rate. -/
structure Fixed.Ready (j : ℕ) : Prop where
  geometry : PhysicalSelectedBodyWidth.Ready B τ k D (W.count+3) j
  mounted : ∀ key : Live B, key.val.1 = j → ∀ P : Opening B key.val,
    P.d.rate ≤ (refiningMesh k).rate → ∀ M : OriginalMesh W D P,
    ∃ V : ParityMesh W D P, ∀ i, MountedLevel.FromCompression (M.level i) (V.atLevel i)
  graph : H.GraphReady j

theorem Fixed.eventually_ready (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j in atTop, H.Ready j := by
  have hRate : 0 < W.rate := ((refiningMesh k).positive.2.2.2.2.2.1).trans W.rate_lt
  have hσ : 0 < roundedCutoffExponent k := by unfold roundedCutoffExponent; positivity
  have hMount := PhysicalInstalledParityFilling.eventually_mount_mesh
    (B := B) (Cf := width k D W.count / 2) (count := W.count) (ext := W.exteriorRadius) p hτ hτ' hRate W.rate_lt W.bound_nonneg
  filter_upwards [PhysicalSelectedBodyWidth.eventually_ready (B := B) p hτ
    (hτ'.trans (by norm_num)) k D (W.count+3), hMount,
    H.graph (roundedCutoffExponent k) hσ ((k:ℝ)+1) (by positivity) k]
    with j hGeom hMount hGraph
  refine ⟨hGeom, ?_, fun s hs m hm ht hTop P V hf hr I =>
    hGraph s hs m hm ht hTop P V hf hr I⟩
  intro key hKey P hMesh M
  exact hMount key hKey P hMesh M (filling_le_half_width k D (W.count+3))

end QG.Scalar.Microscopic.PhysicalSelectedParitySource
