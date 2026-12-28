import LHLevel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}
variable {ι : Type*} {L : Filter ι} {F : ι → Space 2 → ℝ} {Z : ι → Space 2}
variable {D G : ι → Set (Space 2)}
variable {m : ι → Map₂}

open Metric

/-- Lower semicontinuity in dual form on the limiting summand space.
The measures, normalizations, test bodies and ambient bodies may all move.
In particular one can keep D=P, G=K even if no finite-stage level admits
P as a Minkowski summand. -/
theorem upper [L.NeBot] (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hK : Body K) (hP : Body P)
    (he : Tendsto (fun i => hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0))
    (hD : Tendsto (fun i => hausdorffDist P (D i)) L (𝓝 0))
    (hG : Tendsto (fun i => hausdorffDist K (G i)) L (𝓝 0))
    (hR : 0≤R)
    (hp : ∀ᶠ i in L, Body (D i) ∧ Body (G i) ∧ Summand (G i) (D i) R)
    (hb : length K P < b) :
    ∀ᶠ i in L, Eval s u v F Z m D i < b := by
  have hv := limit_volume hs h hF hm hK he
  have hl := level_data hs h hF Z hm
  have hA := hl.mono fun _ hi => body hi.2.1
  have h₁ := hp.mono fun _ hi => hi.1
  have h₂ := hp.mono fun _ hi => hi.2.1
  have h₃ := mixed_limit hK hK hA h₂ he hG
  rw [diagonal hK,hv] at h₃
  have h₄ := volume_limit hK h₂ hG
  rw [hv] at h₄
  have hx {B : ι → Set (Space 2)} {c : ℝ} (hB : ∀ᶠ i in L, Body (B i))
      (hu : Tendsto (fun i => mixed (Dlevel s u v F Z m v i) (B i)) L (𝓝 c)) :
      Tendsto (fun i => mixed (refB s u v F Z i) (m i ⁻¹' B i)) L (𝓝 c) := by
    refine hu.congr' ?_
    filter_upwards [hm,hl,hB] with i hi hi' hi''
    exact (mixed_pull hi (hi'.1 _ (h.lo.trans h.hi)).compact hi''.compact).symm
  have hy {B : ι → Set (Space 2)} {c : ℝ} (hB : ∀ᶠ i in L, Body (B i))
      (hu : Tendsto (fun i => volume.real (B i)) L (𝓝 c)) :
      Tendsto (fun i => volume.real (m i ⁻¹' B i)) L (𝓝 c) := by
    refine hu.congr' ?_
    filter_upwards [hm,hB] with i hi hi'
    exact (vol_pull hi hi'.compact).symm
  have hh := limit_bound (G:=fun i => m i ⁻¹' G i) (D:=fun i => m i ⁻¹' D i)
    hs h hF hR (hx h₂ h₃) (hy h₂ h₄)
    (hx h₁ (mixed_limit hK hP hA h₁ he hD)) (hy h₁ (volume_limit hP h₁ hD))
    ((hp.and hm).mono fun i hi => ⟨hi.1.1.pull _,hi.1.2.1.pull _,
      hi.1.2.2.pull hi.2 hi.1.2.1 hi.1.1⟩) hb
  filter_upwards [hm,hl,h₁,hh] with i hi hi' hd hi''
  rwa [eval_pull h i hi hd hi'.1]

theorem dual_limsup [L.NeBot] (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hK : Body K) (he : Tendsto (fun i => hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0))
    (hP : Body P) (hR : 0≤R) (hp : Summand K P R) :
    limsup (fun i => (Eval s u v F Z m (fun _ => P) i : EReal)) L ≤
      (Real.sqrt ((mixed K P)^2-volume.real P) : EReal) := by
  apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro t ht
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real ht
  have hc (A : Set (Space 2)) : Tendsto (fun _ : ι => hausdorffDist A A) L (𝓝 0) := by
    simp
  have hb := upper (G:=fun _ => K) (D:=fun _ => P) hs h hF hm hK hP he (hc P) (hc K) hR
    (Eventually.of_forall fun _ => ⟨hP,hK,hp⟩) (EReal.coe_lt_coe_iff.mp hr)
  exact hb.mono fun _ hi => ((EReal.coe_lt_coe_iff.mpr hi).trans hr').le

end Planar.LH
