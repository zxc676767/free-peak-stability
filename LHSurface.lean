import LHUpper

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

variable {J : Set (Space 2)} {p g k : ℝ}

/-- The two residuals for the planar dual test scaled by B-A. The notation
p,g,k here corresponds to B-c, c-A_* and c-A respectively. -/
theorem residuals (hK : Body K) (hP : Body P) (hJ : Body J)
    (hv : volume.real K=1) (hp : mixed K P=p) (hs : 0≤p+g)
    (hsum : P+J=(p+g) • K) (k : ℝ) :
    p^2-(length K P)^2=volume.real P ∧
    g*k-(length K P)^2=(p+k)*mixed J K-mixed J P := by
  have hx := mixed_sq hK hP
  rw [hv,one_mul] at hx
  have h₁ := add hP hJ hP
  have h₂ := add hP hJ hK
  rw [hsum,smul hK hP hs,diagonal hP,hp] at h₁
  rw [hsum,smul hK hK hs,diagonal hK,hv,symm P K,hp] at h₂
  have hy : mixed J K=g := by linarith only [h₂]
  unfold length
  rw [Real.sq_sqrt hx,hp,hy]
  constructor <;> linarith only [h₁]

theorem sharp_length (hK : Body K) (hP : Body P) (hJ : Body J)
    (hv : volume.real K=1) (hp : mixed K P=p) (hs : 0≤p+g)
    (hsum : P+J=(p+g) • K)
    (hw : mixed J P≤(p+k)*mixed J K) :
    length K P ≤ min p (Real.sqrt (g*k)) := by
  have hu := (residuals hK hP hJ hv hp hs hsum k).2
  have hb : (length K P)^2≤g*k := by linarith only [hu,hw]
  have hk : PR.Solid K := ⟨hK.compact,hK.convex,hv.symm ▸ zero_lt_one⟩
  exact le_min ((length_le hk hP).trans_eq hp)
    ((Real.sqrt_sq (show 0≤length K P from Real.sqrt_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hb))

theorem surface_limsup [L.NeBot] (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hF : Tendsto F L (near 2 s)) (hm : ∀ᶠ i in L, MeasurePreserving (m i) volume volume)
    (hK : Body K) (he : Tendsto (fun i => Metric.hausdorffDist K (Dlevel s u v F Z m v i)) L (𝓝 0))
    (hP : Body P) (hJ : Body J) (hp : mixed K P=p) (h₀ : 0≤p+g)
    (hsum : P+J=(p+g) • K) (hw : mixed J P≤(p+k)*mixed J K) :
    limsup (fun i => (Eval s u v F Z m (fun _ => P) i : EReal)) L ≤
      (min p (Real.sqrt (g*k)) : EReal) := by
  have hv := limit_volume hs h hF hm hK he
  exact (dual_limsup hs h hF hm hK he hP h₀ (summand_of_eq hK hP hJ h₀ hsum)).trans
    (EReal.coe_le_coe_iff.mpr (sharp_length hK hP hJ hv hp h₀ hsum hw))

end Planar.LH
