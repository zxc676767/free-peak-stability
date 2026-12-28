import BBZResult
import BAVLaw
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBZ
open Dimension ND HG BL Ref
variable {n : ℕ} {s y t C a r u v : ℝ} {K P W : Set (Space n)} {x : Space n}
  {f g : Space n → ℝ} {G H : ℕ → Space n → ℝ} {d : ℕ → ℝ}

variable {B : ℝ}

/-- Normalization along a sequence. The level-volume hypothesis allows the
origin of the expansion to be any point of the base. -/
theorem peak_volume (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0,
      volume.real (level (G j) y)=volume.real (T s y • K+d j • P)) :
    Tendsto (fun j => M (G j)) atTop (𝓝 ((volume.real K*FG.J n s 0)⁻¹)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨Q,hP,h₀,he⟩ := OU.positive_polynomial hk hp
  let V := volume.real K
  let x := NI.first (m+2) V Q
  let z := NI.second (m+2) V Q
  let A := NI.tail V Q
  have hm : ∀ᶠ j in atTop, M (G j)*V*FG.series m s x z (FG.rest m s A) (d j) 0=1 := by
    filter_upwards [hG] with j hj
    rw [← FG.poly_moment hs x z A (d j) (by decide : 0 ≤ 2)]
    refine (FG.volume_rules (P:=FG.poly m x z A (d j) ∘ T s) (by omega) hs hj.1 ?_).1
    intro y hy
    have hu := T_pos s hy
    have ht := div_pos (hd j) hu
    rw [hj.2 y hy,OU.mixed_volume hk hp hu (hd j),←OU.positive_volume hk hp ht,←he _ ht.le]
    exact NI.poly_formula hP hk.pos h₀ hu (d j)
  have h : Continuous (fun t => V*FG.series m s x z (FG.rest m s A) t 0) := by
    unfold FG.series FG.rest
    fun_prop
  have h' := (h.continuousAt (x:=0)).tendsto.comp hd'
  simp only [FG.series,mul_zero,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0)] at h'
  refine (h'.inv₀ (mul_pos hk.pos (FG.J_pos hs)).ne').congr' ?_
  filter_upwards [hm] with j hj
  rw [mul_assoc] at hj
  have hv := ((eq_div_iff (right_ne_zero_of_mul_eq_one hj)).mpr hj).symm
  rw [one_div] at hv
  exact hv

theorem peak (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+d j • P) :
    Tendsto (fun j => M (G j)) atTop (𝓝 ((volume.real K*FG.J n s 0)⁻¹)) :=
  peak_volume hn hs hk hp hd hd' (hG.mono fun _ hj =>
    ⟨hj.1,fun y hy => congrArg volume.real (hj.2 y hy)⟩)

theorem peak_marked {F : ℝ → Space n → ℝ} (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0)) (hf : BAV.Realizes s K P x F) :
    Tendsto (fun j => M (F (d j))) atTop (𝓝 ((volume.real K*FG.J n s 0)⁻¹)) :=
  peak_volume (G:=F ∘ d) hn hs hk hp hd hd' (Eventually.of_forall fun j =>
    ⟨(hf _ (hd j)).1,fun _ hy => BAV.level_volume hf (hd j) hy.le⟩)

theorem cap (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hp : PR.Solid P)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K+d j • P)
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ C*d j)
    (hB : 2*C*volume.real K*FG.J n s 0 < B) :
    ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*d j) ≤ B := by
  have hm := peak hn hs hk hp hd hd' hG
  have ht := (hm.inv₀ (inv_pos.mpr (mul_pos hk.pos (FG.J_pos hs))).ne').const_mul (2*C)
  rw [inv_inv,←mul_assoc] at ht
  filter_upwards [hG,htv,ht.eventually_lt_const hB] with j hj hv hb
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2))
    (mul_pos hj.1.M_eq.1 (hd j)).le).trans ?_
  rw [←mul_assoc,mul_div_mul_right _ _ (hd j).ne',div_eq_mul_inv]
  exact hb.le

end Planar.BBZ

