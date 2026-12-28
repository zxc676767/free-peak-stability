import BAVCut

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

variable {x : Space n} {t a b d : ℝ}

def depth (x : Space n) := (n:ℝ)-total n x

def ray (x : Space n) (d : ℝ) :=
  corner n 1-(d/depth x) • (corner n 1-x)

theorem depth_sum (x : Space n) : depth x=∑ i, (1-x i) := by
  simp [depth,total_apply,Finset.sum_sub_distrib]

theorem ray_mem (hn : 1<n) (hx : x∈box n) (hd : 0<depth x)
    (hε : 0<ε) (hl : ε≤d) (hu : d≤2) : ray x d∈cut n ε := by
  have hi : (2:ℝ)≤n := by exact_mod_cast hn
  have hp := hε.trans_le hl
  constructor
  · intro i
    have he : 1-x i≤depth x := by
      rw [depth_sum]
      exact Finset.single_le_sum (f:=fun j => 1-x j)
        (fun j _ => sub_nonneg.mpr (hx j).2) (Finset.mem_univ i)
    have hr := mul_le_mul_of_nonneg_left he (div_pos hp hd).le
    rw [div_mul_cancel₀ _ hd.ne'] at hr
    have h₀ := mul_nonneg (div_pos hp hd).le (sub_nonneg.mpr (hx i).2)
    change 1 - d/depth x*(1-x i)∈Icc (-1:ℝ) 1
    exact ⟨by linarith only [hu,hr],by linarith only [h₀]⟩
  change |total n (ray x d)| ≤ width n ε
  rw [ray,map_sub,map_smul,smul_eq_mul,map_sub,total_corner,mul_one,
    show (n:ℝ)-total n x=depth x from rfl,div_mul_cancel₀ _ hd.ne',
    abs_of_nonneg (sub_nonneg.mpr (hu.trans hi))]
  exact sub_le_sub_left hl _

theorem blend_ray (x : Space n) (hd : 0<depth x) (a b t : ℝ)
    (h : (1-t)*a+t*b=depth x) :
    (1-t) • ray x a+t • ray x b=x := by
  have hs : (1-t)*(a/depth x)+t*(b/depth x)=1 := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,h,div_self hd.ne']
  rw [ray,ray,smul_sub (1-t),smul_sub t,smul_smul,smul_smul,sub_add_sub_comm,←add_smul,
    sub_add_cancel,one_smul,←add_smul,hs,one_smul,sub_sub_cancel]

theorem upper_segment (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hle : ε≤η) (ht : t∈Icc (0:ℝ) 1) (hx : x∈cut n (ε+t*(η-ε)))
    (hu : width n η<total n x) : x∈ON.segment (cut n ε) (cut n η) t := by
  have hh : ε+t*(η-ε)≤depth x := by
    unfold depth
    have hm : total n x≤width n (ε+t*(η-ε)) := (le_abs_self _).trans hx.2
    unfold width at hm; linarith only [hm]
  have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr hle)
  have h₂ : depth x<η := by unfold depth;unfold width at hu;linarith only [hu]
  have h₃ : 0<depth x := by linarith only [hε.1,h₁,hh]
  let a := depth x-t*(η-ε)
  let b := depth x+(1-t)*(η-ε)
  have ha : ray x a∈cut n ε :=
    ray_mem hn hx.1 h₃ hε.1 (by unfold a;linarith only [hh])
      (by unfold a;linarith only [h₁,h₂,hη.2])
  have hb : ray x b∈cut n η :=
    ray_mem hn hx.1 h₃ hη.1 (by unfold b;linarith only [hh])
      (by unfold b;linarith only [h₁,h₂,hη.2,hε.1])
  exact ⟨_,Set.smul_mem_smul_set ha,_,Set.smul_mem_smul_set hb,
    blend_ray x h₃ a b t (by unfold a b;ring)⟩

theorem segment_eq (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1)
    (hle : ε≤η) (ht : t∈Icc (0:ℝ) 1) :
    ON.segment (cut n ε) (cut n η) t=cut n (ε+t*(η-ε)) := by
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    change (1-t) • a+t • b ∈ cut n (ε+t*(η-ε))
    have hp := sub_nonneg.mpr ht.2
    constructor
    · intro i
      exact convex_Icc _ _ (ha.1 i) (hb.1 i) hp ht.1 (by ring)
    change |total n ((1-t) • a+t • b)| ≤ _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg ht.1]
    refine (add_le_add (mul_le_mul_of_nonneg_left (show |total n a|≤width n ε from ha.2) hp)
      (mul_le_mul_of_nonneg_left (show |total n b|≤width n η from hb.2) ht.1)).trans_eq ?_
    unfold width;ring
  intro hx
  by_cases hr : width n η<total n x
  · exact upper_segment hn hε hη hle ht hx hr
  by_cases hl : width n η< -total n x
  · obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩ := upper_segment hn hε hη hle ht (cut_neg hx)
      (by rwa [map_neg])
    refine ⟨_,Set.smul_mem_smul_set (cut_neg ha),_,Set.smul_mem_smul_set (cut_neg hb),?_⟩
    dsimp only at he ⊢
    rw [smul_neg,smul_neg,← neg_add,he,neg_neg]
  have hh : |total n x| ≤ width n η :=
    abs_le.mpr ⟨neg_le.mp (not_lt.mp hl),not_lt.mp hr⟩
  have h₁ : x∈cut n ε := ⟨hx.1,hh.trans (sub_le_sub_left hle _)⟩
  have h₂ : x∈cut n η := ⟨hx.1,hh⟩
  refine ⟨_,Set.smul_mem_smul_set h₁,_,Set.smul_mem_smul_set h₂,?_⟩
  dsimp only
  rw [←add_smul,sub_add_cancel,one_smul]

end Planar.BAV