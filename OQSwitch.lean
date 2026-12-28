import OQPath
import NPGap

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NP

theorem subset_support (ha : PR.Solid A) (hb : PR.Solid B)
    (h : ∀ p, supVal A p≤supVal B p) : A⊆B := by
  intro x hx
  by_contra hz
  obtain ⟨p,c,hp,hc⟩ := geometric_hahn_banach_closed_point hb.convex hb.compact.isClosed hz
  obtain ⟨y,hy,he,_⟩ := sup_bound hb p
  exact not_lt.mpr ((sup_mem ha hx p).trans ((h p).trans_eq he)) ((hp y hy).trans hc)

theorem eq_support (ha : PR.Solid A) (hb : PR.Solid B) (h : ∀ p, supVal A p=supVal B p) :
    A=B := Subset.antisymm (subset_support ha hb (fun p => (h p).le))
      (subset_support hb ha (fun p => (h p).ge))

theorem support (ha : PR.Solid A) (hb : PR.Solid B)
    (ht : t∈Icc (0:ℝ) 1) (p : Space n →L[ℝ] ℝ) :
    supVal (ON.segment A B t) p=(1-t)*supVal A p+t*supVal B p := by
  obtain ⟨a,ha',he,hmax⟩ := sup_bound ha p
  obtain ⟨b,hb',hf,hmax'⟩ := sup_bound hb p
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,hg,hmax''⟩ := sup_bound (stable ha hb ht) p
  rw [hg,he,hf,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply le_antisymm (add_le_add (mul_le_mul_of_nonneg_left (hmax _ hx) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hmax' _ hy) ht.1))
  have hu : (1-t) • a+t • b ∈ ON.segment A B t := 
    Set.add_mem_add (Set.smul_mem_smul_set ha') (Set.smul_mem_smul_set hb')
  simpa only [map_add,map_smul,smul_eq_mul] using hmax'' _ hu

theorem control (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1)
    {M : ℝ} (hm : ∀ x∈A, ‖x‖≤M) (hn : ∀ x∈B, ‖x‖≤M) :
    hausdorffDist A (ON.segment A B t) ≤ t*(|M|+|M|) := by
  have h (x) (hx : x∈A) (y) (hy : y∈B) :
      dist ((1-t) • x+t • y) x≤t*(|M|+|M|) := by
    rw [dist_eq_norm,sub_smul,one_smul,show x-t • x+t • y-x=t • (y-x) by rw [smul_sub];abel,
      norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
      ((hn y hy).trans (le_abs_self M)) ((hm x hx).trans (le_abs_self M)))) ht.1
  refine hausdorffDist_le_of_mem_dist (mul_nonneg ht.1 (by positivity)) ?_ ?_
  · intro x hx
    obtain ⟨y,hy⟩ := hb.nonempty
    exact ⟨_,Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy),
      by rw [dist_comm];exact h _ hx _ hy⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨x,hx,h x hx y hy⟩

theorem collapse (ha : PR.Solid A) (hb : PR.Solid B) (hδ : ∀ j, δ j∈Icc (0:ℝ) 1)
    (h : Tendsto δ atTop (𝓝 0)) : Near A (fun j => ON.segment A B (δ j)) := by
  obtain ⟨M,hM⟩ := (ha.compact.union hb.compact).exists_bound_of_continuousOn continuous_id.continuousOn
  have hh := h.mul_const (|M|+|M|)
  rw [zero_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => hausdorffDist_nonneg) (fun j => control hb (hδ j)
      (fun x hx => hM x (Or.inl hx)) (fun x hx => hM x (Or.inr hx)))

def Diff (A B C D : Set (Space n)) (a : ℝ) :=
  ∀ p, supVal B p-supVal A p=a*(supVal D p-supVal C p)

def mid (C D : Set (Space n)) := ON.segment C D (1/2)

theorem middle (hc : PR.Solid C) (hd : PR.Solid D) : PR.Solid (mid C D) :=
  stable hc hd (by constructor <;> norm_num)

def stepSize (a s : ℝ) := s/(2*a*(1-s))

theorem switch (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hd : PR.Solid D)
    (h : Diff A B C D a) (h₀ : 0<a) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1)
    (hr : r∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : v=t+(2*r-1)*stepSize a s) :
    ON.segment (ON.segment A (mid C D) s) (ON.segment B (mid C D) s) v =
      ON.segment (ON.segment A B t) (ON.segment C D r) s := by
  have hm := middle hc hd
  have hs' := Ioo_subset_Icc_self hs
  refine eq_support (stable (stable ha hm hs') (stable hb hm hs') hv)
    (stable (stable ha hb ht) (stable hc hd hr) hs') ?_
  intro p
  rw [support (stable ha hm hs') (stable hb hm hs') hv,support ha hm hs',support hb hm hs',
    support (stable ha hb ht) (stable hc hd hr) hs',support ha hb ht,support hc hd hr,
    mid,support hc hd (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num),he,stepSize,
    show supVal B p=supVal A p+a*(supVal D p-supVal C p) by linarith only [h p]]
  have hh := sub_pos.mpr hs.2
  field_simp
  ring

end Planar.OQ
