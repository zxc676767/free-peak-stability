import OQSwitch

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

theorem left (hb : PR.Solid B) : ON.segment A B 0=A := by
  rw [ON.segment,sub_zero,one_smul,Set.zero_smul_set hb.nonempty,add_zero]

theorem right (ha : PR.Solid A) : ON.segment A B 1=B := by
  rw [ON.segment,sub_self,one_smul,Set.zero_smul_set ha.nonempty,zero_add]

theorem start (ha : PR.Solid A) (hb : PR.Solid B) :
    (path A B).eval 0=volume.real A := by
  rw [value ha hb ⟨le_rfl,zero_le_one⟩,left hb]

def stage (A B C D : Set (Space n)) (s : ℝ) :=
  path (ON.segment A (mid C D) s) (ON.segment B (mid C D) s)

theorem shift (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hd : PR.Solid D)
    (h : Diff A B C D a) (h₀ : 0<a) (ht : t∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1)
    (hu : t-stepSize a s∈Icc (0:ℝ) 1) (hv : t+stepSize a s∈Icc (0:ℝ) 1) :
    (stage A B C D s).eval (t-stepSize a s)=(path (ON.segment A B t) C).eval s ∧
    (stage A B C D s).eval (t+stepSize a s)=(path (ON.segment A B t) D).eval s ∧
    (stage A B C D s).eval t=(path (ON.segment A B t) (mid C D)).eval s := by
  have ht' := Ioo_subset_Icc_self ht
  have hs' := Ioo_subset_Icc_self hs
  have hm := middle hc hd
  have hk := stable ha hb ht'
  have hj (r v : ℝ) (hr : r∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
      (he : v=t+(2*r-1)*stepSize a s) :
      (stage A B C D s).eval v=(path (ON.segment A B t) (ON.segment C D r)).eval s := by
    rw [stage,value (stable ha hm hs') (stable hb hm hs') hv,value hk (stable hc hd hr) hs',
      switch ha hb hc hd h h₀ ht' hs hr hv he]
  exact ⟨by simpa only [left hd] using hj 0 _ ⟨le_rfl,zero_le_one⟩ hu (by ring),
    by simpa only [right hc] using hj 1 _ ⟨zero_le_one,le_rfl⟩ hv (by ring),
    hj (1/2) _ (by constructor <;> norm_num) ht' (by ring)⟩

def shrink (j : ℕ) := 1/(((j+1:ℕ):ℝ)+1)

theorem shrink_in (j : ℕ) : shrink j∈Ioo (0:ℝ) 1 := by
  unfold shrink
  constructor
  · positivity
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<((j+1:ℕ):ℝ)+1)).mpr (by push_cast;linarith)

theorem shrink_lim : Tendsto shrink atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

theorem stage_lim (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hd : PR.Solid D) :
    Jet (fun j => stage A B C D (shrink j)) (path A B) := by
  have hm := middle hc hd
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  exact path_jet ha hb (fun j => stable ha hm (hi j)) (fun j => stable hb hm (hi j))
    (collapse ha hm hi shrink_lim) (collapse hb hm hi shrink_lim)

theorem steps (h₀ : 0<a) (ht : t∈Ioo (0:ℝ) 1) :
    (∀ j, 0<stepSize a (shrink j)) ∧
    Tendsto (fun j => stepSize a (shrink j)) atTop (𝓝 0) ∧
    Tendsto (fun j => stepSize a (shrink j)/shrink j) atTop (𝓝 (1/(2*a))) ∧
    (∀ᶠ j in atTop, t-stepSize a (shrink j)∈Icc (0:ℝ) 1 ∧
      t+stepSize a (shrink j)∈Icc (0:ℝ) 1) := by
  have hw (j) := div_pos (shrink_in j).1 (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) h₀)
    (sub_pos.mpr (shrink_in j).2))
  have hg := (shrink_lim.const_sub 1).const_mul (2*a)
  rw [sub_zero,mul_one] at hg
  have hl : Tendsto (fun j => stepSize a (shrink j)) atTop (𝓝 0) := by
    simpa only [zero_div] using shrink_lim.div hg (by positivity)
  refine ⟨hw,hl,?_,?_⟩
  · refine (tendsto_const_nhds.div hg (by positivity)).congr fun j => ?_
    rw [stepSize,div_right_comm (shrink j),div_self (shrink_in j).1.ne']
    rfl
  have hu := hl.const_sub t
  have hv := hl.const_add t
  rw [sub_zero] at hu
  rw [add_zero] at hv
  exact (hu.eventually (Icc_mem_nhds ht.1 ht.2)).and (hv.eventually (Icc_mem_nhds ht.1 ht.2))

end Planar.OQ
