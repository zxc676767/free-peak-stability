import LARef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

def kernel (s u v x : ℝ) :=
  Real.exp (-x)*(T s x-T s u)*(T s x-T s v)*q u v x

theorem kernel_integral (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    IntegrableOn (kernel s u v) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), kernel s u v x)=T s u*T s v*moment 2 (T s) 0 := by
  have hi := (raw_moment hs h).1
  have hj := (raw_moment (smaller hs (by decide : 1≤2)) h).1
  have hk := (raw_moment (smaller hs (by decide : 0≤2)) h).1
  have he : kernel s u v = (fun x => raw 2 s u v x-(T s u+T s v)*raw 1 s u v x+
      (T s u*T s v)*raw 0 s u v x) := by
    ext x
    unfold kernel raw
    ring
  have hh : IntegrableOn (fun x => raw 2 s u v x-(T s u+T s v)*raw 1 s u v x) (Ioi 0) :=
    hi.sub (hj.const_mul _)
  obtain ⟨h₁,h₂,h₃⟩ := reference hs h
  rw [he]
  refine ⟨hh.add (hk.const_mul _),?_⟩
  rw [integral_add hh (hk.const_mul _),integral_sub hi (hj.const_mul _),
    integral_const_mul,integral_const_mul,h₁,h₂,h₃]
  ring

theorem window {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (hu : 0<u) (v : ℝ)
    (he : e < ∫ x in Ioi (0:ℝ), g x) :
    ∃ a b, 0<a ∧ a≤u ∧ v≤b ∧ e < ∫ x in Icc a b, g x := by
  let S := fun n : ℕ => Icc (min u (1/((n:ℝ)+1))) (max v ((n:ℝ)+1))
  have hm : Monotone S := by
    intro n m h
    have h₁ : (n:ℝ)+1≤m+1 := by exact_mod_cast Nat.succ_le_succ h
    exact Icc_subset_Icc (min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) h₁))
      (max_le_max le_rfl h₁)
  have heq : (⋃ n, S n)=Ioi 0 := by
    ext x
    rw [mem_iUnion,mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      exact (lt_min hu (by positivity)).trans_le hn.1
    intro hx
    obtain ⟨n,hn⟩ := exists_nat_gt (max x (1/x))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
    refine ⟨n,(min_le_right _ _).trans ?_,le_trans (by linarith only [h₁]) (le_max_right _ _)⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hx).mp h₂,hx]
  have ht := tendsto_setIntegral_of_monotone (s:=S) (f:=g) (μ:=volume)
    (fun _ => measurableSet_Icc) hm (by rwa [heq])
  rw [heq] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_nhds he)).exists
  exact ⟨_,_,lt_min hu (by positivity),min_le_left _ _,le_max_left _ _,hn⟩

end Planar.LA
