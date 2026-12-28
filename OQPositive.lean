import OQQ

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

theorem along (hx : PR.Solid X) (hy : PR.Solid Y) (ha : ∀ j, PR.Solid (S j))
    (hb : ∀ j, PR.Solid (T j)) (hS : Near X S) (hT : Near Y T) 
    (a : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Tendsto (fun j => energy (S j) (T j) a t) atTop (𝓝 (energy X Y a t)) := by
  have hp := pos hx hy ht
  obtain ⟨h₀,h₁,h₂⟩ := path_jet hx hy ha hb hS hT (fun _ => t) t tendsto_const_nhds
  exact (((h₁.div (h₀.const_mul ((m+2:ℕ):ℝ)) (by positivity)).pow 2).sub
    (h₂.div (h₀.const_mul (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))) (by positivity))).div_const _

theorem nn (hx : PR.Solid X) (hy : PR.Solid Y) (a : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    0≤energy X Y a t := by
  obtain ⟨S,hs,hS⟩ := sequence hx
  obtain ⟨T,hv,hT⟩ := sequence hy
  refine ge_of_tendsto (along hx hy (fun j => (hs j).1) (fun j => (hv j).1) hS hT a
    (Ioo_subset_Icc_self ht)) (Eventually.of_forall fun j => ?_)
  obtain ⟨G⟩ := data_exists (hs j).1 (hv j).1 (hs j).2.1 (hv j).2.1
  rw [←data_energy G a ht]
  exact G.nn a ht

theorem realize (hx : PR.Solid X) (hz : PR.Solid Z) (hw : PR.Solid W)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => energy (ON.segment X Z (shrink j)) (ON.segment X W (shrink j))
      (shrink j) t) atTop (𝓝 (Q X Z W)) := by
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  refine energy_limit hx (fun j => stable hx hz (hi j)) (fun j => stable hx hw (hi j))
    (collapse hx hz hi shrink_lim) (collapse hx hw hi shrink_lim) hz hw
    (fun _ => hz) (fun _ => hw) (constant_near _) (constant_near _)
    (fun j => (shrink_in j).1) ?_ ht
  intro j p
  rw [support hx hw (hi j),support hx hz (hi j)]
  ring

theorem positive (hx : PR.Solid X) (hz : PR.Solid Z) (hw : PR.Solid W) : 0≤Q X Z W := by
  have ht : (1/2:ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  exact ge_of_tendsto (realize hx hz hw ht) (Eventually.of_forall fun j =>
    nn (stable hx hz (hi j)) (stable hx hw (hi j)) _ ht)

end Planar.OQ
