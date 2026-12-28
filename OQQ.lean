import OQMixed

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

/-- The normalized second mixed-volume form on differences of supports.
At volume one this is M(g)^2−V(K[n−2],g,g) with g=h_D−h_C. -/
def Q (K C D : Set (Space (m+2))) :=
  (linear K C D/(((m+2:ℕ):ℝ)*volume.real K))^2 -
  quadratic K C D/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*volume.real K)

theorem identify (ha : PR.Solid X) (hb : PR.Solid Y) (hc : PR.Solid Z) (hd : PR.Solid W)
    (h : Diff X Y Z W a) (h₀ : 0<a) (ht : t∈Ioo (0:ℝ) 1) :
    Q (ON.segment X Y t) Z W=energy X Y a t := by
  obtain ⟨h₁,h₂⟩ := variation ha hb hc hd h h₀ ht
  rw [Q,h₁,h₂,energy,ON.curvature,logSlope,←value ha hb (Ioo_subset_Icc_self ht)]
  have hp := pos ha hb (Ioo_subset_Icc_self ht)
  field_simp
  ring

theorem mix_self (hk : PR.Solid K) (ht : t∈Icc (0:ℝ) 1) : ON.segment K K t=K := by
  apply eq_support (stable hk hk ht) hk
  intro p
  rw [support hk hk ht]
  ring

theorem Near.same (h : Near K U) (h' : Near K V)
    (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (hv : ∀ j, PR.Solid (V j))
    (ht : t∈Icc (0:ℝ) 1) :
    Near K (fun j => ON.segment (U j) (V j) t) := by
  simpa only [mix_self hk ht] using h.mix h' hk hk hu hv ht

theorem continuous_Q (hk : PR.Solid X) (hc : PR.Solid Z) (hd : PR.Solid W)
    (hl : ∀ j, PR.Solid (L j)) (hs : ∀ j, PR.Solid (S j)) (ht : ∀ j, PR.Solid (T j))
    (hL : Near X L) (hS : Near Z S) (hT : Near W T) :
    Tendsto (fun j => Q (L j) (S j) (T j)) atTop (𝓝 (Q X Z W)) := by
  have hi : (1/2:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have h₁ := path_jet hk hc hl hs hL hS (fun _ => 0) 0 tendsto_const_nhds
  have h₂ := path_jet hk hd hl ht hL hT (fun _ => 0) 0 tendsto_const_nhds
  have h₃ := path_jet hk (middle hc hd) hl (fun j => middle (hs j) (ht j)) hL
    (hS.mix hT hc hd hs ht hi) (fun _ => 0) 0 tendsto_const_nhds
  have hu := h₂.2.1.sub h₁.2.1
  have hv := ((h₂.2.2.add h₁.2.2).sub (h₃.2.2.const_mul 2)).const_mul 2
  have hm := hL.mass hk hl
  have hp := hk.pos
  exact ((hu.div (hm.const_mul ((m+2:ℕ):ℝ)) (by positivity)).pow 2).sub
    (hv.div (hm.const_mul (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))) (by positivity))

theorem constant_near (A : Set (Space n)) : Near A (fun _ => A) := by
  simp only [Near,hausdorffDist_self_zero]
  exact tendsto_const_nhds

theorem energy_limit (hx : PR.Solid X)
    (ha : ∀ j, PR.Solid (S j)) (hb : ∀ j, PR.Solid (T j))
    (hS : Near X S) (hT : Near X T)
    (hz : PR.Solid Z) (hw : PR.Solid W)
    {F G : ℕ → Set (Space (m+2))}
    (hf : ∀ j, PR.Solid (F j)) (hg : ∀ j, PR.Solid (G j))
    (hF : Near Z F) (hG : Near W G) (hδ : ∀ j, 0<δ j)
    (he : ∀ j, Diff (S j) (T j) (F j) (G j) (δ j))
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => energy (S j) (T j) (δ j) t) atTop (𝓝 (Q X Z W)) := by
  have hi := Ioo_subset_Icc_self ht
  exact (continuous_Q hx hz hw (fun j => stable (ha j) (hb j) hi) hf hg
    (hS.same hT hx ha hb hi) hF hG).congr (fun j =>
      identify (ha j) (hb j) (hf j) (hg j) (he j) (hδ j) ht)

end Planar.OQ
