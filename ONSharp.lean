import ONMid
import ONResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

variable {m : ℕ} {U V : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

theorem samples (G : ∀ j, Data (U j) (V j))
    (hU : ∀ j, volume.real (U j)=1) (hV : ∀ j, volume.real (V j)=1)
    (hm : ∃ M : ℝ, ∀ j, volume.real (segment (U j) (V j) (1/2))-1≤M*δ j^2) :
    Samples U V δ := by
  obtain ⟨M,hM⟩ := hm
  intro t ht
  refine ⟨2^(m+2)*M,?_⟩
  intro j
  rw [mul_assoc]
  exact ((G j).midpoint_bound (hU j) (hV j) ht).trans
    (mul_le_mul_of_nonneg_left (hM j) (by positivity))

/-- For unit volumes, the entire sequence of chord bounds requires only
control of one scalar volume excess per pair. The curvature hypothesis
is pointwise in the open interpolation interval. -/
theorem sharp (G : ∀ j, Data (U j) (V j)) (hδ : ∀ j, 0<δ j)
    (h₀ : Tendsto δ atTop (𝓝 0))
    (hU : ∀ j, volume.real (U j)=1) (hV : ∀ j, volume.real (V j)=1)
    (hm : ∃ M : ℝ, ∀ j, volume.real (segment (U j) (V j) (1/2))-1≤M*δ j^2)
    {E : ℝ} (hE : ∀ r∈Ioo (0:ℝ) 1, ∀ c<E, ∀ᶠ j in atTop, c≤(G j).energy (δ j) r)
    (ht : t∈Ioo (0:ℝ) 1)
    (ha : a<((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*E) :
    ∀ᶠ j in atTop, a*δ j^2<volume.real (segment (U j) (V j) t)-1 := by
  have hh := transfer G hδ h₀ (samples G hU hV hm) hE le_rfl le_rfl ht
    (a:=a) (by simpa only [sub_zero] using ha)
  filter_upwards [hh] with j hj
  have hu : segment (U j) (V j) 0=U j := by
    rw [segment,sub_zero,one_smul,Set.zero_smul_set (G j).H.right.nonempty,add_zero]
  have hv : segment (U j) (V j) 1=V j := by
    rw [segment,sub_self,one_smul,Set.zero_smul_set (G j).H.left.nonempty,zero_add]
  simp only [chord,excess,hu,hv,hU j,hV j,sub_self,zero_div,mul_zero,add_zero,sub_zero] at hj
  exact (lt_div_iff₀ (sq_pos_of_pos (hδ j))).mp hj

theorem select {A B : Set (Space (m+2))}
    (ha : PR.Solid A) (hb : PR.Solid B) (ha' : Polytope A) (hb' : Polytope B)
    (hA : volume.real A=1) (hB : volume.real B=1) :
    ∃ G : Data A B, ∀ δ>0, ∀ t∈Ioo (0:ℝ) 1, ∃ r∈Ioo (0:ℝ) 1,
      ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*δ^2*G.energy δ r ≤
        volume.real (segment A B t)-1 := by
  obtain ⟨G⟩ := data_exists ha hb ha' hb'
  exact ⟨G,fun _ hδ _ ht => G.select hA hB hδ ht⟩

end Planar.ON
