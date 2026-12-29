import Z7NLimit
import Z7DLimit
import Z7PRealize
import Z7NLower
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open QP
variable {c D β : ℝ}

theorem calibrated (h : Z7P.Good c D) : ready c D := by
  intro m hm k hk
  exact ⟨_,Z7P.full_cert h hm hk⟩

/-- One measure on the countable product, chosen before every prefix.
The limit is a concrete normal convolution with a bounded non-Gaussian term. -/
theorem exact_process (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ (P : Measure SeqR) (p : Family) (g : Series P p) (d : ℕ → ℕ)
      (Q : ProbabilityMeasure ℝ),
      PL.LC P ∧
      (∀ m : ℕ, ∀ ι : Fin m ↪ ℕ, JB.HasDensity (P.map (fun x i => x (ι i)))) ∧
      (∀ m : ℕ, ∀ A : SeqR →L[ℝ] Vec m, Function.Surjective A →
        P.map A ≪ volume ∧ JB.HasDensity (P.map A)) ∧
      (∀ n : ℕ, varN P p n = β*n) ∧
      StrictMono d ∧ (∀ j, 0 < d j) ∧
      Tendsto (g.normalized ∘ d) atTop (𝓝 Q) ∧
      (∀ m s : ℝ, (Q : Measure ℝ) ≠ QE.normal.map (fun x => m+s*x)) ∧
      (∃ t : ℝ, 0 < t ∧ Moments (Q : Measure ℝ) (fun x => x) 1 t) ∧
      ¬Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  have hc : Real.sqrt β ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hβ.1,by simpa using Real.sqrt_lt_sqrt hβ.1.le hβ.2⟩
  obtain ⟨D,h⟩ := Z7P.good_exists hc
  have H := calibrated h
  obtain ⟨p,g,hv⟩ := (good_blocks h H).series
  rw [Real.sq_sqrt hβ.1.le] at hv
  refine ⟨_,p,g,JP.endAt 1,asProb (target (Real.sqrt β) D) (target_prob _ _),g.lc,
    fun _ ι => JB.coordinate_projection g ι,
    fun m A hh => ⟨g.linear_ac m A hh,JB.linear_projection g A hh⟩,
    hv,ends_strict,?_,weak h H g,target_not_normal h,⟨_,(normalized_limit h).1,(normalized_limit h).2⟩,
    failure h H g⟩
  intro j
  rw [JP.endAt,JP.offset_succ,one_mul]
  exact Nat.add_pos_right _ (JP.width_pos j)

/-- Every replacement of the dimension term by a sequence of smaller order
fails eventually, even at zero deficit. -/
theorem no_smaller_dimension {r : ℕ → ℝ}
    (hr : Tendsto (fun n => r n * Real.sqrt n) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Dimension.Space n → ℝ,
      ND.Law 0 f ∧ BL.variance f = n ∧ 0 < BL.variance f ∧
      C*(r n + (1 - BL.variance f / n)) < QC.kol f := by
  obtain ⟨k,hk,hl⟩ := dimension_order
  have ht := hr.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hl,ht.eventually (gt_mem_nhds hk),eventually_gt_atTop 0] with n hn ht' hp
  obtain ⟨f,hf,hv,hd⟩ := hn
  refine ⟨f,hf,hv,by rw [hv]; positivity,?_⟩
  rw [hv,div_self (by positivity : (n:ℝ) ≠ 0),sub_self,add_zero]
  apply lt_of_lt_of_le _ hd
  rw [lt_div_iff₀ (by positivity),mul_assoc]
  exact ht'

end Planar.Z7N