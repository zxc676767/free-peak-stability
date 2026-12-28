import MVVariation
import MTIntegral

/-! Keep all lower moments fixed while approximating an additional
moment. Strict concavity rules out equality with any finite spline. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT
open Var
variable {I : Set ℝ} {R S w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}

theorem strict_not_spline (hd : Dom I) (h : StrictConcaveOn ℝ I S) {j : ℕ} {b : Bool} :
    ¬ Spline I S j b := by
  rintro ⟨α,β,A,u,_,_,hA,he,_⟩
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨y,hy,hm⟩ := (insert x A).exists_min_image id ⟨x,Finset.mem_insert_self _ _⟩
  simp only [id_eq] at hm
  have hy' : y ∈ I := by
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    exact (hA _ hy).1
  have hp := hd.pos _ hy'
  have hu := hd.lower hy' (show 0 < y/2 by positivity) (by linarith)
  have hh := h.2 hu hy' (by linarith) (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by ring)
  simp only [smul_eq_mul] at hh
  have hc (t : ℝ) (ht : 0 < t) (ht' : t ≤ y) :
      S t = α + β*t + ∑ a ∈ A, u a * min t a := he t (hd.lower hy' ht ht')
  have el (t : ℝ) (ht : t ≤ y) :
      (∑ a ∈ A, u a * min t a) = (∑ a ∈ A, u a)*t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [min_eq_left (ht.trans (hm a (Finset.mem_insert_of_mem ha)))]
  rw [he _ hu,he _ hy',hc _ (by positivity) (by linarith),el _ (by linarith),
    el y le_rfl,el _ (by linarith)] at hh
  linarith

theorem variation_extra (h : System I n w η (k+1)) (hr : Adm I R) :
    (∀ ε > (0:ℝ), ∃ S, Adm I S ∧ StrictConcaveOn ℝ I S ∧
      J I n w η k S = J I n w η k R ∧
      |mom I n w (η (k+1)) S - mom I n w (η (k+1)) R| < ε) ∨
    ∃ c : Fin (k+1) → ℝ, c ≠ 0 ∧
      (∀ S, Adm I S → 0 ≤ ∫ t in I, (combo η c t * R t ^ (n-1) * w t) * S t) ∧
      (∫ t in I, (combo η c t * R t ^ (n-1) * w t) * R t) = 0 := by
  let h' := h.restrict (Nat.le_succ k)
  by_cases hc : 0 ∈ interior (C I n w η k R)
  · left
    obtain ⟨S,a,hf⟩ := frame_exists h' hr hc
    intro ε hε
    let M := mom I n w (η (k+1))
    have hm : ContinuousAt (fun x => M (chart R S a x)) 0 := by
      have hh := poly_deriv h.dom (weight_test h (Fin.last (k+1))) (growth h.dom hr)
        (fun j => growth_sub (growth h.dom (hf.adm j)) (growth h.dom hr)) (coeff a)
      convert hh.continuousAt using 1
      funext x
      apply integral_congr_ae
      filter_upwards with t
      simp only [Fin.val_last,chart]
      ring
    have hz : chart R S a 0 = R := path_zero
    have hv : {x | |M (chart R S a x) - M R| < ε} ∈ 𝓝 0 :=
      (hm.sub continuousAt_const).abs (gt_mem_nhds (by simp [hz,hε]))
    have hn := path_close h.dom
      (fun j => growth_sub (growth h.dom (hf.adm j)) (growth h.dom hr)) (coeff a) R hε
    have ho := local_open (hf.deriv h' hr) hf.coeff_pos (inter_mem hn hv)
    obtain ⟨x,⟨⟨⟨hx,_⟩,he⟩,hp⟩,heq⟩ := interior_subset ho
    rw [hz] at heq
    have hh := hf.strict_chart h.dom hr hx hp
    exact ⟨_,hh.1,hh.2,heq,he⟩
  exact Or.inr (Var.dual h' hr hc)

end Planar.MT
