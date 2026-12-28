import MTLayer
import MTPrimitive

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

theorem Adm.represent (hr : Adm I R) (hd : Dom I) :
    ∃ (α β : ℝ) (a : ℝ → ℝ), 0 ≤ α ∧ 0 ≤ β ∧ Measurable a ∧
      (∀ u, a u = 0 ∨ a u ∈ I) ∧
      ∀ t ∈ I, IntegrableOn (fun u => min t (a u)) (Ioi 0) ∧
        R t = α + β*t + ∫ u in Ioi (0:ℝ), min t (a u) := by
  let β := sInf (rd R '' I)
  let d := fun t => rd R t - β
  have hn := hd.nonempty.image (rd R)
  have hb : ∀ y ∈ rd R '' I, 0 ≤ y := by
    rintro _ ⟨t,ht,rfl⟩
    exact hr.rd_nn hd ht
  have hp : 0 ≤ β := le_csInf hn hb
  have hg : Dec I d := by
    refine ⟨hd,fun t ht => sub_nonneg.mpr (csInf_le ⟨0,hb⟩ (mem_image_of_mem _ ht)),
      fun x hx y hy hxy => sub_le_sub (hr.rd_anti hd hx hy hxy) le_rfl,?_⟩
    intro u hu
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
      (show β < u + β from lt_add_of_pos_left _ hu)
    exact ⟨x,hx,sub_lt_iff_lt_add.mpr he⟩
  obtain ⟨α,hα,he⟩ := hr.intercept hd
  refine ⟨α,β,cutoff I d,hα,hp,hg.cut_meas,fun u => (hg.cut_spec u).imp And.left And.left,?_⟩
  intro t ht
  have hi := (hr.primitive hd ht).1
  have hj : IntegrableOn (fun _ : ℝ => β) (Ioc 0 t) := integrable_const _
  have hv := hg.layer ht (hi.sub hj)
  refine ⟨hv.1,?_⟩
  rw [hv.2,he t ht]
  unfold d
  rw [integral_sub hi hj,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,
    max_eq_left (hd.pos _ ht).le]
  ring

end Planar.MT
