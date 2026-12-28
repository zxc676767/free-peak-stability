import TFCollapse
import TFMix

/-! Reduction to single caps and exact equality conditions. The sign
functional avoids a measurable choice of crossings for arbitrary profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

theorem reduction (h : Model I n w l) (hr : Adm I R) (hp : Rep I n R)
    (hn : mass I w (fun t => R t^n) = 1)
    (hb : ∀ a ∈ insert 0 I, D I n w (U I n w a) ≤ C*d I n w l (U I n w a)) :
    let X := fun t => R t^n
    D I n w X ≤ C*d I n w l X ∧
      (D I n w X = C*d I n w l X ↔ Equality I n w l X C) := by
  let X := fun t => R t^n
  have hx := fit_adm h.dom hr n
  obtain ⟨p,hp',he⟩ := h.dual hx hn hb
  obtain ⟨α,β,A,hα,hβ,hA,hA',hv⟩ := hp
  obtain ⟨hl,hz⟩ := h.collapse hx hp' hα hA hA' hv
  rw [he] at hl hz
  refine ⟨sub_nonneg.mp hl,fun hh => ?_,fun hh => hh.suffices h.dom⟩
  obtain ⟨a,ha,B,hB,hf⟩ := hz (sub_eq_zero.mpr hh.symm)
  obtain ⟨θ,hθ,hm⟩ := h.normalize hn ha hβ hB hf
  rcases hθ.1.eq_or_lt with h₀|h₀
  · left
    intro t ht
    rw [hm t ht,← h₀,zero_mul,zero_add,sub_zero,one_mul]
  have hi : θ ∈ Ioc (0:ℝ) 1 := ⟨h₀,hθ.2⟩
  refine Or.inr ⟨a,ha,?_,θ,hi,h.no_mixed hr ha hi hm,hm⟩
  obtain ⟨h₁,h₂⟩ := hm.scale h.dom hθ.1 l
  apply mul_left_cancel₀ h₀.ne'
  rw [← h₁,mul_left_comm,← h₂]
  exact hh

theorem reduction_pos (h : Model I n w l) (hr : Adm I R) (hp : Rep I n R)
    (hn : mass I w (fun t => R t^n) = 1)
    (hb : ∀ a ∈ insert 0 I, D I n w (U I n w a) ≤ C*d I n w l (U I n w a))
    (hd : 0 < d I n w l (fun t => R t^n)) :
    let X := fun t => R t^n
    D I n w X = C*d I n w l X ↔
    ∃ a ∈ insert 0 I, D I n w (U I n w a) = C*d I n w l (U I n w a) ∧
      ∃ θ ∈ Ioc (0:ℝ) 1, (n = 1 ∨ θ = 1) ∧ Mix I n w X a θ := by
  dsimp only
  rw [(reduction h hr hp hn hb).2,Equality,or_iff_right]
  intro he
  have hh : Mix I n w (fun t => R t^n) 0 0 := fun t ht => by simpa using he ht
  rw [(hh.scale h.dom le_rfl l).2,zero_mul] at hd
  exact lt_irrefl _ hd

end Planar.TF
