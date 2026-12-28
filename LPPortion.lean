import LPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Chain
variable (D : Chain μ)

theorem part {g : Ω → ℝ} {a : ℝ} (hg : Integrable g μ) (hp : q<p)
    (hb : ∀ᵐ ω ∂μ, D.τ ω ∈ Ioc q p → g ω ∈ Icc (0:ℝ) (a*D.m ω)) :
    D.tail g q - D.tail g p ∈ Icc (0:ℝ) (a*(D.x q-D.x p)) := by
  have hi (h : Ω → ℝ) (hh : Integrable h μ) :
      D.tail h q - D.tail h p = ∫ ω, D.cut h q ω - D.cut h p ω ∂μ :=
    (integral_sub (D.cut_int hh q) (D.cut_int hh p)).symm
  have hc : ∀ᵐ ω ∂μ, D.cut g q ω - D.cut g p ω ∈ Icc (0:ℝ)
      (a*(D.cut D.m q ω - D.cut D.m p ω)) := by
    filter_upwards [hb] with ω h
    simp only [cut_eval]
    split_ifs with hq ht ht
    · simp
    · simpa only [sub_zero] using h ⟨hq,not_lt.mp ht⟩
    · exact (hq (hp.trans ht)).elim
    · simp
  rw [hi _ hg,x,hi _ D.mass,← integral_const_mul]
  refine ⟨integral_nonneg_of_ae (hc.mono (fun _ h => h.1)),?_⟩
  exact integral_mono_ae ((D.cut_int hg q).sub (D.cut_int hg p))
    (((D.cut_int D.mass q).sub (D.cut_int D.mass p)).const_mul a)
    (hc.mono (fun _ h => h.2))

theorem lin {g : Ω → ℝ} (hg : Integrable g μ) (a b p : ℝ) :
    D.tail (fun ω => a*D.m ω-b*(D.τ ω*D.m ω)-g ω) p =
      a*D.x p-b*(D.y p-D.c)-D.tail g p := by
  have hc : D.cut (fun ω => a*D.m ω-b*(D.τ ω*D.m ω)-g ω) p =
      fun ω => a*D.cut D.m p ω - b*D.cut (fun v => D.τ v * D.m v) p ω - D.cut g p ω := by
    funext ω
    simp only [cut_eval]
    split <;> simp
  have hi : Integrable (fun ω => a*D.cut D.m p ω - b*D.cut (fun v => D.τ v * D.m v) p ω) μ :=
    ((D.cut_int D.mass p).const_mul a).sub ((D.cut_int D.moment p).const_mul b)
  rw [y,add_sub_cancel_left,x,tail,hc]
  dsimp only
  rw [integral_sub hi
    (D.cut_int hg p),integral_sub ((D.cut_int D.mass p).const_mul a)
    ((D.cut_int D.moment p).const_mul b),integral_const_mul,integral_const_mul]
  rfl
end Chain

end Planar.LP
