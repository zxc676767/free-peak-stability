import HDLowFinal
import HDHighFinal
import BPMatch

/-! The two scalar matching equations of the log-concave region
theorem, including uniqueness of the roots. -/
noncomputable section
open MeasureTheory Set
namespace Planar.HD
open BP
variable {m a c : ℝ} {n : ℕ}

theorem low_equation (hn : 0 < n) (ha : 0 < a) :
    (n:ℝ)-m = deficit n a ↔ avg n (BP.low 0 a) = m := by
  rw [← (low_formula hn ha).1]
  constructor <;> intro h <;> linarith only [h]

theorem high_equation (n : ℕ) (hc : 0 < c) :
    (n:ℝ)-m = c-r n c ↔ avg n (BP.high 0 c) = m := by
  rw [← (high_formula n hc).1]
  constructor <;> intro h <;> linarith only [h]

theorem parameters (hn : 0 < n) (hm : m ∈ Ioo (0:ℝ) n) :
    (∃! a, 0 < a ∧ (n:ℝ)-m = deficit n a) ∧
    (∃! c, 0 < c ∧ (n:ℝ)-m = c-r n c) := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have hm' : m ∈ Ioo (0:ℝ) (Center.mu n 0) := by simpa [Center.mu,Nat.card_Icc] using hm
  obtain ⟨a,⟨⟨ha,_⟩,he⟩,hu⟩ := low_match hn hs hm'
  obtain ⟨c,⟨hc,hf⟩,hv⟩ := high_match hn hs hm'
  refine ⟨⟨a,⟨ha,(low_equation hn ha).mpr he⟩,?_⟩,
    ⟨c,⟨hc,(high_equation n hc).mpr hf⟩,?_⟩⟩
  · rintro x ⟨hx,e⟩
    exact hu x ⟨⟨hx,by simp⟩,(low_equation hn hx).mp e⟩
  · rintro y ⟨hy,e⟩
    exact hv y ⟨hy,(high_equation n hy).mp e⟩

theorem log_endpoints (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (he : (n:ℝ)-m = deficit n a) (hf : (n:ℝ)-m = c-r n c) :
    avg n (BP.low 0 a) = m ∧ avg n (BP.high 0 c) = m ∧
    var n (BP.low 0 a) = m-(a-m)*((n:ℝ)-m) ∧
    var n (BP.high 0 c) = (n:ℝ)-m*r n c := by
  have h₁ := (low_equation hn ha).mp he
  have h₂ := (high_equation n hc).mp hf
  exact ⟨h₁,h₂,by rw [(low_formula hn ha).2,h₁],by rw [(high_formula n hc).2,h₂]⟩

theorem high_dim_one (hc : 0 < c) (hm : avg 1 (BP.high 0 c) = m) :
    var 1 (BP.high 0 c) = 2*m-m^2 := by
  obtain ⟨hd,hv⟩ := high_formula 1 hc
  rw [hm] at hd hv
  have he : r 1 c = c^2/(1+c) := by
    norm_num [r,S,Finset.sum_range_succ]
  rw [he,Nat.cast_one] at hd hv
  have hh : 0 < 1+c := by positivity
  have hm' : m = 1/(1+c) := by
    field_simp at hd ⊢
    linarith only [hd]
  rw [hv,hm']
  field_simp
  ring

end Planar.HD
