import HDLowLimit
import HDHighLimit
import HDParameters

/-! The matched log-concave endpoints at a fixed fraction of the dimension.
The sequences are constructed from the scalar equations, with no equations
or positivity assumptions needed at dimension zero. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Planar.HD
open BP

variable {θ : ℝ} {a c : ℕ → ℝ}

theorem low_shift (ht : θ ∈ Ioo (0:ℝ) 1) (hp : ∀ᶠ n in atTop, 0 < a n)
    (he : ∀ᶠ n in atTop, avg n (BP.low 0 (a n)) = θ*(n:ℝ)) :
    Tendsto (fun n : ℕ => a n-θ*(n:ℝ)) atTop (𝓝 (θ/(1-θ))) := by
  have hx := low_scale ht hp he
  have h0 : Tendsto (fun n => L n 0 (a n)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hp] with n ha
    exact (L_zero n ha).symm
  have h1 := L_next ht hp hx 0 h0
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one] at h1
  apply h1.congr'
  filter_upwards [hp,he,eventually_gt_atTop 0] with n ha h hn
  rw [L_one hn ha,h]

theorem matched_sequences (ht : θ ∈ Ioo (0:ℝ) 1) :
    ∃ a c : ℕ → ℝ, ∀ n : ℕ, 0 < n →
      0 < a n ∧ 0 < c n ∧ (1-θ)*n = deficit n (a n) ∧ (1-θ)*n = c n-r n (c n) ∧
      avg n (BP.low 0 (a n)) = θ*n ∧ avg n (BP.high 0 (c n)) = θ*n := by
  have h (n : ℕ) : ∃ a c : ℝ, 0 < n →
      0 < a ∧ 0 < c ∧ (1-θ)*n = deficit n a ∧ (1-θ)*n = c-r n c ∧
      avg n (BP.low 0 a) = θ*n ∧ avg n (BP.high 0 c) = θ*n := by
    by_cases hn : 0 < n
    · have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      have hm : θ*n ∈ Ioo (0:ℝ) n :=
        ⟨mul_pos ht.1 hn',mul_lt_of_lt_one_left hn' ht.2⟩
      obtain ⟨⟨a,⟨ha,h₁⟩,_⟩,⟨c,⟨hc,h₂⟩,_⟩⟩ := parameters hn hm
      exact ⟨a,c,fun _ => ⟨ha,hc,by linarith only [h₁],by linarith only [h₂],
        (low_equation hn ha).mp h₁,(high_equation n hc).mp h₂⟩⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose a c he using h
  exact ⟨a,c,he⟩

theorem matched_limits (ht : θ ∈ Ioo (0:ℝ) 1) :
    ∃ a c : ℕ → ℝ,
    (∀ n : ℕ, 0 < n → 0 < a n ∧ 0 < c n ∧
      (1-θ)*n = deficit n (a n) ∧ (1-θ)*n = c n-r n (c n) ∧
      avg n (BP.low 0 (a n)) = θ*n ∧ avg n (BP.high 0 (c n)) = θ*n) ∧
    Tendsto (fun n : ℕ => a n-θ*n) atTop (𝓝 (θ/(1-θ))) ∧
    Tendsto (fun n : ℕ => c n-(1-θ)*n) atTop (𝓝 0) ∧
    Tendsto (fun n => var n (BP.low 0 (a n))) atTop (𝓝 ((θ/(1-θ))^2)) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)-var n (BP.high 0 (c n)))/leading θ n) atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)-var n (BP.high 0 (c n))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)-var n (BP.high 0 (c n))) atTop (𝓝 0) := by
  obtain ⟨a,c,h⟩ := matched_sequences ht
  have he := (eventually_gt_atTop (0:ℕ)).mono h
  have ha := he.mono fun _ h => h.1
  have hc := he.mono fun _ h => h.2.1
  have hm := he.mono fun _ h => h.2.2.2.2.1
  have hu := he.mono fun _ h => h.2.2.2.2.2
  refine ⟨a,c,h,low_shift ht ha hm,?_,low_limit ht ha hm,high_limit ht hc hu⟩
  apply (r_zero ht hc hu).congr'
  filter_upwards [he] with n hn
  linarith only [hn.2.2.2.1]

end Planar.HD
