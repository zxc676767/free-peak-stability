import LDSecant

noncomputable section
open Set Filter
open scoped Topology
namespace Planar.QB
variable {n : ℕ}

theorem power_secant (hn : 0<n) (u v d : ℝ) :
    ∃ w ∈ Icc (min u v) (max u v), (u^n-v^n)/d = (n:ℝ)*w^(n-1)*((u-v)/d) := by
  obtain ⟨w,hw,he⟩ := LD.secant n hn u v
  unfold LD.primitive at he
  rw [←sub_div,div_eq_iff (by positivity : (n:ℝ)≠0)] at he
  refine ⟨w,hw,?_⟩
  rw [he]
  ring

theorem power_tendsto (hn : 0<n) {u v d : ℕ→ℝ} {r a : ℝ}
    (hu : Tendsto u atTop (𝓝 r)) (hv : Tendsto v atTop (𝓝 r))
    (hd : Tendsto (fun j => (u j-v j)/d j) atTop (𝓝 (r*a))) :
    Tendsto (fun j => (u j^n-v j^n)/d j) atTop (𝓝 ((n:ℝ)*r^n*a)) := by
  choose w hw he using fun j => power_secant hn (u j) (v j) (d j)
  have hw' : Tendsto w atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hu.min hv)
      (by simpa using hu.max hv) (fun j => (hw j).1) (fun j => (hw j).2)
  have hl := ((hw'.pow (n-1)).const_mul (n:ℝ)).mul hd
  rw [show (n:ℝ)*r^(n-1)*(r*a) = (n:ℝ)*r^n*a by
    rw [show r^n=r^(n-1)*r by rw [←pow_succ,Nat.sub_add_cancel hn]]
    ring] at hl
  exact hl.congr' (Eventually.of_forall fun j => (he j).symm)

theorem power_bound (hn : 0<n) {u v d M B : ℝ}
    (hu : 0<u) (hv : 0<v) (hu' : u≤M) (hv' : v≤M)
    (hd : |(u-v)/d|≤B) : |(u^n-v^n)/d| ≤ (n:ℝ)*M^(n-1)*B := by
  obtain ⟨w,hw,he⟩ := power_secant hn u v d
  have hw' := (lt_min hu hv).trans_le hw.1
  have hM := hu.trans_le hu'
  rw [he,abs_mul,abs_of_pos (by positivity : 0<(n:ℝ)*w^(n-1))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw'.le (hw.2.trans (max_le hu' hv')) _) (by positivity))
    hd (abs_nonneg _) (by positivity)

end Planar.QB
