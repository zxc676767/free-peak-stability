import BBUVol
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}


theorem shell_diff (K W : Set (Space n)) (p : Space n) (ha : 0<a) :
    volume.real (BL.shell K p a \ BL.shell W p a) = a^n * volume.real (K \ W) := by
  rw [← BL.shell_vol _ p ha.le]
  congr 1
  ext x
  rw [mem_diff,BL.shell_iff ha,BL.shell_iff ha,BL.shell_iff ha]
  rfl

theorem shell_eq (W : Set (Space n)) (p : Space n) (u d : ℝ) :
    BL.shell (NJ.center W p) (d • p) (u+d) = BL.shell W (-(u • p)) (u+d) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨p+z,hz,by dsimp;module⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z-p,show p+(z-p)∈W by simpa using hz,by dsimp;module⟩

theorem shell_mix (K P : Set (Space n)) (p : Space n) (hu : 0<u) (hd : 0<d) :
    u • NJ.center K p + d • P =
      BL.shell (ON.segment K P (d/(u+d))) (-(u • p)) (u+d) := by
  have ha := add_pos hu hd
  have h₁ : (u+d)*(1-d/(u+d))=u := by field_simp
  have h₂ : (u+d)*(d/(u+d))=d := mul_div_cancel₀ _ ha.ne'
  have eq (x y : Space n) :
      -(u • p) + (u+d) • ((1-d/(u+d)) • x+(d/(u+d)) • y) = u • (x-p)+d • y := by
    rw [smul_add,smul_smul,smul_smul,h₁,h₂];module
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨p+x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    exact (eq _ _).trans (by rw [add_sub_cancel_left])
  rintro ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨x-p,show p+(x-p)∈K by simpa using hx,rfl⟩,_,⟨y,hy,rfl⟩,(eq x y).symm⟩

theorem actual_level (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (hu : 0<u) (hd : 0<d) (p : Space n) :
    u • NJ.center (cut n ε) p + d • cut n η =
      BL.shell (cut n (ε+d*(η-ε)*(u+d)⁻¹)) (-(u • p)) (u+d) := by
  have ht : d/(u+d)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (add_pos hu hd)).mpr (le_add_of_nonneg_left hu.le)⟩
  rw [shell_mix _ _ _ hu hd,segment_eq hn hε hη he.le ht,div_eq_mul_inv]
  ring_nf

end Planar.BBU
