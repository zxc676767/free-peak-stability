import KDPair
import KGProfile
import KTTransfer
import JSNonflat

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KG Dimension ND BP Ref CX Asymptotics
open scoped Pointwise

theorem small : KT.Small := by
  intro A B hA hB ca cb ha hb δ hp hs hc
  let S := KG.profile hA ca (show 0<volume.real A by rw [ha];norm_num)
  let T := KG.profile hB cb (show 0<volume.real B by rw [hb];norm_num)
  have hK : IsCompact (middle A B) := (hA.smul _).add (hB.smul _)
  have hC : Convex ℝ (middle A B) := (ca.smul _).add (cb.smul _)
  let z := (T.left,T.hi 0)
  have hsub : AffineMap.homothety z (1/2:ℝ) '' A ⊆ middle A B := by
    rintro _ ⟨x,hx,rfl⟩
    have hh : AffineMap.homothety z (1/2:ℝ) x = (1/2:ℝ) • x+(1-1/2:ℝ) • z := by
      ext <;> simp [AffineMap.homothety_apply] <;> ring
    rw [hh]
    exact mid_mem hx T.first
  have hv : 0 < volume.real (middle A B) := by
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub hK.measure_lt_top.ne)
    rw [Measure.real,Measure.addHaar_image_homothety,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    change 0 < _ * volume.real A
    rw [ha]
    positivity
  let R := KG.profile hK hC hv
  obtain ⟨h₁,h₂⟩ := pair_bound S T R ha hb hp hs hc
  obtain ⟨w,hw⟩ := volume_compare S T ha hb
  exact ⟨w,_,dpos S T,h₁,hw.trans h₂⟩

theorem planar_bm : JS.QuantitativeBM 2 := KT.transfer small

variable {s : ℝ}

theorem density_bound (hs : 0<1+(↑(2:ℕ):ℝ)*s) :
    ∃ C > 0, ∀ f : Space 2 → ℝ, Law s f → FP.dist s f ≤ C*Real.sqrt (V.errorV s f) :=
  JS.global_dist (by decide : 0<2) hs planar_bm

theorem plane (hs : 0<1+(↑(2:ℕ):ℝ)*s) :
    ∃ C > 0, ∀ ε ≥ 0, FP.modulus 2 s ε ≤ C*Real.sqrt ε :=
  JS.global_modulus (by decide : 0<2) hs planar_bm

theorem planar_order (hs : 0<1+(↑(2:ℕ):ℝ)*s) :
    FP.modulus 2 s =Θ[𝓝[>] (0:ℝ)] Real.sqrt :=
  JS.sqrt_order (by decide : 2≤2) hs planar_bm
end Planar.KD
