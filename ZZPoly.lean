import ZZPDivided
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.ZZ
open OP
variable {n : ℕ} {a b c D r X Y : ℕ → ℝ} {C u v K Q : ℝ}

/-- Two controlled heights fix one common subsequence and one affine
variation, even though the original comparison was clipped at zero. -/
theorem volume_expand (hn : 0<n) (hc : 0<C) (hc' : Tendsto c atTop (𝓝 C))
    (hD : ∀ j,0<D j) (hD' : Tendsto D atTop (𝓝 0))
    (_hr : ∀ j,0<r j) (hr' : Tendsto r atTop (𝓝 0))
    (hu : 0<u) (hv : u<v) {B : ℝ}
    (h : ∀ t∈({u,v}:Set ℝ), ∀ᶠ j in atTop,
      |c j*(t+2*r j)^n - (max (a j*t+b j) 0)^n| ≤ B*D j) :
    ∃ (p : ℕ → ℕ) (A L : ℝ), StrictMono p ∧ ∀ t>0,
      Tendsto (fun j => (c (p j)*(t+2*r (p j))^n -
        (max (a (p j)*t+b (p j)) 0)^n)/D (p j)) atTop
        (𝓝 (t^(n-1)*(A*t+L))) := by
  let k := C^((n:ℝ)⁻¹)
  have hk : 0<k := Real.rpow_pos_of_pos hc _
  let X := fun t j => c j^((n:ℝ)⁻¹)*(t+2*r j)
  let Y := fun t j => a j*t+b j
  let F := fun t j => (X t j^n-(max (Y t j) 0)^n)/D j
  have hX (t : ℝ) : Tendsto (X t) atTop (𝓝 (k*t)) := by
    have hl := (hc'.rpow_const (p:=(n:ℝ)⁻¹) (Or.inl hc.ne')).mul
      ((hr'.const_mul 2).const_add t)
    rwa [mul_zero,add_zero] at hl
  have heq (t : ℝ) : ∀ᶠ j in atTop, X t j^n = c j*(t+2*r j)^n := by
    filter_upwards [hc'.eventually_const_lt hc] with j hj
    exact (mul_pow _ _ n).trans (congrArg (· * (t+2*r j)^n)
      (Real.rpow_inv_natCast_pow hj.le hn.ne'))
  have hb (t : ℝ) (ht : t∈({u,v}:Set ℝ)) :
      ∀ᶠ j in atTop, F t j∈Icc (-B) B := by
    filter_upwards [h t ht,heq t] with j hj he
    apply abs_le.mp
    unfold F Y
    rwa [he,abs_div,abs_of_pos (hD j),div_le_iff₀ (hD j)]
  let H := fun j => (F u j,F v j)
  have hH : ∀ᶠ j in atTop, H j∈Icc (-B) B ×ˢ Icc (-B) B :=
    (hb u (by simp)).and (hb v (by simp))
  obtain ⟨⟨P,Q⟩,_,p,hp,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hH.frequently
  let R := fun t => (n:ℝ)*(k*t)^(n-1)
  let G := fun t j => (X t (p j)-Y t (p j))/D (p j)
  have hG (t z : ℝ) (ht : 0<t) (hz : Tendsto (F t ∘ p) atTop (𝓝 z)) :
      Tendsto (G t) atTop (𝓝 (z/R t)) :=
    recover (Y:=Y t ∘ p) hn (mul_pos hk ht) ((hX t).comp hp.tendsto_atTop)
      (fun j => hD (p j)) (hD'.comp hp.tendsto_atTop) hz
  have h₁ := hG u P hu ((continuous_fst.tendsto _).comp hlim)
  have h₂ := hG v Q (hu.trans hv) ((continuous_snd.tendsto _).comp hlim)
  let m := (Q/R v-P/R u)/(v-u)
  let l := P/R u-m*u
  let f := (n:ℝ)*k^(n-1)
  refine ⟨p,f*m,f*l,hp,?_⟩
  intro t ht
  have ht' : Tendsto (G t) atTop (𝓝 (m*t+l)) := by
    have hl := (((h₂.sub h₁).div_const (v-u)).mul_const (t-u)).add h₁
    rw [show (Q/R v-P/R u)/(v-u)*(t-u)+P/R u=m*t+l by unfold l m;ring] at hl
    refine hl.congr' (Eventually.of_forall fun j => ?_)
    have hd := hD (p j)
    have hd' := sub_pos.mpr hv
    unfold G X Y
    field_simp
    ring
  have hpow := repower (Y:=Y t ∘ p) n (mul_pos hk ht) ((hX t).comp hp.tendsto_atTop)
    (fun j => hD (p j)) (hD'.comp hp.tendsto_atTop) ht'
  rw [show (m*t+l)*((n:ℝ)*(k*t)^(n-1))=t^(n-1)*(f*m*t+f*l) by
    unfold f;rw [mul_pow];ring] at hpow
  refine hpow.congr' ?_
  filter_upwards [hp.tendsto_atTop.eventually (heq t)] with j hj
  simp only [Function.comp_apply,hj,Y]

end Planar.ZZ
