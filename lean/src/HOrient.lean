import HSign
import Mathlib.Analysis.BoundedVariation
open Set MeasureTheory Metric Filter Topology
noncomputable section
namespace Morrey

theorem lineDerivative (a : CrossCode) (x : ℝ) :
    HasDerivAt (lineAt a) (if a.1 = 0 then e1 else e0) x := by
  have h : lineAt a = fun r : ℝ => lineAt a 0 + r • (if a.1 = 0 then e1 else e0) := by
    funext r
    ext i
    fin_cases i <;> by_cases k : a.1 = 0 <;> simp [lineAt,k,e0,e1,pair]
  rw [h]
  simpa using ((hasDerivAt_id' x).smul_const (if a.1 = 0 then e1 else e0)).const_add (lineAt a 0)

theorem lineTransverse (a : CrossCode) (x : ℝ) (t : Plane) {b : ℝ}
    (h : (b • t) a.1 = -1) : areaSign 0 t (deriv (lineAt a) x) ≠ 0 := by
  rw [(lineDerivative a x).deriv]
  have n : t a.1 ≠ 0 := by
    intro j
    change b*t a.1 = -1 at h
    rw [j,mul_zero] at h
    norm_num at h
  rcases a with ⟨i,a⟩
  fin_cases i <;> simp [areaSign,e0,e1,pair] at n ⊢ <;> exact n

theorem accumulatingIntervals (S : Set ℝ) (a b : ℝ → ℝ) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ r : ℝ, a x < min 0 r → max 0 r < b x →
      ∃ U ⊆ S, NeBot (𝓝[U \ {x}] x) ∧ ∃ δ > (0:ℝ),
        ∀ y ∈ U, ∀ s ∈ uIcc (0:ℝ) r, ∀ z : ℝ, |z-s| < δ → z ∈ Ioo (a y) (b y) := by
  let T := fun i j : ℚ => {x ∈ S | a x < i ∧ (j:ℝ) < b x}
  have g (i j : ℚ) : ∀ᵐ x ∂volume, ¬(x ∈ T i j ∧ 𝓝[T i j ∩ Ioi x] x = ⊥) :=
    ae_iff.mpr (by simpa using (countable_setOfPred_isolated_right_within (s := T i j)).measure_zero volume)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (g i))] with x h m r l k
  obtain ⟨i,u,v⟩ := exists_rat_btwn l
  obtain ⟨j,w,d⟩ := exists_rat_btwn k
  have n : NeBot (𝓝[T i j ∩ Ioi x] x) := ⟨fun e => h i j ⟨⟨m,u,d⟩,e⟩⟩
  refine ⟨T i j,fun _ z => z.1,n.mono (nhdsWithin_mono _ (fun y z => ⟨z.1,(ne_of_gt z.2)⟩)),
    min (min 0 r-i) (j-max 0 r),lt_min (sub_pos.mpr v) (sub_pos.mpr w),?_⟩
  rintro y ⟨_,p,q⟩ s ⟨f,g⟩ z t
  obtain ⟨t₁,t₂⟩ := lt_min_iff.mp t
  exact ⟨by linarith [(abs_lt.mp t₁).1],by linarith [(abs_lt.mp t₂).2]⟩

set_option maxHeartbeats 1200000 in
theorem stripOrientation {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
    (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    let S := lineS u K c i
    let t := axis u K c i
    let l := lineAt (codeAt i)
    ∀ᵐ w ∂volume, w ∈ S →
      ∀ r ∈ Icc (radial u K c (i,w,false)) (radial u K c (i,w,true)),
      if 0 ≤ areaSign 0 (t w) (deriv l w) then
        0 ≤ areaSign 0 (t w) (deriv l w + r • derivWithin t S w)
      else areaSign 0 (t w) (deriv l w + r • derivWithin t S w) ≤ 0 := by
  intro S t l
  let a := fun w => radial u K c (i,w,false)
  let b := fun w => radial u K c (i,w,true)
  filter_upwards [accumulatingIntervals S a b,
    (axisLip hu hp hk hv hc eq i).ae_differentiableWithinAt_of_mem_real] with w h d m
  have raw : (w,endsAt u K c i w) ∈ rawHit u K c (codeAt i) := (endsClean m.1.1.1).1.1
  obtain ⟨j,k,p,q⟩ := scaleBounds raw
  have z := mul_pos (show 0 < margin (codeAt i) by unfold margin;positivity) (one_pos.trans_le j)
  have aw : a w < 0 := neg_lt_zero.mpr (z.trans_le p)
  have bw : 0 < b w := z.trans_le q
  have n : areaSign 0 (t w) (deriv l w) ≠ 0 := lineTransverse _ _ _ k
  let f := fun r : ℝ => areaSign 0 (t w) (deriv l w) *
    areaSign 0 (t w) (deriv l w + r • derivWithin t S w)
  have pos : Ioo (a w) (b w) ⊆ {r | 0 ≤ f r} := by
    intro r mr
    obtain ⟨U,sub,acc,δ,hδ,g⟩ := h m r (lt_min aw mr.1) (max_lt bw mr.2)
    have dl : HasDerivAt l (deriv l w) w := (lineDerivative (codeAt i) w).differentiableAt.hasDerivAt
    apply signLimit hδ acc dl.hasDerivWithinAt ((d m).hasDerivWithinAt.mono sub)
    · intro y my
      exact rayUnit (hitOuter (endsClean (sub my).1.1.1).1).2.2.2.1
    intro y my ne s ms z hz e
    have j : s ∈ Ioo (a w) (b w) := ⟨(lt_min aw mr.1).trans_le ms.1,ms.2.trans_lt (max_lt bw mr.2)⟩
    have mw : pair w s ∈ stripBase u K c i := ⟨m,j⟩
    have my' : pair y z ∈ stripBase u K c i := ⟨sub my,g y my s ms z hz⟩
    exact ne (congrArg (fun x : Plane => x 0)
      (stripUnique hu hp hk hv hc eq mw my' (congrArg inTile e)).2)
  intro r mr
  have cl : IsClosed {r | 0 ≤ f r} := isClosed_le continuous_const (by unfold f areaSign;fun_prop)
  have y := closure_minimal pos cl
  rw [closure_Ioo (aw.trans bw).ne] at y
  have v : 0 ≤ f r := y mr
  unfold f at v
  split_ifs with h₀
  · exact nonneg_of_mul_nonneg_right v (lt_of_le_of_ne h₀ n.symm)
  · by_contra! h₁
    exact (mul_neg_of_neg_of_pos (lt_of_not_ge h₀) h₁).not_ge v
#print axioms lineDerivative
#print axioms lineTransverse
#print axioms accumulatingIntervals
#print axioms stripOrientation
