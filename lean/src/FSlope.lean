import FUnique
import TDirection
open Set MeasureTheory Metric
noncomputable section
namespace Morrey
def normalScale (a : CrossCode) (p q : Plane) := dist p q / (p a.1 - q a.1)
theorem scaleBounds {u : Plane → Plane} {K : Set Plane} {c : ℝ}
    {a : CrossCode} {w : ℝ} {p q : Plane} (h : (w,p,q) ∈ rawHit u K c a) :
    let b := normalScale a p q
    1 ≤ b ∧ (b • rayDir q p) a.1 = -1 ∧
    margin a * b ≤ dist (lineAt a w) p ∧ margin a * b ≤ dist (lineAt a w) q := by
  obtain ⟨_,_,_,m,l,t⟩ := h
  change (a.2.1 : ℝ) + margin a ≤ p a.1 at m
  change q a.1 ≤ (a.2.1 : ℝ) - margin a at l
  change dist p (lineAt a w) + dist (lineAt a w) q = dist p q at t
  have g : 0 < margin a := by unfold margin;positivity
  have d : 0 < p a.1 - q a.1 := by linarith
  have k := PiLp.dist_apply_le p q a.1
  rw [Real.dist_eq,abs_of_pos d] at k
  have v := d.trans_le k
  obtain ⟨r,s,_,s0,j,e⟩ := (show lineAt a w ∈ segment ℝ p q from
    mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp t))
  have f : lineAt a w = p + s • (q-p) := by
    rw [← e,show r = 1-s by linarith,sub_smul,one_smul,smul_sub];abel
  have b : dist (lineAt a w) p = s * dist p q := by
    rw [f,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg s0,
      ← dist_eq_norm,dist_comm]
  rw [dist_comm p,b] at t
  have u₀ := (lineProps a).2.2 w
  rw [f,map_add,map_smul,map_sub,smul_eq_mul] at u₀
  change p a.1 + s*(q a.1 - p a.1) = (a.2.1 : ℝ) at u₀
  dsimp only [normalScale]
  refine ⟨(one_le_div d).mpr k,?_,?_,?_⟩
  · rw [rayDir,dist_comm q p,smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ v.ne']
    change 1/(p a.1-q a.1)*(q a.1-p a.1) = -1
    field_simp
    ring
  · rw [← mul_div_assoc,div_le_iff₀ d,b]
    linarith [mul_le_mul_of_nonneg_right (show margin a ≤ s*(p a.1-q a.1) by linarith) v.le]
  · rw [← mul_div_assoc,div_le_iff₀ d,show dist (lineAt a w) q = dist p q - s * dist p q by linarith]
    linarith [mul_le_mul_of_nonneg_right (show margin a ≤ (1-s)*(p a.1-q a.1) by linarith) v.le]

def longCoord (a : CrossCode) (x : Plane) := if a.1 = 0 then x 1 else x 0
theorem crossCoords (a : CrossCode) {w y : ℝ} {d f : Plane} (h : d a.1 = -1) (k : f a.1 = -1)
    {r : ℝ} (eq : w+r*longCoord a d = y+r*longCoord a f) :
    lineAt a w + r • d = lineAt a y + r • f := by
  rcases a with ⟨i,t,n,m⟩
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [lineAt,pair,longCoord] at h k eq ⊢ <;> grind

theorem chartBasis (a : CrossCode) : ∃ e f : Plane, ‖e‖ = 1 ∧
    ∀ d : Plane, d a.1 = -1 → d = longCoord a d • e + f := by
  rcases a with ⟨i,t,n,m⟩
  fin_cases i
  · refine ⟨e1,-e0,?_,?_⟩
    · have h := real_inner_self_eq_norm_sq e1
      rw [dot] at h
      change (0:ℝ)*0+1*1 = ‖e1‖^2 at h
      nlinarith [norm_nonneg e1]
    · intro d b
      ext j;fin_cases j <;> simp [longCoord,e1,e0,pair] at b ⊢; linarith
  · refine ⟨e0,-e1,?_,?_⟩
    · have h := real_inner_self_eq_norm_sq e0
      rw [dot] at h
      change (1:ℝ)*1+0*0 = ‖e0‖^2 at h
      nlinarith [norm_nonneg e0]
    · intro d b
      ext j;fin_cases j <;> simp [longCoord,e1,e0,pair] at b ⊢; linarith
#print axioms scaleBounds
#print axioms crossCoords
#print axioms chartBasis

theorem axisLip {u v : Plane → Plane} {K : Set Plane} {c : ℝ} {A : Mat}
    (hu : Continuous u) (hp : AffPer A u) (hk : allowed u c K)
    (hv : LipschitzWith c.toNNReal v) (hc : 0 < c) (eq : EqOn v u K) (i : ℕ) :
    LipschitzOnWith (2 / margin (codeAt i)).toNNReal (axis u K c i) (lineS u K c i) := by
  let a := codeAt i
  let b := fun w => normalScale a (endsAt u K c i w).1 (endsAt u K c i w).2
  let d := fun w => b w • axis u K c i w
  obtain ⟨e,f,l,j⟩ := chartBasis a
  have raw (w) (m : w ∈ lineS u K c i) : (w,endsAt u K c i w) ∈ rawHit u K c a :=
    (endsClean m.1.1.1).1.1
  have h (w) (m : w ∈ lineS u K c i) : d w a.1 = -1 := (scaleBounds (raw w m)).2.1
  apply transverseDirection (by unfold margin;positivity) (longCoord a ∘ d) b _ e f l
  · intro w m
    exact ⟨rayUnit (hitOuter (endsClean m.1.1.1).1).2.2.2.1,(scaleBounds (raw w m)).1,j _ (h w m)⟩
  intro x mx y my n r hr t
  have step (w) (m : w ∈ lineS u K c i) : pair w (r*b w) ∈ stripBase u K c i := by
    obtain ⟨b₁,_,b₂,b₃⟩ := scaleBounds (raw w m)
    have p : 0 < b w := lt_of_lt_of_le one_pos b₁
    have z := (abs_lt.mp hr)
    have g := mul_lt_mul_of_pos_right z.1 p
    rw [neg_mul] at g
    exact ⟨m,(neg_le_neg b₂).trans_lt g,(mul_lt_mul_of_pos_right z.2 p).trans_le b₃⟩
  have g := crossCoords a (h x mx) (h y my) t
  unfold d at g
  rw [smul_smul,smul_smul] at g
  have k := (stripUnique hu hp hk hv hc eq (step x mx) (step y my) (congrArg inTile g)).2
  exact n (congrArg (fun z : Plane => z 0) k)
#print axioms axisLip

