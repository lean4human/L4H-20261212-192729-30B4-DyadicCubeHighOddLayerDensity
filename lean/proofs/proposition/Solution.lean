import Target

private def CubeLayer {m : ℕ} (k : ℕ) (x : ZMod m) : Prop :=
  let r := padicValNat 2 m
  if k < r then 2 ^ k ∣ x.val ∧ ¬ 2 ^ (k + 1) ∣ x.val else 2 ^ r ∣ x.val

private instance layerDecidable {m k : ℕ} (x : ZMod m) : Decidable (CubeLayer k x) := by
  unfold CubeLayer
  dsimp only
  split <;> infer_instance

private theorem layer_zero {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    CubeLayer 0 x ↔ x.val % 2 = 1 := by
  have h : 1 ≤ padicValNat 2 (2 * n) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne _)).1 (by
      simp)
  unfold CubeLayer
  rw [ite_eq_left (by omega : 0 < padicValNat 2 (2 * n))]
  simp only [pow_zero, one_dvd, zero_add, pow_one, true_and, Nat.dvd_iff_mod_eq_zero]
  omega

private theorem layer_one {n : ℕ} [NeZero (2 * n)] (y : ZMod (2 * n)) :
    CubeLayer 1 y ↔ y.val % 2 = 0 ∧ (n % 2 = 0 → y.val % 4 = 2) := by
  have h : 1 ≤ padicValNat 2 (2 * n) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne _)).1 (by
      simp)
  have h₂ : 2 ≤ padicValNat 2 (2 * n) ↔ n % 2 = 0 := by
    rw [← Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (NeZero.ne (2 * n)),
      Nat.dvd_iff_mod_eq_zero]
    omega
  unfold CubeLayer
  by_cases hn : n % 2 = 0
  · have hr := h₂.mpr hn
    rw [ite_eq_left (by omega : 1 < padicValNat 2 (2 * n))]
    change (2 ∣ y.val ∧ ¬ 4 ∣ y.val) ↔ _
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  · have hr : padicValNat 2 (2 * n) = 1 := by
      have := mt h₂.mp hn
      omega
    rw [ite_eq_right (by omega : ¬1 < padicValNat 2 (2 * n)), hr]
    simp [hn, Nat.dvd_iff_mod_eq_zero]

private theorem double_val {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    ((2 : ZMod (2 * n)) * x).val = 2 * (x.val % n) := by
  calc
    ((2 : ZMod (2 * n)) * x).val = ((↑(2 * x.val) : ZMod (2 * n))).val := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
    _ = _ := by rw [ZMod.val_natCast, Nat.mul_mod_mul_left]

private theorem double_maps {n : ℕ} [NeZero (2 * n)] {x : ZMod (2 * n)}
    (hx : CubeLayer 0 x) : CubeLayer 1 ((2 : ZMod (2 * n)) * x) := by
  rw [layer_zero] at hx
  rw [layer_one, double_val]
  refine ⟨by omega, fun hn => ?_⟩
  have hn' : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
  have h := Nat.mod_mod_of_dvd x.val hn'
  omega

private theorem triple_layer {n : ℕ} [NeZero (2 * n)] (x : ZMod (2 * n)) :
    CubeLayer 0 ((3 : ZMod (2 * n)) * x) ↔ CubeLayer 0 x := by
  have hv : ((3 : ZMod (2 * n)) * x).val = (3 * x.val) % (2 * n) := by
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [layer_zero, layer_zero, hv, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

private theorem double_preimages {n : ℕ} [NeZero (2 * n)] {x y : ZMod (2 * n)}
    (hy : y.val % 2 = 0) :
    (2 : ZMod (2 * n)) * x = y ↔ x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  have hyhalf : y.val / 2 < n := by omega
  have hmod : x.val % n = y.val / 2 ↔
      x.val = y.val / 2 ∨ x.val = y.val / 2 + n := by
    by_cases hx : x.val < n
    · rw [Nat.mod_eq_of_lt hx]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val),
        Nat.mod_eq_of_lt (by omega : x.val - n < n)]
      omega
  rw [← (ZMod.val_injective (2 * n)).eq_iff, double_val, ← hmod]
  omega

private theorem double_fiber {n : ℕ} [NeZero (2 * n)] {y : ZMod (2 * n)}
    (hy : CubeLayer 1 y) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)).card =
      if n % 2 = 0 then 2 else 1 := by
  classical
  have hy' := (layer_one y).mp hy
  have hylt := ZMod.val_lt y
  let a : ZMod (2 * n) := (y.val / 2 : ℕ)
  let b : ZMod (2 * n) := (y.val / 2 + n : ℕ)
  have ha : a.val = y.val / 2 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = y.val / 2 + n := ZMod.val_natCast_of_lt (by omega)
  have hnpos := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  have hab : a ≠ b := by
    intro h
    have h' := congrArg ZMod.val h
    omega
  have hmem (x : ZMod (2 * n)) :
      (CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y) ↔
        x.val % 2 = 1 ∧ (x = a ∨ x = b) := by
    rw [layer_zero, double_preimages hy'.1,
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := a),
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := b), ha, hb]
  by_cases hn : n % 2 = 0
  · have hy4 := hy'.2 hn
    have haodd : a.val % 2 = 1 := by omega
    have hbodd : b.val % 2 = 1 := by omega
    have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
        CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {a,b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl)
        · exact ⟨haodd, Or.inl rfl⟩
        · exact ⟨hbodd, Or.inr rfl⟩
    simp [heq, Finset.card_pair hab, hn]
  · by_cases hao : a.val % 2 = 1
    · have hbo : b.val % 2 ≠ 1 := by omega
      have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
          CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨ho, rfl | rfl⟩
          · rfl
          · exact (hbo ho).elim
        · rintro rfl
          exact ⟨hao, Or.inl rfl⟩
      simp [heq, hn]
    · have hbo : b.val % 2 = 1 := by omega
      have heq : (Finset.univ.filter (fun x : ZMod (2 * n) =>
          CubeLayer 0 x ∧ (2 : ZMod (2 * n)) * x = y)) = {b} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨ho, rfl | rfl⟩
          · exact (hao ho).elim
          · rfl
        · rintro rfl
          exact ⟨hbo, Or.inr rfl⟩
      simp [heq, hn]

private theorem count_double {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n))) :
    ((Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).card) =
      (A.filter (CubeLayer 1)).card * (if n % 2 = 0 then 2 else 1) := by
  classical
  have hmaps : Set.MapsTo (fun x : ZMod (2 * n) => (2 : ZMod (2 * n)) * x)
      ↑(Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
        (2 : ZMod (2 * n)) * x ∈ A)) ↑(A.filter (CubeLayer 1)) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, double_maps hx'.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_const_nat
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  have heq : (((Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (2 : ZMod (2 * n)) * x ∈ A)).filter (fun x => (2 : ZMod (2 * n)) * x = y))) =
      Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
        (2 : ZMod (2 * n)) * x = y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ hy'.1⟩, e⟩⟩
  rw [heq, double_fiber hy'.2]

private theorem count_triple {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧
      (3 : ZMod (2 * n)) * x ∈ A)).card = (A.filter (CubeLayer 0)).card := by
  classical
  let u := ZMod.unitOfCoprime 3 ((Nat.Prime.coprime_iff_not_dvd
    (by decide : Nat.Prime 3)).mpr h₃)
  have hu : (u : ZMod (2 * n)) = 3 := by simp [u, ZMod.coe_unitOfCoprime]
  have hinv (y : ZMod (2 * n)) : (3 : ZMod (2 * n)) * (↑(u⁻¹) * y) = y := by
    rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  apply Finset.card_nbij (fun x => (3 : ZMod (2 * n)) * x)
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, (triple_layer x).mpr hx'.1⟩
  · intro x _ y _ h
    have hc := congrArg (fun z : ZMod (2 * n) => ↑(u⁻¹) * z) h
    simpa only [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul] using hc
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨↑(u⁻¹) * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv y⟩
    refine ⟨(triple_layer _).mp ?_, ?_⟩
    · rw [hinv]
      exact hy'.2
    · rw [hinv]
      exact hy'.1

private theorem triple_bound {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) (hA : ProjectiveCubeFree A) :
    2 * (A.filter (CubeLayer 0)).card +
      (A.filter (CubeLayer 1)).card * (if n % 2 = 0 then 2 else 1) ≤
        2 * (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card := by
  classical
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) 0)
  let I : ZMod (2 * n) → ℕ := fun x => if x ∈ A then 1 else 0
  have hpoint (x : ZMod (2 * n)) : I x + I (2 * x) + I (3 * x) ≤ 2 := by
    have hc : x ∈ A → 2 * x ∈ A → 3 * x ∈ A → False := by
      intro hx hx₂ hx₃
      apply hA
      refine ⟨x, x, x, hx, hx, hx, ?_, ?_, ?_, ?_⟩
      · simpa only [two_mul] using hx₂
      · simpa only [two_mul] using hx₂
      · simpa only [two_mul] using hx₂
      · convert hx₃ using 1
        ring
    unfold I
    by_cases hx : x ∈ A <;> by_cases hx₂ : 2 * x ∈ A <;>
      by_cases hx₃ : 3 * x ∈ A <;>
      simp_all
  have hcount (f : ZMod (2 * n) → ZMod (2 * n)) :
      (∑ x ∈ L, I (f x)) =
        (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ f x ∈ A)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  have hself : (∑ x ∈ L, I x) = (A.filter (CubeLayer 0)).card := by
    change (∑ x ∈ L, I (id x)) = _
    rw [hcount id]
    congr 1
    ext x
    simp [and_comm]
  have hsum := Finset.sum_le_sum (s := L) (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  change (∑ x ∈ L, I x) + (∑ x ∈ L, I ((2 : ZMod (2 * n)) * x)) +
    (∑ x ∈ L, I ((3 : ZMod (2 * n)) * x)) ≤ _ at hsum
  rw [hself, hcount (fun x => 2 * x), hcount (fun x => 3 * x),
    count_double A, count_triple h₃ A, Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  dsimp only [L] at hsum
  omega

private theorem pair_filter_card {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  calc
    _ = ∑ x ∈ ({a, b} : Finset α), (if P x then (1 : ℕ) else 0) := by simp
    _ = _ := by rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton]

private theorem odd_card {n : ℕ} [NeZero (2 * n)] :
    (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card = n := by
  classical
  conv_rhs => rw [← Finset.card_range n]
  symm
  let f := fun i : ℕ => (↑(2 * i + 1) : ZMod (2 * n))
  have hf (i : ℕ) (hi : i < n) : (f i).val = 2 * i + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  apply Finset.card_nbij f
  · intro i hi
    have hin := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (layer_zero _).mpr (by rw [hf i hin]; omega)⟩
  · intro i hi j hj h
    have e := congrArg ZMod.val h
    rw [hf i (Finset.mem_range.mp hi), hf j (Finset.mem_range.mp hj)] at e
    omega
  · intro x hx
    have ho := (layer_zero x).mp (Finset.mem_filter.mp hx).2
    have hlt := ZMod.val_lt x
    have hi : x.val / 2 < n := by omega
    refine ⟨x.val / 2, Finset.mem_range.mpr hi, (ZMod.val_injective (2 * n)) ?_⟩
    rw [hf _ hi]
    omega

private theorem add_even {n : ℕ} [NeZero (2 * n)] (x a : ZMod (2 * n))
    (ha : a.val % 2 = 0) :
    CubeLayer 0 (x + a) ↔ CubeLayer 0 x := by
  rw [layer_zero, layer_zero, ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  omega

private theorem odd_translate_count {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n)))
    (a : ZMod (2 * n)) (ha : a.val % 2 = 0) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => CubeLayer 0 x ∧ x + a ∈ A)).card =
      (A.filter (CubeLayer 0)).card := by
  classical
  apply Finset.card_nbij (fun x => x + a)
  · intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hh.2, (add_even x a ha).mpr hh.1⟩
  · intro x _ y _ e
    exact add_right_cancel e
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨y - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel y a⟩
    exact ⟨(add_even (y - a) a ha).mp (by simpa using hy'.2), by simpa using hy'.1⟩

private theorem no_even_pair {n : ℕ} [NeZero (2 * n)] (h₃ : ¬ 3 ∣ 2 * n)
    (A : Finset (ZMod (2 * n))) (hA : ProjectiveCubeFree A)
    (hden : 2 * n ≤ 3 * (A.filter (CubeLayer 0)).card) (x : ZMod (2 * n)) (hx : x.val % 2 = 0) :
    ¬ (x ∈ A ∧ (2 : ZMod (2 * n)) * x ∈ A) := by
  classical
  rintro ⟨hxA, hx₂A⟩
  have hx₂ : ((2 : ZMod (2 * n)) * x).val % 2 = 0 := by rw [double_val]; omega
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) 0)
  let I : ZMod (2 * n) → ℕ := fun z => if z ∈ A then 1 else 0
  have hpoint (z : ZMod (2 * n)) : I z + I (z + x) + I (z + 2 * x) ≤ 2 := by
    have hcube : z ∈ A → z + x ∈ A → z + 2 * x ∈ A → False := by
      intro hz hzx hzx₂
      apply hA
      refine ⟨z, x, x, hz, hxA, hxA, hzx, hzx, ?_, ?_⟩
      · simpa only [two_mul] using hx₂A
      · simpa only [two_mul, add_assoc] using hzx₂
    unfold I
    by_cases hz : z ∈ A <;> by_cases hzx : z + x ∈ A <;>
      by_cases hzx₂ : z + 2 * x ∈ A <;>
      simp_all
  have hsum := Finset.sum_le_sum (s := L) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcount (a : ZMod (2 * n)) (ha : a.val % 2 = 0) :
      (∑ z ∈ L, I (z + a)) = (A.filter (CubeLayer 0)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
    exact odd_translate_count A a ha
  have hc0 : (∑ z ∈ L, I z) = (A.filter (CubeLayer 0)).card := by
    simpa only [add_zero] using hcount 0 (by simp)
  rw [hc0, hcount x hx, hcount (2 * x) hx₂, Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  change _ ≤ (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card * 2 at hsum
  rw [odd_card] at hsum
  apply h₃
  exact ⟨(A.filter (CubeLayer 0)).card, by omega⟩


private theorem even_card {n : ℕ} [NeZero (2 * n)] :
    (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0)).card = n := by
  classical
  conv_rhs => rw [← Finset.card_range n]
  symm
  let f := fun i : ℕ => (↑(2 * i) : ZMod (2 * n))
  have hf (i : ℕ) (hi : i < n) : (f i).val = 2 * i :=
    ZMod.val_natCast_of_lt (by omega)
  apply Finset.card_nbij f
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf i (Finset.mem_range.mp hi)]; omega⟩
  · intro i hi j hj h
    have e := congrArg ZMod.val h
    rw [hf i (Finset.mem_range.mp hi), hf j (Finset.mem_range.mp hj)] at e
    omega
  · intro x hx
    have ho := (Finset.mem_filter.mp hx).2
    have hlt := ZMod.val_lt x
    have hi : x.val / 2 < n := by omega
    refine ⟨x.val / 2, Finset.mem_range.mpr hi, (ZMod.val_injective (2 * n)) ?_⟩
    rw [hf _ hi]
    omega

private def EvenImage {n : ℕ} (x : ZMod (2 * n)) : Prop :=
  x.val % 2 = 0 ∧ (n % 2 = 0 → x.val % 4 = 0)

private instance evenImageDecidable {n : ℕ} (x : ZMod (2 * n)) :
    Decidable (EvenImage x) := by
  unfold EvenImage
  infer_instance

private theorem double_even_maps {n : ℕ} [NeZero (2 * n)] {x : ZMod (2 * n)}
    (hx : x.val % 2 = 0) : EvenImage ((2 : ZMod (2 * n)) * x) := by
  unfold EvenImage
  rw [double_val]
  refine ⟨by omega, fun hn => ?_⟩
  have hh := Nat.mod_mod_of_dvd x.val (Nat.dvd_iff_mod_eq_zero.mpr hn)
  omega

private theorem double_even_fiber {n : ℕ} [NeZero (2 * n)] {y : ZMod (2 * n)}
    (hy : EvenImage y) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
      (2 : ZMod (2 * n)) * x = y)).card = if n % 2 = 0 then 2 else 1 := by
  classical
  obtain ⟨hy₂, hy₄⟩ := hy
  have hylt := ZMod.val_lt y
  have hnpos := Nat.pos_of_ne_zero (NeZero.ne (2 * n))
  let a : ZMod (2 * n) := (y.val / 2 : ℕ)
  let b : ZMod (2 * n) := (y.val / 2 + n : ℕ)
  have ha : a.val = y.val / 2 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = y.val / 2 + n := ZMod.val_natCast_of_lt (by omega)
  have hab : a ≠ b := by
    intro e
    have he := congrArg ZMod.val e
    omega
  have hpre (x : ZMod (2 * n)) : (2 : ZMod (2 * n)) * x = y ↔ x = a ∨ x = b := by
    rw [double_preimages hy₂, ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := a),
      ← (ZMod.val_injective (2 * n)).eq_iff (a := x) (b := b), ha, hb]
  have heq : (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
      (2 : ZMod (2 * n)) * x = y)) =
        ({a, b} : Finset _).filter (fun x => x.val % 2 = 0) := by
    ext x
    simp [hpre, and_comm]
  rw [heq, pair_filter_card hab]
  rw [ha, hb]
  split <;> split <;> split <;> first | rfl | omega

private theorem count_double_even {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n))) :
    (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
      (2 : ZMod (2 * n)) * x ∈ A)).card =
      (A.filter EvenImage).card * (if n % 2 = 0 then 2 else 1) := by
  classical
  have hmaps : Set.MapsTo (fun x : ZMod (2 * n) => (2 : ZMod (2 * n)) * x)
      ↑(Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
        (2 : ZMod (2 * n)) * x ∈ A)) ↑(A.filter EvenImage) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hx'.2, double_even_maps hx'.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_const_nat
  intro y hy
  have hy' := Finset.mem_filter.mp hy
  have heq : (((Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
      (2 : ZMod (2 * n)) * x ∈ A)).filter (fun x => (2 : ZMod (2 * n)) * x = y))) =
      Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧
        (2 : ZMod (2 * n)) * x = y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h, _⟩, e⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ hy'.1⟩, e⟩⟩
  rw [heq, double_even_fiber hy'.2]

private theorem even_count {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n)))
    (hpair : ∀ x : ZMod (2 * n), x.val % 2 = 0 → ¬ (x ∈ A ∧ (2 : ZMod (2 * n)) * x ∈ A)) :
    (A.filter (fun x => x.val % 2 = 0)).card +
      (A.filter EvenImage).card * (if n % 2 = 0 then 2 else 1) ≤ n := by
  classical
  let L := Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0)
  let I : ZMod (2 * n) → ℕ := fun x => if x ∈ A then 1 else 0
  have hpoint (x : ZMod (2 * n)) (hx : x ∈ L) : I x + I (2 * x) ≤ 1 := by
    have h := hpair x (Finset.mem_filter.mp hx).2
    unfold I
    by_cases h₁ : x ∈ A <;> by_cases h₂ : (2 : ZMod (2 * n)) * x ∈ A <;> simp_all
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hcount (f : ZMod (2 * n) → ZMod (2 * n)) :
      (∑ x ∈ L, I (f x)) =
        (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0 ∧ f x ∈ A)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
  have hc0 : (∑ x ∈ L, I x) = (A.filter (fun x => x.val % 2 = 0)).card := by
    change (∑ x ∈ L, I (id x)) = _
    rw [hcount id]
    congr 1
    ext x
    simp [and_comm]
  rw [hc0, hcount (fun x => 2 * x), count_double_even A, Finset.sum_const_nat (fun _ _ => rfl),
    mul_one] at hsum
  change _ ≤ (Finset.univ.filter (fun x : ZMod (2 * n) => x.val % 2 = 0)).card at hsum
  simpa only [even_card] using hsum

private theorem quad_forbids_sum {n : ℕ} [NeZero (2 * n)] (A : Finset (ZMod (2 * n)))
    (hA : ProjectiveCubeFree A) (hden : 3 * n < 4 * (A.filter (CubeLayer 0)).card)
    (a b : ZMod (2 * n)) (ha : a.val % 2 = 0) (hb : b.val % 2 = 0)
    (haA : a ∈ A) (hbA : b ∈ A) : a + b ∉ A := by
  classical
  intro hab
  have habEven : (a + b).val % 2 = 0 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
    omega
  let L := Finset.univ.filter (CubeLayer (m := 2 * n) 0)
  let I : ZMod (2 * n) → ℕ := fun z => if z ∈ A then 1 else 0
  have hpoint (z : ZMod (2 * n)) : I z + I (z + a) + I (z + b) + I (z + (a + b)) ≤ 3 := by
    have hcube : z ∈ A → z + a ∈ A → z + b ∈ A → z + (a + b) ∈ A → False := by
      intro hz hza hzb hzab
      exact hA ⟨z, a, b, hz, haA, hbA, hza, hzb, hab, by simpa only [add_assoc] using hzab⟩
    unfold I
    by_cases hz : z ∈ A <;> by_cases hza : z + a ∈ A <;>
      by_cases hzb : z + b ∈ A <;> by_cases hzab : z + (a + b) ∈ A <;> simp_all
  have hsum := Finset.sum_le_sum (s := L) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hcount (a : ZMod (2 * n)) (ha : a.val % 2 = 0) :
      (∑ z ∈ L, I (z + a)) = (A.filter (CubeLayer 0)).card := by
    unfold I L
    simp only [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
    exact odd_translate_count A a ha
  have hc0 : (∑ z ∈ L, I z) = (A.filter (CubeLayer 0)).card := by
    simpa only [add_zero] using hcount 0 (by simp)
  rw [hc0, hcount a ha, hcount b hb, hcount (a + b) habEven,
    Finset.sum_const_nat (fun _ _ => rfl)] at hsum
  change _ ≤ (Finset.univ.filter (CubeLayer (m := 2 * n) 0)).card * 3 at hsum
  rw [odd_card] at hsum
  omega

private theorem high_even_image {n : ℕ} [NeZero (2 * n)] (hn : n % 2 = 0)
    (A : Finset (ZMod (2 * n))) (hA : ProjectiveCubeFree A)
    (hden : 3 * n < 4 * (A.filter (CubeLayer 0)).card) :
    4 * (A.filter EvenImage).card ≤ n := by
  classical
  let E := A.filter EvenImage
  let H := Finset.univ.filter (EvenImage (n := n))
  have hc : H.card * 2 = n := by
    have h := count_double_even (Finset.univ : Finset (ZMod (2 * n)))
    simpa [H, hn, even_card] using h.symm
  by_cases h : E.Nonempty
  · obtain ⟨a, ha⟩ := h
    have ha' := Finset.mem_filter.mp ha
    have hs : E ∪ E.image (fun x => a + x) ⊆ H := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        have hb' := (Finset.mem_filter.mp hb).2
        have hd : 4 ∣ 2 * n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold EvenImage
        have hav := ha'.2.2 hn
        have hbv := hb'.2 hn
        rw [ZMod.val_add]
        have hh := Nat.mod_mod_of_dvd (a.val + b.val) hd
        omega
    have hd : Disjoint E (E.image (fun x => a + x)) := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy him
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp him
      have hb' := Finset.mem_filter.mp hb
      exact quad_forbids_sum A hA hden a b ha'.2.1 hb'.2.1 ha'.1 hb'.1
        (Finset.mem_filter.mp hy).1
    have hbound := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)] at hbound
    change 4 * E.card ≤ n
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    change 4 * E.card ≤ n
    simp [h]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m _ hm h₃ A hA hden
  obtain ⟨n, hn⟩ := hm
  have hm' : m = 2 * n := by omega
  clear hn
  subst m
  have ho : A.filter (fun x => x.val % 2 = 1) = A.filter (CubeLayer 0) :=
    Finset.filter_congr (fun x _ => (layer_zero x).symm)
  rw [ho] at hden
  let O := (A.filter (CubeLayer 0)).card
  let E := (A.filter (fun x => x.val % 2 = 0)).card
  let B := (A.filter (CubeLayer 1)).card
  let F := (A.filter EvenImage).card
  have htotal : A.card = O + E := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x.val % 2 = 0)
    have ho' : (A.filter (fun x => ¬ x.val % 2 = 0)) = A.filter (CubeLayer 0) := by
      apply Finset.filter_congr
      intro x _
      rw [layer_zero]
      omega
    rw [ho'] at h
    change E + O = A.card at h
    omega
  have ht := triple_bound h₃ A hA
  rw [odd_card] at ht
  have he := even_count A (no_even_pair h₃ A hA hden)
  change 2 * O + B * (if n % 2 = 0 then 2 else 1) ≤ 2 * n at ht
  change E + F * (if n % 2 = 0 then 2 else 1) ≤ n at he
  by_cases hn : n % 2 = 0
  · have hsplit : E = B + F := by
      let C := A.filter (fun x => x.val % 2 = 0)
      have h := Finset.card_filter_add_card_filter_not (s := C) (p := CubeLayer 1)
      have hB : C.filter (CubeLayer 1) = A.filter (CubeLayer 1) := by
        unfold C
        rw [Finset.filter_filter]
        exact Finset.filter_congr (fun x _ => ⟨And.right, fun hx => ⟨((layer_one x).mp hx).1, hx⟩⟩)
      have hF : C.filter (fun x => ¬ CubeLayer 1 x) = A.filter EvenImage := by
        unfold C
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro x _
        rw [layer_one]
        unfold EvenImage
        simp only [hn, true_implies]
        omega
      rw [hB, hF] at h
      exact h.symm
    rw [ite_eq_left hn] at ht he
    by_cases hhigh : 3 * n < 4 * O
    · have hF := high_even_image hn A hA hhigh
      change 4 * F ≤ n at hF
      omega
    · omega
  · have hB : E = B := by
      dsimp only [E, B]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp [layer_one, hn]
    have hF : E = F := by
      dsimp only [E, F]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp [EvenImage, hn]
    simp [hn, ← hB, ← hF] at ht he
    omega
