theory Insertion_Sort
  imports Sorting
begin

fun isort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "isort1 x [] = [x]"
| "isort1 x (y # ys) = (if x \<le> y then x # y # ys else y # isort1 x ys)"

fun isort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "isort [] = []"
| "isort (x # xs) = isort1 x (isort xs)"

(* Multiset property *)
(* 2.1 *)
lemma mset_isort1 [simp]: "mset (isort1 x xs) = {#x#} + mset xs"
  by (induction xs) auto

(* 2.2 *)
lemma mset_isort: "mset (isort xs) = mset xs"
  by (induction xs) auto

(* Sortedness property *)
(* 2.3 *)
lemma set_isort1 [simp]: "set (isort1 x xs) = insert x (set xs)"
  by (induction xs) auto

(* 2.4 *)
lemma sorted_isort1 [simp]: "sorted (isort1 x xs) = sorted xs"
  by (induction xs) auto

(* 2.5 *)
lemma sorted_isort [simp]: "sorted (isort xs)"
  by (induction xs) auto

(* Locale interpretation *)
interpretation ISort: Sorting isort
  by unfold_locales (auto simp: mset_isort)

(* Time complexity *)
fun T_insort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> nat" where
  "T_insort1 _ [] = 1"
| "T_insort1 x (y # ys) = (if x \<le> y then 0 else T_insort1 x ys) + 1"

fun T_insort :: "('a::linorder) list \<Rightarrow> nat" where
  "T_insort [] = 1"
| "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"

(* 2.6 *)
lemma T_insort1_le: "T_insort1 x xs \<le> length xs + 1"
  by (induction xs) auto

(* 2.7 *)
lemma length_isort1 [simp]: "length (isort1 x xs) = length xs + 1"
  by (induction xs) auto

(* 2.8 *)
lemma length_isort [simp]: "length (isort xs) = length xs"
  by (induction xs) auto

(* lemma 2.1 *)
lemma T_insort_le: "T_insort xs \<le> (length xs + 1)^2"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"
    by simp
  also have "\<dots> \<le> (length xs + 1)^2 + (length (isort xs) + 1) + 1"
    using Cons.IH T_insort1_le[of x "isort xs"] by linarith
  also have "\<dots> = (length xs + 1)^2 + length xs + 2"
    by simp
  also have "\<dots> \<le> (length (x # xs) + 1)^2"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?case .
qed

end
