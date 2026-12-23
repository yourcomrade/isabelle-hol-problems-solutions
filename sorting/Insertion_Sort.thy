theory Insertion_Sort
  imports Sorting
begin

section \<open>Insertion Sort\<close>

hide_const (open) insort_key

subsection \<open>Definition and Functional Correctness\<close>

fun isort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "isort1 x [] = [x]"
| "isort1 x (y # ys) = (if x \<le> y then x # y # ys else y # isort1 x ys)"

fun isort :: "('a::linorder) list \<Rightarrow> 'a list" where
  "isort [] = []"
| "isort (x # xs) = isort1 x (isort xs)"

lemma mset_isort1 [simp]: "mset (isort1 x xs) = {#x#} + mset xs"
  by (induction xs) auto

lemma mset_isort: "mset (isort xs) = mset xs"
  by (induction xs) auto

lemma set_isort1 [simp]: "set (isort1 x xs) = insert x (set xs)"
  by (induction xs) auto

lemma set_isort [simp]: "set (isort xs) = set xs"
  by (metis mset_isort set_mset_mset)

lemma sorted_isort1 [simp]: "sorted (isort1 x xs) = sorted xs"
  by (induction xs) auto

lemma sorted_isort [simp]: "sorted (isort xs)"
  by (induction xs) auto

interpretation Insertion_Sort: Sorting isort
  by unfold_locales (auto simp: mset_isort)


subsection \<open>Running Time Analysis\<close>

fun T_insort1 :: "('a::linorder) \<Rightarrow> 'a list \<Rightarrow> nat" where
  "T_insort1 _ [] = 1"
| "T_insort1 x (y # ys) = (if x \<le> y then 0 else T_insort1 x ys) + 1"

fun T_insort :: "('a::linorder) list \<Rightarrow> nat" where
  "T_insort [] = 1"
| "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"

lemma T_insort1_le: "T_insort1 x xs \<le> length xs + 1"
  by (induction xs) auto

lemma length_isort1 [simp]: "length (isort1 x xs) = length xs + 1"
  by (induction xs) auto

lemma length_isort [simp]: "length (isort xs) = length xs"
  by (induction xs) auto

lemma T_insort_le: "T_insort xs \<le> (length xs + 1)\<^sup>2"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "T_insort (x # xs) = T_insort xs + T_insort1 x (isort xs) + 1"
    by simp
  also have "\<dots> \<le> (length xs + 1)\<^sup>2 + (length (isort xs) + 1) + 1"
    using Cons.IH T_insort1_le[of x "isort xs"] by linarith
  also have "\<dots> = (length xs + 1)\<^sup>2 + length xs + 2"
    by simp
  also have "\<dots> \<le> (length (x # xs) + 1)\<^sup>2"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?case .
qed


subsection \<open>Stable Insertion Sort with Keys\<close>

fun insort1_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "insort1_key _ x [] = [x]"
| "insort1_key f x (y # ys) = (if f x \<le> f y then x # y # ys else y # insort1_key f x ys)"

fun insort_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "insort_key _ [] = []"
| "insort_key f (x # xs) = insort1_key f x (insort_key f xs)"

lemma mset_insort1_key [simp]: "mset (insort1_key f x xs) = {#x#} + mset xs"
  by (induction xs) auto

lemma mset_insort_key: "mset (insort_key f xs) = mset xs"
  by (induction f xs rule: insort_key.induct) auto

lemma set_insort1_key [simp]: "set (insort1_key f x xs) = insert x (set xs)"
  by (induction xs) auto

lemma sorted_insort1_key [simp]:
  "sorted (map f (insort1_key f x xs)) = sorted (map f xs)"
  by (induction xs) (auto intro: order_trans)

lemma sorted_insort_key: "sorted (map f (insort_key f xs))"
  by (induction xs) auto

lemma insort1_key_Cons:
  "(\<forall>x \<in> set xs. f a \<le> f x) \<Longrightarrow> insort1_key f a xs = a # xs"
  by (cases xs) auto

lemma filter_insort1_key_neg:
  "\<not> P x \<Longrightarrow> filter P (insort1_key f x xs) = filter P xs"
  by (induction xs) auto

lemma filter_insort1_key_pos:
  "sorted (map f xs) \<Longrightarrow> P x \<Longrightarrow>
   filter P (insort1_key f x xs) = insort1_key f x (filter P xs)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "f x \<le> f y")
    case True
    have all_le: "\<forall>z \<in> set (filter P (y # ys)). f x \<le> f z"
      using True Cons.prems(1) by (auto intro: order_trans[OF True])
    have "filter P (insort1_key f x (y # ys)) = x # filter P (y # ys)"
      using True Cons.prems(2) by simp
    also have "\<dots> = insort1_key f x (filter P (y # ys))"
      using all_le by (simp only: insort1_key_Cons)
    finally show ?thesis .
  next
    case False
    then show ?thesis
      using Cons.IH Cons.prems by auto
  qed
qed

theorem stable_insort_key:
  "filter (\<lambda>y. f y = k) (insort_key f xs) = filter (\<lambda>y. f y = k) xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "f x = k")
    case False
    have "filter (\<lambda>y. f y = k) (insort1_key f x (insort_key f xs)) =
          filter (\<lambda>y. f y = k) (insort_key f xs)"
      using False by (rule filter_insort1_key_neg)
    also have "\<dots> = filter (\<lambda>y. f y = k) xs"
      by (rule Cons.IH)
    also have "\<dots> = filter (\<lambda>y. f y = k) (x # xs)"
      using False by simp
    finally show ?thesis by simp
  next
    case True
    have "filter (\<lambda>y. f y = k) (insort1_key f x (insort_key f xs)) =
          insort1_key f x (filter (\<lambda>y. f y = k) (insort_key f xs))"
      using sorted_insort_key True by (rule filter_insort1_key_pos)
    also have "\<dots> = insort1_key f x (filter (\<lambda>y. f y = k) xs)"
      by (simp only: Cons.IH)
    also have "\<dots> = x # filter (\<lambda>y. f y = k) xs"
      using True by (intro insort1_key_Cons) auto
    also have "\<dots> = filter (\<lambda>y. f y = k) (x # xs)"
      using True by simp
    finally show ?thesis by simp
  qed
qed

interpretation Stable_ISort: Stable_Sorting insort_key
  by unfold_locales (auto simp: mset_insort_key sorted_insort_key stable_insort_key)

end
