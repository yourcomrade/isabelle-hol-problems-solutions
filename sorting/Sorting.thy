theory Sorting
  imports Complex_Main "HOL-Library.Multiset" "HOL-Library.Time_Functions"
begin

section \<open>Common Sorting Specification and Uniqueness\<close>

hide_const (open) sorted

fun sorted :: "('a::linorder) list \<Rightarrow> bool" where
  "sorted [] = True"
| "sorted (x # ys) = ((\<forall>y \<in> set ys. x \<le> y) \<and> sorted ys)"

lemma sorted_Cons:
  "sorted (x # xs) \<longleftrightarrow> sorted xs \<and> (\<forall>y \<in> set xs. x \<le> y)"
  by auto

lemma sorted_append:
  "sorted (xs @ ys) \<longleftrightarrow> sorted xs \<and> sorted ys \<and> (\<forall>x \<in> set xs. \<forall>y \<in> set ys. x \<le> y)"
  by (induction xs) auto

lemma sorted_snoc:
  "sorted (xs @ [a]) \<Longrightarrow> a \<le> b \<Longrightarrow> sorted (xs @ [a, b])"
  by (induction xs) (auto intro: order_trans)


subsection \<open>Functional Correctness Specification\<close>

locale Sorting =
  fixes sort :: "('a::linorder) list \<Rightarrow> 'a list"
  assumes mset_sort: "mset (sort xs) = mset xs"
  assumes sorted_sort: "sorted (sort xs)"

theorem sorting_unique:
  "mset ys = mset xs \<Longrightarrow> sorted xs \<Longrightarrow> sorted ys \<Longrightarrow> xs = ys"
proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs')
  from Cons.prems(1) obtain y ys' where ys_eq: "ys = y # ys'"
    by (cases ys) auto
  have "x \<in> set (y # ys')"
    using Cons.prems(1) ys_eq
    by (metis list.set_intros(1) set_mset_mset)
  then have "y \<le> x"
    using Cons.prems(3) ys_eq by auto
  have "y \<in> set (x # xs')"
    using Cons.prems(1) ys_eq
    by (metis list.set_intros(1) set_mset_mset)
  then have "x \<le> y"
    using Cons.prems(2) by auto
  have xy: "x = y"
    using \<open>x \<le> y\<close> \<open>y \<le> x\<close> by (rule antisym)
  have "mset ys' = mset xs'"
    using Cons.prems(1) ys_eq xy by simp
  then have "xs' = ys'"
    using Cons.IH Cons.prems(2,3) ys_eq by simp
  with xy ys_eq show ?case by simp
qed


subsection \<open>Stable Keyed Sorting Specification\<close>

locale Stable_Sorting =
  fixes sort_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list"
  assumes mset_sort_key: "mset (sort_key f xs) = mset xs"
  assumes sorted_sort_key: "sorted (map f (sort_key f xs))"
  assumes stable_sort_key:
    "filter (\<lambda>y. f y = k) (sort_key f xs) = filter (\<lambda>y. f y = k) xs"

theorem stable_sorting_unique:
  fixes f :: "'a \<Rightarrow> 'k::linorder"
  assumes "sorted (map f xs)"
      and "sorted (map f ys)"
      and "\<forall>k. filter (\<lambda>y. f y = k) xs = filter (\<lambda>y. f y = k) ys"
  shows "xs = ys"
  using assms
proof (induction xs arbitrary: ys)
  case Nil
  have filt: "\<forall>k. filter (\<lambda>z. f z = k) [] = filter (\<lambda>z. f z = k) ys"
    using Nil.prems(3) .
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by simp
  next
    case (Cons y ys')
    then have "filter (\<lambda>z. f z = f y) [] = filter (\<lambda>z. f z = f y) (y # ys')"
      using filt by blast
    then show ?thesis by simp
  qed
next
  case (Cons x xs')
  obtain y ys' where ys_eq: "ys = y # ys'"
  proof (cases ys)
    case Nil
    then have "filter (\<lambda>z. f z = f x) (x # xs') = filter (\<lambda>z. f z = f x) []"
      using Cons.prems(3) by blast
    then show ?thesis by simp
  next
    case (Cons y ys')
    then show ?thesis using that by blast
  qed

  have fx_filt:
    "filter (\<lambda>z. f z = f x) (x # xs') = filter (\<lambda>z. f z = f x) (y # ys')"
    using Cons.prems(3) ys_eq by blast
  have "x \<in> set (filter (\<lambda>z. f z = f x) (x # xs'))" by simp
  then have "x \<in> set (filter (\<lambda>z. f z = f x) (y # ys'))"
    by (simp only: fx_filt)
  then have "f y \<le> f x"
    using Cons.prems(2) ys_eq by (auto split: if_splits)

  have fy_filt:
    "filter (\<lambda>z. f z = f y) (x # xs') = filter (\<lambda>z. f z = f y) (y # ys')"
    using Cons.prems(3) ys_eq by blast
  have "y \<in> set (filter (\<lambda>z. f z = f y) (y # ys'))" by simp
  then have "y \<in> set (filter (\<lambda>z. f z = f y) (x # xs'))"
    by (simp only: fy_filt[symmetric])
  then have "f x \<le> f y"
    using Cons.prems(1) by (auto split: if_splits)

  have fxy: "f x = f y"
    using \<open>f x \<le> f y\<close> \<open>f y \<le> f x\<close> by (rule antisym)
  have xy: "x = y"
    using fx_filt fxy by simp

  have tail_filt: "\<forall>k. filter (\<lambda>z. f z = k) xs' = filter (\<lambda>z. f z = k) ys'"
  proof
    fix k
    have "filter (\<lambda>z. f z = k) (x # xs') = filter (\<lambda>z. f z = k) (y # ys')"
      using Cons.prems(3) ys_eq by blast
    then show "filter (\<lambda>z. f z = k) xs' = filter (\<lambda>z. f z = k) ys'"
      using fxy by (cases "f x = k") simp_all
  qed

  have "sorted (map f xs')" and "sorted (map f ys')"
    using Cons.prems(1,2) ys_eq by simp_all
  then have "xs' = ys'"
    using Cons.IH tail_filt by blast
  with xy ys_eq show ?case by simp
qed

end
